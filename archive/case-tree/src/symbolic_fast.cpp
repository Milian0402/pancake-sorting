// Fastest closer for the symbolic case tree.
//
// It replaces the "run symbolic_beam, then send the leftovers to
// symbolic_dfs_safe" pipeline with one staged pass per case:
//
//   stage 1  iterative deepening depth-first search with an admissible bound,
//            which settles the easy majority in a few thousand nodes and
//            returns a shortest paying macro;
//   stage 2  complete best-first (A*) search ordered by slack plus the
//            optimistic future gain, which settles most of the rest well inside
//            the budget one beam pass would have cost;
//   stage 3  width-limited beam, tried with the admissible order first and then
//            with the four scorings symbolic_beam uses, which reaches the long
//            macros the complete stages run out of budget on;
//   stage 4  last resort, the exhaustive bounded search symbolic_dfs_safe runs,
//            at its own depth 9 and two million node budget, so nothing the
//            older pipeline resolved is lost.
//
// Each stage only sees the cases the cheaper stages failed on, so the ordering
// is what makes it fast: on the level-4 file stage 1 takes 46% of the cases for
// 0.7% of the search, and only 15% of the cases ever reach a beam.
//
// The per-node work is also cheaper than in the other searchers:
//
//   * the state stays unpacked during search and is packed only for the
//     dominance table, instead of paying bit shifts on every token read;
//   * singleton, block, per-component and future-gain counters are carried
//     incrementally, so a flip costs O(tokens) plus O(merges) instead of two
//     full recount passes over 32 components;
//   * the paying test runs at move generation, so a paying macro is recognised
//     without descending a frame and touching the dominance table.
//
// Cases are independent, so they are solved on all cores and written back in
// input order: output is identical for any -j, and is accepted as is by
// verify_certificates.
//
// Build:
//   c++ -std=c++20 -O3 -DNDEBUG -march=native src/symbolic_fast.cpp \
//       -o symbolic_fast
//
// Run:
//   ./symbolic_fast data/paper_l4_18.tsv out.tsv
//   ./symbolic_fast data/paper_l4_18.tsv out.tsv -j 1 -beam-variants 1

#include <algorithm>
#include <array>
#include <atomic>
#include <bit>
#include <charconv>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <memory>
#include <sstream>
#include <stdexcept>
#include <string>
#include <string_view>
#include <thread>
#include <vector>

namespace {

constexpr int kBase = 32;          // node ids are strictly below this
constexpr int kMaxTokens = 32;     // objects in a symbolic state
constexpr int kMaxDepth = 32;      // flips in a macro
constexpr std::uint16_t kGap = 1023;

struct Weights {
    int a = 18;  // cost of a singleton cyclic component
    int b = 24;  // cost of a nonsingleton cyclic block
    int c = 11;  // cost of one flip
};

// ---------------------------------------------------------------------------
// states
// ---------------------------------------------------------------------------

// A token is left * kBase + right, or kGap. left == right marks a singleton.
struct Tokens {
    std::array<std::uint16_t, kMaxTokens> item{};
    std::uint8_t size = 0;

    bool operator==(const Tokens& other) const {
        return size == other.size &&
               std::equal(item.begin(), item.begin() + size, other.item.begin());
    }
};

// The dominance table key: the same 10-bit packing the other searchers use.
struct Key {
    std::array<std::uint64_t, 5> words{};
    std::uint8_t size = 0;

    bool operator==(const Key& other) const {
        return size == other.size && words == other.words;
    }
};

Key pack(const Tokens& tokens) {
    Key key;
    key.size = tokens.size;
    for (int index = 0; index < tokens.size; ++index) {
        const int bit = index * 10;
        const int word = bit >> 6;
        const int offset = bit & 63;
        key.words[word] |= static_cast<std::uint64_t>(tokens.item[index]) << offset;
        if (offset > 54) {
            key.words[word + 1] |=
                static_cast<std::uint64_t>(tokens.item[index]) >> (64 - offset);
        }
    }
    return key;
}

Tokens unpack(const Key& key) {
    Tokens tokens;
    tokens.size = key.size;
    for (int index = 0; index < key.size; ++index) {
        const int bit = index * 10;
        const int word = bit >> 6;
        const int offset = bit & 63;
        std::uint64_t value = key.words[word] >> offset;
        if (offset > 54) {
            value |= key.words[word + 1] << (64 - offset);
        }
        tokens.item[index] = static_cast<std::uint16_t>(value & 1023);
    }
    return tokens;
}

std::uint64_t hash_key(const Key& key) {
    std::uint64_t x = key.words[0] ^ std::rotl(key.words[1], 13) ^
                      std::rotl(key.words[2], 26) ^ std::rotl(key.words[3], 39) ^
                      std::rotl(key.words[4], 52) ^
                      (static_cast<std::uint64_t>(key.size) * 0x9e3779b97f4a7c15ULL);
    x ^= x >> 30;
    x *= 0xbf58476d1ce4e5b9ULL;
    x ^= x >> 27;
    x *= 0x94d049bb133111ebULL;
    x ^= x >> 31;
    return x;
}

// ---------------------------------------------------------------------------
// cases
// ---------------------------------------------------------------------------

struct CaseDef {
    std::string id;
    Tokens tokens;
    std::array<std::uint32_t, kBase> adjacency{};  // bit b of row a: edge a-b
    std::array<std::uint8_t, kBase> component{};
};

// A search node: the state plus every counter the pruning needs.
struct Node {
    Tokens tokens;
    int singletons = 0;
    int blocks = 0;
    int future = 0;  // optimistic remaining net gain, summed over components
    std::array<std::uint8_t, kBase> component_singletons{};
    std::array<std::uint8_t, kBase> component_blocks{};
};

// Best net gain still available inside one cyclic component: merge it down to a
// single block and pay one flip per merge. Components of size one are closed.
int component_future(const Weights& weights, int singletons, int blocks) {
    const int total = singletons + blocks;
    if (total <= 1) {
        return 0;
    }
    return weights.a * singletons + weights.b * blocks - weights.b -
           weights.c * (total - 1);
}

void recount(Node& node, const CaseDef& definition, const Weights& weights) {
    node.singletons = 0;
    node.blocks = 0;
    node.future = 0;
    node.component_singletons.fill(0);
    node.component_blocks.fill(0);
    for (int index = 0; index < node.tokens.size; ++index) {
        const std::uint16_t token = node.tokens.item[index];
        if (token == kGap) {
            continue;
        }
        const int component = definition.component[token / kBase];
        if (token / kBase == token % kBase) {
            ++node.component_singletons[component];
            ++node.singletons;
        } else {
            ++node.component_blocks[component];
            ++node.blocks;
        }
    }
    for (int component = 0; component < kBase; ++component) {
        node.future += component_future(weights, node.component_singletons[component],
                                       node.component_blocks[component]);
    }
}

// A collapsed state has no mergeable adjacent pair, and a prefix flip creates
// exactly one new adjacency, so a flip performs at most one merge. The counter
// update is written for any number of merges anyway.
void apply_merge(Node& node, const CaseDef& definition, const Weights& weights,
                 std::uint16_t left, std::uint16_t right, std::uint16_t merged) {
    const int component = definition.component[left / kBase];
    const int before = component_future(weights, node.component_singletons[component],
                                       node.component_blocks[component]);
    for (const std::uint16_t token : {left, right}) {
        if (token / kBase == token % kBase) {
            --node.component_singletons[component];
            --node.singletons;
        } else {
            --node.component_blocks[component];
            --node.blocks;
        }
    }
    if (merged / kBase == merged % kBase) {
        ++node.component_singletons[component];
        ++node.singletons;
    } else {
        ++node.component_blocks[component];
        ++node.blocks;
    }
    node.future += component_future(weights, node.component_singletons[component],
                                   node.component_blocks[component]) -
                   before;
}

// Flip the first `cut` objects of `node` into `out`. Returns false when the
// state is unchanged, which is the same no-op filter the other searchers use.
bool advance(const Node& node, int cut, const CaseDef& definition,
             const Weights& weights, Node& out) {
    std::array<std::uint16_t, kMaxTokens> buffer{};
    int count = 0;
    for (int index = cut - 1; index >= 0; --index) {
        const std::uint16_t token = node.tokens.item[index];
        buffer[count++] = token == kGap
                              ? kGap
                              : static_cast<std::uint16_t>((token % kBase) * kBase +
                                                           token / kBase);
    }
    for (int index = cut; index < node.tokens.size; ++index) {
        buffer[count++] = node.tokens.item[index];
    }

    out.singletons = node.singletons;
    out.blocks = node.blocks;
    out.future = node.future;
    out.component_singletons = node.component_singletons;
    out.component_blocks = node.component_blocks;

    int size = 0;
    for (int index = 0; index < count; ++index) {
        const std::uint16_t token = buffer[index];
        if (token != kGap && size > 0 && out.tokens.item[size - 1] != kGap) {
            const std::uint16_t previous = out.tokens.item[size - 1];
            if ((definition.adjacency[previous % kBase] >> (token / kBase)) & 1u) {
                const std::uint16_t merged = static_cast<std::uint16_t>(
                    (previous / kBase) * kBase + token % kBase);
                out.tokens.item[size - 1] = merged;
                apply_merge(out, definition, weights, previous, token, merged);
                continue;
            }
        }
        out.tokens.item[size++] = token;
    }
    out.tokens.size = static_cast<std::uint8_t>(size);
    return !(out.tokens == node.tokens);
}

// ---------------------------------------------------------------------------
// dominance table: open addressing, epoch reset, exact keys
// ---------------------------------------------------------------------------

class DominanceTable {
public:
    explicit DominanceTable(std::size_t initial) {
        std::size_t size = 1;
        while (size < initial) {
            size <<= 1;
        }
        slots_.assign(size, Slot{});
        mask_ = size - 1;
    }

    void reset() {
        used_ = 0;
        if (++epoch_ == 0) {
            for (Slot& slot : slots_) {
                slot.epoch = 0;
            }
            epoch_ = 1;
        }
    }

    std::size_t size() const { return used_; }
    std::size_t capacity() const { return slots_.size(); }

    // True when the state was already reached at the same depth or shallower.
    bool dominated_or_insert(const Key& key, int depth) {
        if ((used_ + 1) * 10 > slots_.size() * 7) {
            grow();
        }
        std::size_t index = hash_key(key) & mask_;
        for (;;) {
            Slot& slot = slots_[index];
            if (slot.epoch != epoch_) {
                slot.epoch = epoch_;
                slot.key = key;
                slot.depth = static_cast<std::uint8_t>(depth);
                ++used_;
                return false;
            }
            if (slot.key == key) {
                if (slot.depth <= depth) {
                    return true;
                }
                slot.depth = static_cast<std::uint8_t>(depth);
                return false;
            }
            index = (index + 1) & mask_;
        }
    }

private:
    struct Slot {
        Key key;
        std::uint32_t epoch = 0;
        std::uint8_t depth = 0;
    };

    void grow() {
        std::vector<Slot> old = std::move(slots_);
        slots_.assign((old.size()) * 2, Slot{});
        mask_ = slots_.size() - 1;
        used_ = 0;
        for (const Slot& slot : old) {
            if (slot.epoch != epoch_) {
                continue;
            }
            std::size_t index = hash_key(slot.key) & mask_;
            while (slots_[index].epoch == epoch_) {
                index = (index + 1) & mask_;
            }
            slots_[index] = slot;
            ++used_;
        }
    }

    std::vector<Slot> slots_;
    std::size_t mask_ = 0;
    std::size_t used_ = 0;
    std::uint32_t epoch_ = 1;
};

// ---------------------------------------------------------------------------
// search
// ---------------------------------------------------------------------------

struct Limits {
    int deepening_depth = 5;
    std::uint64_t deepening_nodes = 20000;
    int astar_depth = 20;
    std::uint64_t astar_nodes = 40000;
    int astar_depth_weight = 0;  // 0 gives A* on an admissible bound, C gives
                                 // greedy best-first on the potential alone
    int beam_depth = 20;
    int beam_width = 4000;
    int beam_variants = 5;
    int safe_depth = 9;
    std::uint64_t safe_nodes = 2000000;
    bool check = false;
};

struct Result {
    const char* status = "unresolved";
    const char* stage = "none";
    std::vector<int> path;
    std::uint64_t generated = 0;
    double seconds = 0;
};

class Search {
public:
    Search(const Weights& weights, const Limits& limits)
        : weights_(weights), limits_(limits), table_(1 << 12) {}

    Result solve(const CaseDef& definition) {
        const auto started = std::chrono::steady_clock::now();
        definition_ = &definition;
        generated_ = 0;
        answer_depth_ = 0;

        Node root;
        root.tokens = definition.tokens;
        recount(root, definition, weights_);
        potential_ = weights_.a * root.singletons + weights_.b * root.blocks;
        max_gain_ = std::max({2 * weights_.a - weights_.b - weights_.c,
                              weights_.a - weights_.c, weights_.b - weights_.c, 1});

        // Stage 1: shortest certificates for the easy majority, cheaply.
        Result result;
        for (int limit = 1; limit <= limits_.deepening_depth; ++limit) {
            budget_ = limits_.deepening_nodes;
            table_.reset();
            if (depth_first(root, 0, limit)) {
                result.status = "pass";
                result.stage = "deepen";
                break;
            }
            if (generated_ >= limits_.deepening_nodes) {
                break;  // out of budget, hand the case to the deeper stages
            }
        }

        // Stage 2: best-first over the whole frontier for what is left.
        if (result.status[0] != 'p' && limits_.astar_nodes > 0) {
            budget_ = generated_ + limits_.astar_nodes;
            if (best_first(root)) {
                result.status = "pass";
                result.stage = "astar";
            }
        }

        // Stage 3: width-limited breadth. Keeping a fixed number of states per
        // level forces progress in depth, which is how the long macros that the
        // complete stages run out of budget on are found.
        if (result.status[0] != 'p' && limits_.beam_width > 0) {
            // Half width first: it is half the work, and a narrow beam is not
            // strictly worse. Discarding a state also stops any later path
            // through it, because the dominance table has already claimed it,
            // so a wider level can lose a macro a narrower one walks straight
            // into.
            const int widths[] = {std::max(1, limits_.beam_width / 2),
                                  limits_.beam_width};
            for (const int width : widths) {
                for (int variant = 0; variant < limits_.beam_variants; ++variant) {
                    if (beam(root, variant, width)) {
                        result.status = "pass";
                        result.stage = "beam";
                        break;
                    }
                }
                if (result.status[0] == 'p' || width == limits_.beam_width) {
                    break;
                }
            }
        }

        // Stage 4: last resort, the exhaustive bounded search symbolic_dfs_safe
        // runs, at its own budget. It only ever sees cases every cheaper shape
        // failed on, and it is what keeps this searcher from resolving less than
        // the older pipeline did.
        if (result.status[0] != 'p' && limits_.safe_nodes > 0) {
            budget_ = generated_ + limits_.safe_nodes;
            table_.reset();
            if (depth_first(root, 0, limits_.safe_depth)) {
                result.status = "pass";
                result.stage = "safe";
            }
        }

        if (result.status[0] == 'p') {
            result.path.assign(path_.begin(), path_.begin() + answer_depth_);
        }
        result.generated = generated_;
        result.seconds = std::chrono::duration<double>(
                             std::chrono::steady_clock::now() - started)
                             .count();
        return result;
    }

private:
    struct Frame {
        std::array<Node, kMaxTokens> child;
        std::array<int, kMaxTokens> cut{};
        std::array<int, kMaxTokens> score{};
        std::array<int, kMaxTokens> order{};
        int count = 0;
    };

    struct Trail {
        Key key;
        std::int32_t parent = -1;
        std::uint8_t cut = 0;
        std::uint8_t depth = 0;
    };

    struct BeamNode {
        Node node;
        std::array<std::uint8_t, kMaxDepth> path{};
        int score = 0;
    };

    int slack_of(const Node& node, int depth) const {
        return potential_ - weights_.a * node.singletons -
               weights_.b * node.blocks - weights_.c * depth;
    }

    void audit(const Node& node) {
        Node fresh;
        fresh.tokens = node.tokens;
        recount(fresh, *definition_, weights_);
        if (fresh.singletons != node.singletons || fresh.blocks != node.blocks ||
            fresh.future != node.future ||
            fresh.component_singletons != node.component_singletons ||
            fresh.component_blocks != node.component_blocks) {
            throw std::runtime_error("incremental counters disagree with a recount");
        }
    }

    // Expand `node` at `depth`, looking for a paying macro of at most `limit`
    // flips. The paying test happens as children are generated.
    bool depth_first(const Node& node, int depth, int limit) {
        Frame& frame = frames_[depth];
        frame.count = 0;
        for (int cut = 1; cut <= node.tokens.size; ++cut) {
            if (++generated_ > budget_) {
                return false;
            }
            Node& child = frame.child[frame.count];
            if (!advance(node, cut, *definition_, weights_, child)) {
                continue;
            }
            if (limits_.check) {
                audit(child);
            }
            const int slack = slack_of(child, depth + 1);
            if (slack >= 0) {
                path_[depth] = cut;
                answer_depth_ = depth + 1;
                return true;
            }
            if (depth + 1 >= limit) {
                continue;
            }
            if (slack + child.future < 0) {
                continue;  // even merging every component down cannot pay
            }
            const int remaining = limit - (depth + 1);
            if (-slack > static_cast<long long>(max_gain_) * remaining) {
                continue;  // not enough flips left at the best gain per flip
            }
            frame.cut[frame.count] = cut;
            frame.score[frame.count] = (slack + child.future) * 32 - cut;
            ++frame.count;
        }

        for (int index = 0; index < frame.count; ++index) {
            int position = index;
            while (position > 0 &&
                   frame.score[frame.order[position - 1]] < frame.score[index]) {
                frame.order[position] = frame.order[position - 1];
                --position;
            }
            frame.order[position] = index;
        }

        for (int index = 0; index < frame.count; ++index) {
            const int slot = frame.order[index];
            const Node& child = frame.child[slot];
            if (table_.dominated_or_insert(pack(child.tokens), depth + 1)) {
                continue;
            }
            path_[depth] = frame.cut[slot];
            if (depth_first(child, depth + 1, limit)) {
                return true;
            }
            if (generated_ > budget_) {
                return false;
            }
        }
        return false;
    }

    // Complete best-first search: expand states in decreasing order of
    // slack + future, which is an admissible bound on what is still reachable.
    bool best_first(const Node& root) {
        table_.reset();
        trail_.clear();
        heap_.clear();
        trail_.push_back(Trail{pack(root.tokens), -1, 0, 0});
        heap_.push_back(priority(slack_of(root, 0) + root.future, 0, 0, 0));
        table_.dominated_or_insert(trail_.back().key, 0);

        Node node;
        Node child;
        while (!heap_.empty() && generated_ < budget_) {
            std::pop_heap(heap_.begin(), heap_.end());
            const std::uint64_t top = heap_.back();
            heap_.pop_back();
            const std::int32_t index = static_cast<std::int32_t>(top & 0xffffff);
            const int depth = trail_[index].depth;
            if (depth >= limits_.astar_depth) {
                continue;
            }

            node.tokens = unpack(trail_[index].key);
            recount(node, *definition_, weights_);

            for (int cut = 1; cut <= node.tokens.size; ++cut) {
                if (++generated_ > budget_) {
                    return false;
                }
                if (!advance(node, cut, *definition_, weights_, child)) {
                    continue;
                }
                if (limits_.check) {
                    audit(child);
                }
                const int slack = slack_of(child, depth + 1);
                if (slack >= 0) {
                    answer_depth_ = depth + 1;
                    path_[depth] = cut;
                    for (std::int32_t walk = index; walk > 0;
                         walk = trail_[walk].parent) {
                        path_[trail_[walk].depth - 1] = trail_[walk].cut;
                    }
                    return true;
                }
                if (depth + 1 >= limits_.astar_depth) {
                    continue;
                }
                if (slack + child.future < 0) {
                    continue;
                }
                const int remaining = limits_.astar_depth - (depth + 1);
                if (-slack > static_cast<long long>(max_gain_) * remaining) {
                    continue;
                }
                const Key key = pack(child.tokens);
                if (table_.dominated_or_insert(key, depth + 1)) {
                    continue;
                }
                if (trail_.size() >= (1u << 24)) {
                    return false;  // trail indices are 24 bits wide
                }
                trail_.push_back(Trail{key, index, static_cast<std::uint8_t>(cut),
                                       static_cast<std::uint8_t>(depth + 1)});
                heap_.push_back(priority(slack + child.future, depth + 1,
                                         limits_.astar_depth_weight,
                                         static_cast<std::int32_t>(trail_.size() - 1)));
                std::push_heap(heap_.begin(), heap_.end());
            }
        }
        return false;
    }

    int potential_of(const Node& node) const {
        return weights_.a * node.singletons + weights_.b * node.blocks;
    }

    // Scoring 0 is the admissible bound this searcher uses everywhere else;
    // scorings 1 to 4 are the four symbolic_beam uses, in its own order. Tries
    // are cheap because only cases the earlier stages failed on reach them.
    static int beam_score(int variant, int slack, int future, int gain,
                          const Node& node) {
        switch (variant % 5) {
            case 0:
                return 32 * (slack + future) - node.tokens.size;
            case 1:
                return 64 * slack + 13 * future + 8 * gain - 2 * node.tokens.size;
            case 2:
                return 32 * slack + 24 * future + 16 * gain - 3 * node.tokens.size;
            case 3: {
                int gaps = 0;
                for (int index = 0; index < node.tokens.size; ++index) {
                    gaps += node.tokens.item[index] == kGap;
                }
                return 96 * slack + 5 * future + 4 * gain - gaps;
            }
            default:
                return 40 * slack + 16 * future + 24 * gain - 4 * node.tokens.size;
        }
    }

    // Keep the best `beam_width` states of every level and walk down.
    bool beam(const Node& root, int variant, int width) {
        table_.reset();
        level_.clear();
        level_.push_back(BeamNode{root, {}});
        table_.dominated_or_insert(pack(root.tokens), 0);

        BeamNode candidate;  // reused: advance rewrites every counter
        for (int depth = 0; depth < limits_.beam_depth; ++depth) {
            next_.clear();
            for (const BeamNode& parent : level_) {
                for (int cut = 1; cut <= parent.node.tokens.size; ++cut) {
                    ++generated_;
                    if (!advance(parent.node, cut, *definition_, weights_,
                                 candidate.node)) {
                        continue;
                    }
                    if (limits_.check) {
                        audit(candidate.node);
                    }
                    const int slack = slack_of(candidate.node, depth + 1);
                    if (slack >= 0) {
                        answer_depth_ = depth + 1;
                        for (int step = 0; step < depth; ++step) {
                            path_[step] = parent.path[step];
                        }
                        path_[depth] = cut;
                        return true;
                    }
                    if (depth + 1 >= limits_.beam_depth) {
                        continue;
                    }
                    if (slack + candidate.node.future < 0) {
                        continue;
                    }
                    const int remaining = limits_.beam_depth - (depth + 1);
                    if (-slack > static_cast<long long>(max_gain_) * remaining) {
                        continue;
                    }
                    if (table_.dominated_or_insert(pack(candidate.node.tokens),
                                                   depth + 1)) {
                        continue;
                    }
                    candidate.path = parent.path;
                    candidate.path[depth] = static_cast<std::uint8_t>(cut);
                    candidate.score =
                        beam_score(variant, slack, candidate.node.future,
                                   potential_of(parent.node) -
                                       potential_of(candidate.node),
                                   candidate.node);
                    next_.push_back(candidate);
                }
            }
            if (next_.empty()) {
                return false;
            }
            if (static_cast<int>(next_.size()) > width) {
                std::nth_element(next_.begin(), next_.begin() + width,
                                 next_.end(),
                                 [](const BeamNode& left, const BeamNode& right) {
                                     return left.score > right.score;
                                 });
                next_.resize(width);
            }
            level_.swap(next_);
        }
        return false;
    }

    // Larger is popped first: bound, then deeper first, then insertion order.
    // `weight` cancels part of the C * depth term inside the bound: at weight 0
    // the order is A* on an admissible bound, which crawls breadth-first
    // because that bound never rises along a path; at weight C the order is
    // greedy on the potential alone, which dives.
    static std::uint64_t priority(int bound, int depth, int weight,
                                  std::int32_t index) {
        const std::uint64_t biased = static_cast<std::uint64_t>(
            static_cast<std::int64_t>(bound) + weight * depth + (1 << 20));
        return (biased << 40) | (static_cast<std::uint64_t>(depth) << 24) |
               static_cast<std::uint64_t>(index & 0xffffff);
    }

    Weights weights_;
    Limits limits_;
    DominanceTable table_;
    const CaseDef* definition_ = nullptr;
    int potential_ = 0;
    int max_gain_ = 1;
    int answer_depth_ = 0;
    std::uint64_t generated_ = 0;
    std::uint64_t budget_ = 0;
    std::array<int, kMaxDepth + 2> path_{};
    std::array<Frame, kMaxDepth + 2> frames_{};
    std::vector<Trail> trail_;
    std::vector<std::uint64_t> heap_;
    std::vector<BeamNode> level_;
    std::vector<BeamNode> next_;
};

// ---------------------------------------------------------------------------
// input
// ---------------------------------------------------------------------------

std::vector<std::string_view> split(std::string_view text, char delimiter) {
    std::vector<std::string_view> parts;
    std::size_t start = 0;
    for (;;) {
        const std::size_t stop = text.find(delimiter, start);
        if (stop == std::string_view::npos) {
            parts.push_back(text.substr(start));
            return parts;
        }
        parts.push_back(text.substr(start, stop - start));
        start = stop + 1;
    }
}

int parse_node(std::string_view text) {
    int value = 0;
    const auto parsed = std::from_chars(text.data(), text.data() + text.size(), value);
    if (parsed.ec != std::errc{} || parsed.ptr != text.data() + text.size() ||
        value < 0 || value >= kBase) {
        throw std::runtime_error("invalid node id: " + std::string(text));
    }
    return value;
}

std::vector<CaseDef> load_cases(const std::string& path) {
    std::ifstream input(path, std::ios::binary);
    if (!input) {
        throw std::runtime_error("cannot open cases file: " + path);
    }
    std::stringstream buffer;
    buffer << input.rdbuf();
    const std::string text = buffer.str();

    std::vector<CaseDef> cases;
    std::size_t line_number = 0;
    for (std::string_view line : split(text, '\n')) {
        ++line_number;
        if (!line.empty() && line.back() == '\r') {
            line.remove_suffix(1);
        }
        if (line.empty()) {
            continue;
        }
        const auto columns = split(line, '\t');
        if (columns.size() < 3 || columns[0] == "id") {
            continue;
        }
        try {
            CaseDef definition;
            definition.id = std::string(columns[0]);

            std::array<int, kBase> parent{};
            for (int i = 0; i < kBase; ++i) {
                parent[i] = i;
            }
            const auto find = [&](int x) {
                while (parent[x] != x) {
                    parent[x] = parent[parent[x]];
                    x = parent[x];
                }
                return x;
            };
            const auto unite = [&](int a, int b) {
                a = find(a);
                b = find(b);
                if (a != b) {
                    parent[b] = a;
                }
            };

            for (std::string_view token : split(columns[2], ';')) {
                if (definition.tokens.size >= kMaxTokens) {
                    throw std::runtime_error("too many objects");
                }
                if (token == "g") {
                    definition.tokens.item[definition.tokens.size++] = kGap;
                    continue;
                }
                const auto endpoints = split(token, ',');
                if (endpoints.size() != 2) {
                    throw std::runtime_error("invalid object: " + std::string(token));
                }
                const int left = parse_node(endpoints[0]);
                const int right = parse_node(endpoints[1]);
                definition.tokens.item[definition.tokens.size++] =
                    static_cast<std::uint16_t>(left * kBase + right);
                if (left != right) {
                    unite(left, right);
                }
            }
            if (definition.tokens.size == 0) {
                throw std::runtime_error("case has no objects");
            }

            if (columns.size() > 3 && !columns[3].empty()) {
                for (std::string_view edge : split(columns[3], ',')) {
                    const auto endpoints = split(edge, '-');
                    if (endpoints.size() != 2) {
                        throw std::runtime_error("invalid edge: " + std::string(edge));
                    }
                    const int a = parse_node(endpoints[0]);
                    const int b = parse_node(endpoints[1]);
                    definition.adjacency[a] |= 1u << b;
                    definition.adjacency[b] |= 1u << a;
                    unite(a, b);
                }
            }

            for (int node = 0; node < kBase; ++node) {
                definition.component[node] = static_cast<std::uint8_t>(find(node));
            }
            cases.push_back(std::move(definition));
        } catch (const std::exception& error) {
            throw std::runtime_error("cases line " + std::to_string(line_number) +
                                     ": " + error.what());
        }
    }
    return cases;
}

int as_int(const char* text) {
    return static_cast<int>(std::strtol(text, nullptr, 10));
}

}  // namespace

int main(int argc, char** argv) {
    if (argc < 3) {
        std::cerr
            << "usage: symbolic_fast cases.tsv out.tsv [options]\n"
               "  -A n -B n -C n     potential weights (default 18 24 11)\n"
               "  -deepen n          iterative deepening limit (default 5)\n"
               "  -deepen-nodes n    node budget for deepening (default 20000)\n"
               "  -astar n           best-first depth limit (default 20)\n"
               "  -astar-nodes n     node budget for best-first (default 40000)\n"
               "  -astar-weight n    depth weight in the best-first order,\n"
               "                     0 admissible, C greedy (default 0)\n"
               "  -beam n            beam depth limit (default 20)\n"
               "  -beam-width n      widest beam level, also tried at half\n"
               "                     this, 0 disables (default 4000)\n"
               "  -beam-variants n   beam scorings to try, 1 to 5 (default 5)\n"
               "  -safe n            last-resort exhaustive depth (default 9)\n"
               "  -safe-nodes n      node budget for it (default 2000000)\n"
               "  -j n               worker threads (default: all cores)\n"
               "  -shard i:n         solve only cases with index % n == i\n"
               "  -check             recount every node and compare\n";
        return 2;
    }

    Weights weights;
    Limits limits;
    int threads = 0;
    int shard = 0;
    int shards = 1;

    for (int index = 3; index < argc; ++index) {
        const std::string flag = argv[index];
        const auto value = [&]() -> const char* {
            if (index + 1 >= argc) {
                throw std::runtime_error("missing value for " + flag);
            }
            return argv[++index];
        };
        if (flag == "-A") {
            weights.a = as_int(value());
        } else if (flag == "-B") {
            weights.b = as_int(value());
        } else if (flag == "-C") {
            weights.c = as_int(value());
        } else if (flag == "-deepen") {
            limits.deepening_depth = as_int(value());
        } else if (flag == "-deepen-nodes") {
            limits.deepening_nodes = std::strtoull(value(), nullptr, 10);
        } else if (flag == "-astar") {
            limits.astar_depth = as_int(value());
        } else if (flag == "-astar-nodes") {
            limits.astar_nodes = std::strtoull(value(), nullptr, 10);
        } else if (flag == "-astar-weight") {
            limits.astar_depth_weight = as_int(value());
        } else if (flag == "-beam") {
            limits.beam_depth = as_int(value());
        } else if (flag == "-beam-width") {
            limits.beam_width = as_int(value());
        } else if (flag == "-beam-variants") {
            limits.beam_variants = as_int(value());
        } else if (flag == "-safe") {
            limits.safe_depth = as_int(value());
        } else if (flag == "-safe-nodes") {
            limits.safe_nodes = std::strtoull(value(), nullptr, 10);
        } else if (flag == "-j") {
            threads = as_int(value());
        } else if (flag == "-check") {
            limits.check = true;
        } else if (flag == "-shard") {
            const std::string text = value();
            const std::size_t colon = text.find(':');
            if (colon == std::string::npos) {
                std::cerr << "shard must look like i:n\n";
                return 2;
            }
            shard = as_int(text.substr(0, colon).c_str());
            shards = as_int(text.substr(colon + 1).c_str());
        } else {
            std::cerr << "unknown option: " << flag << '\n';
            return 2;
        }
    }

    if (limits.deepening_depth > kMaxDepth || limits.astar_depth > kMaxDepth ||
        limits.beam_depth > kMaxDepth || limits.safe_depth > kMaxDepth) {
        std::cerr << "depth limits must not exceed " << kMaxDepth << '\n';
        return 2;
    }
    if (shards < 1 || shard < 0 || shard >= shards) {
        std::cerr << "shard index must satisfy 0 <= i < n\n";
        return 2;
    }

    try {
        const auto cases = load_cases(argv[1]);
        std::vector<int> selected;
        for (int index = 0; index < static_cast<int>(cases.size()); ++index) {
            if (index % shards == shard) {
                selected.push_back(index);
            }
        }

        if (threads <= 0) {
            threads = static_cast<int>(std::thread::hardware_concurrency());
        }
        threads = std::max(1, std::min<int>(threads, static_cast<int>(selected.size())));
        threads = std::max(1, threads);

        std::vector<Result> results(selected.size());
        std::atomic<std::size_t> next{0};
        std::atomic<std::size_t> done{0};
        const auto started = std::chrono::steady_clock::now();

        const auto worker = [&]() {
            const auto search = std::make_unique<Search>(weights, limits);
            for (;;) {
                const std::size_t slot = next.fetch_add(1);
                if (slot >= selected.size()) {
                    return;
                }
                results[slot] = search->solve(cases[selected[slot]]);
                const std::size_t finished = done.fetch_add(1) + 1;
                if (finished % 5000 == 0) {
                    std::cerr << "done " << finished << " of " << selected.size()
                              << '\n';
                }
            }
        };

        std::vector<std::thread> pool;
        pool.reserve(threads - 1);
        for (int index = 1; index < threads; ++index) {
            pool.emplace_back(worker);
        }
        worker();
        for (std::thread& thread : pool) {
            thread.join();
        }
        const double elapsed =
            std::chrono::duration<double>(std::chrono::steady_clock::now() - started)
                .count();

        std::ofstream out(argv[2]);
        if (!out) {
            throw std::runtime_error("cannot open output file: " +
                                     std::string(argv[2]));
        }
        out << "id\tstatus\tdepth\tpath\tgenerated\tstage\tseconds\n";
        std::size_t passed = 0;
        std::size_t flips = 0;
        std::uint64_t generated = 0;
        for (std::size_t slot = 0; slot < selected.size(); ++slot) {
            const Result& result = results[slot];
            out << cases[selected[slot]].id << '\t' << result.status << '\t'
                << result.path.size() << '\t';
            for (std::size_t step = 0; step < result.path.size(); ++step) {
                if (step > 0) {
                    out << ',';
                }
                out << result.path[step];
            }
            out << '\t' << result.generated << '\t' << result.stage << '\t'
                << result.seconds << '\n';
            generated += result.generated;
            if (result.path.empty()) {
                continue;
            }
            ++passed;
            flips += result.path.size();
        }

        std::cerr << "cases=" << selected.size() << " pass=" << passed
                  << " unresolved=" << (selected.size() - passed)
                  << " mean_depth="
                  << (passed == 0 ? 0.0 : static_cast<double>(flips) / passed)
                  << " generated=" << generated << " threads=" << threads
                  << " seconds=" << elapsed << '\n';
        return 0;
    } catch (const std::exception& error) {
        std::cerr << error.what() << '\n';
        return 2;
    }
}
