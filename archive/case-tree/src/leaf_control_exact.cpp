// Exact one-shot search for replacement macros in the published 18/11
// leaf calculus. `holds` is printed only after every state up to the target
// potential ceiling has been exhausted without hitting a resource limit.
//
// Build:
//   c++ -O3 -DNDEBUG -march=native -std=c++20 src/leaf_control_exact.cpp -o leaf_control_exact
// Usage:
//   ./leaf_control_exact cases.tsv A B C table_mb seconds_per_case

#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

namespace {

constexpr int kMaxObjects = 20;

struct Weights {
    int singleton = 13;
    int block = 18;
    int flip = 8;
};

// Encoded object, 12 bits:
//   0: anonymous gap
//   type 1: singleton, type 2: block
//   exposed left/right labels are 1..26, or zero for an anonymous block end.
inline std::uint16_t make_object(int type, int left, int right) {
    return static_cast<std::uint16_t>(type | (left << 2) | (right << 7));
}
inline int object_type(std::uint16_t value) { return value & 3; }
inline int left_end(std::uint16_t value) { return (value >> 2) & 31; }
inline int right_end(std::uint16_t value) { return (value >> 7) & 31; }
inline std::uint16_t reverse_object(std::uint16_t value) {
    if (value == 0 || object_type(value) == 1) return value;
    return make_object(2, right_end(value), left_end(value));
}
inline bool target_adjacent(int left, int right) {
    return left != 0 && right != 0 && std::abs(left - right) == 1;
}

struct State {
    std::uint8_t size = 0;
    std::uint8_t singletons = 0;
    std::uint8_t blocks = 0;
    std::array<std::uint16_t, kMaxObjects> objects{};
};

State parse_state(std::string text) {
    for (char& character : text) if (character == '|') character = ' ';
    State state;
    std::stringstream stream(text);
    std::string token;
    while (stream >> token) {
        if (state.size >= kMaxObjects) {
            throw std::runtime_error("state exceeds kMaxObjects");
        }
        std::uint16_t encoded = 0;
        if (token != "_") {
            if (token.find('*') != std::string::npos) {
                throw std::runtime_error("induction-marker leaves are not searched");
            }
            int letters = 0;
            for (char character : token) {
                letters += character >= 'A' && character <= 'Z';
            }
            const bool singleton =
                letters == 1 && token.find('~') == std::string::npos;
            const int left = !token.empty() && token.front() >= 'A' &&
                                     token.front() <= 'Z'
                                 ? token.front() - 'A' + 1
                                 : 0;
            const int right = !token.empty() && token.back() >= 'A' &&
                                      token.back() <= 'Z'
                                  ? token.back() - 'A' + 1
                                  : 0;
            encoded = make_object(singleton ? 1 : 2, left, right);
            if (singleton) ++state.singletons;
            else ++state.blocks;
        }
        state.objects[state.size++] = encoded;
    }
    return state;
}

inline int potential(const State& state, const Weights& weights) {
    return weights.singleton * state.singletons + weights.block * state.blocks;
}

struct Key {
    std::array<std::uint64_t, 4> words{};
};

Key state_key(const State& state) {
    Key key;
    int bit = 0;
    for (int index = 0; index < state.size; ++index) {
        const std::uint64_t value = state.objects[index];
        const int word = bit / 64;
        const int offset = bit % 64;
        key.words[word] |= value << offset;
        if (offset > 52) key.words[word + 1] |= value >> (64 - offset);
        bit += 12;
    }
    key.words[3] |= static_cast<std::uint64_t>(state.size) << 48;
    return key;
}

inline bool operator==(const Key& left, const Key& right) {
    return left.words == right.words;
}

std::uint64_t mix64(std::uint64_t value) {
    value ^= value >> 30;
    value *= 0xbf58476d1ce4e5b9ULL;
    value ^= value >> 27;
    value *= 0x94d049bb133111ebULL;
    value ^= value >> 31;
    return value;
}

std::uint64_t key_hash(const Key& key) {
    return mix64(key.words[0] ^ mix64(key.words[1] + 0x9e3779b97f4a7c15ULL) ^
                 mix64(key.words[2] + 0x243f6a8885a308d3ULL) ^
                 mix64(key.words[3] + 0x13198a2e03707344ULL));
}

struct Slot {
    Key key;
    std::uint32_t epoch = 0;
    std::uint8_t depth = 0;
    std::uint8_t padding[3]{};
};

class DepthTable {
  public:
    explicit DepthTable(std::size_t megabytes) {
        const std::size_t bytes = megabytes << 20;
        std::size_t capacity = 1;
        while ((capacity << 1) * sizeof(Slot) <= bytes) capacity <<= 1;
        slots_.resize(capacity);
        mask_ = capacity - 1;
    }

    void reset() {
        ++epoch_;
        if (epoch_ == 0) {
            std::fill(slots_.begin(), slots_.end(), Slot{});
            epoch_ = 1;
        }
        used_ = 0;
        full_ = false;
    }

    // Returns true when an equal state was already reached no later.
    bool dominated(const Key& key, std::uint8_t depth) {
        std::size_t position = key_hash(key) & mask_;
        for (std::size_t probes = 0; probes < slots_.size(); ++probes) {
            Slot& slot = slots_[position];
            if (slot.epoch != epoch_) {
                if ((used_ + 1) * 10 > slots_.size() * 8) {
                    full_ = true;
                    return true;
                }
                slot.key = key;
                slot.depth = depth;
                slot.epoch = epoch_;
                ++used_;
                return false;
            }
            if (slot.key == key) {
                if (slot.depth <= depth) return true;
                slot.depth = depth;
                return false;
            }
            position = (position + 1) & mask_;
        }
        full_ = true;
        return true;
    }

    bool full() const { return full_; }
    std::size_t used() const { return used_; }

  private:
    std::vector<Slot> slots_;
    std::size_t mask_ = 0;
    std::size_t used_ = 0;
    std::uint32_t epoch_ = 0;
    bool full_ = false;
};

void merge_at(State& state, int index) {
    const int left_type = object_type(state.objects[index]);
    const int right_type = object_type(state.objects[index + 1]);
    if (left_type == 1 && right_type == 1) {
        state.singletons -= 2;
        ++state.blocks;
    } else if (left_type == 1 || right_type == 1) {
        --state.singletons;
    } else {
        --state.blocks;
    }
    state.objects[index] = make_object(
        2, left_end(state.objects[index]), right_end(state.objects[index + 1]));
    for (int cursor = index + 1; cursor + 1 < state.size; ++cursor) {
        state.objects[cursor] = state.objects[cursor + 1];
    }
    state.objects[state.size - 1] = 0;
    --state.size;
}

struct AppliedMove {
    State state;
    bool merged = false;
};

AppliedMove apply_move(const State& input, int cut) {
    State output = input;
    for (int index = 0; index < cut; ++index) {
        output.objects[index] = reverse_object(input.objects[cut - 1 - index]);
    }
    bool merged = false;
    // A collapsed prefix reversal preserves every old internal adjacency and
    // creates only the cut-boundary adjacency. A contraction cannot expose a
    // second new junction, so at most one merge is possible.
    if (cut < output.size) {
        const int index = cut - 1;
        const auto left = output.objects[index];
        const auto right = output.objects[index + 1];
        if (left != 0 && right != 0 &&
            target_adjacent(right_end(left), left_end(right))) {
            merge_at(output, index);
            merged = true;
        }
    }
    return {output, merged};
}

bool collapsed(const State& state) {
    for (int index = 0; index + 1 < state.size; ++index) {
        const auto left = state.objects[index];
        const auto right = state.objects[index + 1];
        if (left != 0 && right != 0 &&
            target_adjacent(right_end(left), left_end(right))) return false;
    }
    return true;
}

int optimistic_future_balance(const State& state, const Weights& weights) {
    const int merges = state.singletons + state.blocks - 1;
    if (merges <= 0) return 0;
    const int singleton_singleton =
        2 * weights.singleton - weights.block - weights.flip;
    const int singleton_block = weights.singleton - weights.flip;
    const int block_block = weights.block - weights.flip;
    if (singleton_singleton >= 0 && singleton_block >= 0 && block_block >= 0) {
        // With no negative merge type, performing every remaining merge is
        // optimal. Total potential drop and merge count are order-independent.
        return potential(state, weights) - weights.block - weights.flip * merges;
    }
    const int best = std::max(
        {0, singleton_singleton, singleton_block, block_block});
    return merges * best;
}

int next_merge_opportunities(const State& state) {
    int score = 0;
    for (int cut = 1; cut < state.size; ++cut) {
        if (cut == 1 && reverse_object(state.objects[0]) == state.objects[0]) {
            continue;
        }
        if (apply_move(state, cut).merged) ++score;
    }
    return score;
}

struct Candidate {
    State state;
    int cut = 0;
    int balance = 0;
    int bound = 0;
    int opportunities = 0;
    bool merged = false;
    bool goal = false;
};

enum class Verdict { cracked, holds, resource_limit };

struct Result {
    Verdict verdict = Verdict::resource_limit;
    std::vector<int> cuts;
    std::uint64_t nodes = 0;
    std::size_t states = 0;
    int ceiling = 0;
    double seconds = 0.0;
};

class Searcher {
  public:
    Searcher(Weights weights, std::size_t table_megabytes, int seconds)
        : weights_(weights), table_(table_megabytes), seconds_(seconds) {}

    Result solve(const State& start) {
        result_ = Result{};
        nodes_ = 0;
        resource_limited_ = false;
        path_.clear();
        answer_.clear();
        start_potential_ = potential(start, weights_);
        result_.ceiling = start_potential_ / weights_.flip;
        deadline_ = std::chrono::steady_clock::now() +
                    std::chrono::seconds(seconds_);
        table_.reset();
        table_.dominated(state_key(start), 0);
        const auto began = std::chrono::steady_clock::now();
        const bool found = dfs(start, 0, 0, true);
        result_.seconds = std::chrono::duration<double>(
                              std::chrono::steady_clock::now() - began)
                              .count();
        result_.nodes = nodes_;
        result_.states = table_.used();
        if (found) {
            result_.verdict = Verdict::cracked;
            result_.cuts = answer_;
        } else if (resource_limited_) {
            result_.verdict = Verdict::resource_limit;
        } else {
            result_.verdict = Verdict::holds;
        }
        return result_;
    }

  private:
    bool dfs(const State& state, int depth, int previous_cut,
             bool previous_merged) {
        ++nodes_;
        if ((nodes_ & 0xfffULL) == 0 &&
            std::chrono::steady_clock::now() >= deadline_) {
            resource_limited_ = true;
            return false;
        }
        if (depth >= result_.ceiling) return false;
        const int balance =
            start_potential_ - potential(state, weights_) - weights_.flip * depth;
        if (balance + optimistic_future_balance(state, weights_) < 0) return false;

        std::array<Candidate, kMaxObjects> candidates;
        int count = 0;
        for (int cut = 1; cut <= state.size; ++cut) {
            if (cut == 1 && reverse_object(state.objects[0]) == state.objects[0]) {
                continue;
            }
            if (!previous_merged && cut == previous_cut) continue;
            AppliedMove move = apply_move(state, cut);
            if (state_key(move.state) == state_key(state)) continue;
            const int next_depth = depth + 1;
            const int next_balance = start_potential_ -
                                     potential(move.state, weights_) -
                                     weights_.flip * next_depth;
            const bool goal = next_balance >= 0;
            const int bound = next_balance +
                              optimistic_future_balance(move.state, weights_);
            if (!goal && bound < 0) continue;
            candidates[count++] = Candidate{
                move.state,
                cut,
                next_balance,
                bound,
                next_merge_opportunities(move.state),
                move.merged,
                goal,
            };
        }
        std::sort(candidates.begin(), candidates.begin() + count,
                  [](const Candidate& left, const Candidate& right) {
                      if (left.goal != right.goal) return left.goal > right.goal;
                      if (left.balance != right.balance)
                          return left.balance > right.balance;
                      if (left.opportunities != right.opportunities)
                          return left.opportunities > right.opportunities;
                      if (left.bound != right.bound) return left.bound > right.bound;
                      return left.cut < right.cut;
                  });

        for (int index = 0; index < count; ++index) {
            Candidate& candidate = candidates[index];
            path_.push_back(candidate.cut);
            if (candidate.goal) {
                answer_ = path_;
                return true;
            }
            const auto key = state_key(candidate.state);
            if (!table_.dominated(key, static_cast<std::uint8_t>(depth + 1)) &&
                dfs(candidate.state, depth + 1, candidate.cut,
                    candidate.merged)) {
                return true;
            }
            path_.pop_back();
            if (table_.full() || resource_limited_) {
                resource_limited_ = true;
                return false;
            }
        }
        return false;
    }

    Weights weights_;
    DepthTable table_;
    int seconds_ = 0;
    int start_potential_ = 0;
    std::uint64_t nodes_ = 0;
    bool resource_limited_ = false;
    std::vector<int> path_;
    std::vector<int> answer_;
    Result result_;
    std::chrono::steady_clock::time_point deadline_;
};

const char* verdict_name(Verdict verdict) {
    switch (verdict) {
        case Verdict::cracked: return "cracked";
        case Verdict::holds: return "holds";
        case Verdict::resource_limit: return "resource_limit";
    }
    return "unknown";
}

} // namespace

int main(int argc, char** argv) {
    if (argc != 7) {
        std::fprintf(stderr,
                     "usage: %s cases.tsv A B C table_mb seconds_per_case\n",
                     argv[0]);
        return 2;
    }
    const Weights weights{
        std::atoi(argv[2]), std::atoi(argv[3]), std::atoi(argv[4])};
    if (weights.singleton <= 0 || weights.block <= 0 || weights.flip <= 0) {
        std::fprintf(stderr, "weights must be positive\n");
        return 2;
    }
    const std::size_t table_megabytes = std::strtoull(argv[5], nullptr, 10);
    const int seconds = std::atoi(argv[6]);
    std::ifstream input(argv[1]);
    if (!input) {
        std::perror(argv[1]);
        return 2;
    }

    std::string line;
    while (std::getline(input, line)) {
        const auto tab = line.find('\t');
        if (tab == std::string::npos) continue;
        const std::string name = line.substr(0, tab);
        try {
            const State state = parse_state(line.substr(tab + 1));
            if (!collapsed(state)) {
                std::printf("%s\tinvalid_start\t0\t-\t0\t0\t0\t0\n",
                            name.c_str());
                continue;
            }
            Searcher searcher(weights, table_megabytes, seconds);
            const Result result = searcher.solve(state);
            std::printf("%s\t%s\t%zu\t", name.c_str(),
                        verdict_name(result.verdict), result.cuts.size());
            if (result.cuts.empty()) {
                std::printf("-");
            } else {
                for (std::size_t index = 0; index < result.cuts.size(); ++index) {
                    if (index) std::putchar(',');
                    std::printf("%d", result.cuts[index]);
                }
            }
            std::printf("\t%llu\t%zu\t%d\t%.6f\n",
                        static_cast<unsigned long long>(result.nodes),
                        result.states, result.ceiling, result.seconds);
            std::fflush(stdout);
        } catch (const std::exception& error) {
            std::printf("%s\tinvalid_start\t0\t-\t0\t0\t0\t0\n",
                        name.c_str());
            std::fprintf(stderr, "%s: %s\n", name.c_str(), error.what());
        }
    }
    return 0;
}
