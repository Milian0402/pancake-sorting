// Exhaustive paying-word search in the exact record source calculus.
//
// Byte-compatible with verify_gap_end_certificates.verify_path at weights
// (1799, 2395, 1100), end_credit 0: states are token/gap object sequences,
// moves are prefix reversals at object boundaries followed by greedy
// declared-edge chain merges (left to right), pass = drop >= 1100 * flips.
// Gaps are anonymous in search keys (identity/orientation never affect
// merges or potential).  BFS by layers with a global visited set; the
// structural ceiling (potential minus edge-component floor over 1100)
// bounds the depth, so full exhaustion proves a hold in this calculus.
//
// Input via argv: tokens string ("0,1;g;2,2;...") and edges string
// ("0-5,1-10,...").  Phase 1 finds the passing depth (if any); phase 2
// re-runs storing parents only for the passing layer's DFS reconstruction.
//
// Build: c++ -std=c++20 -O3 -DNDEBUG -march=native case_search.cpp -o case_search
// Usage: ./case_search "<tokens>" "<edges>" <nodeCapMillions> [maxDepth]

#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <queue>
#include <string>
#include <unordered_set>
#include <unordered_map>
#include <utility>
#include <vector>

namespace {

constexpr long A = 1799, B = 2395, C = 1100;
constexpr uint8_t GAP = 0xFF;

// An object is 2 bytes: (first, last) labels, or (GAP, GAP).
// A state is a byte string: 2 bytes per object.
using State = std::string;

bool edgeSet[64][64];
long gFlipWeight = 1100;  // priority-score weight only

State parseTokens(const char* text) {
    State out;
    const char* p = text;
    while (*p) {
        const char* end = strchr(p, ';');
        size_t len = end ? size_t(end - p) : strlen(p);
        std::string item(p, len);
        if (item == "g") {
            out.push_back(char(GAP));
            out.push_back(char(GAP));
        } else {
            int a, b;
            if (sscanf(item.c_str(), "%d,%d", &a, &b) != 2) {
                fprintf(stderr, "bad token %s\n", item.c_str());
                exit(2);
            }
            out.push_back(char(uint8_t(a)));
            out.push_back(char(uint8_t(b)));
        }
        p += len;
        if (end) ++p;
    }
    return out;
}

void parseEdges(const char* text) {
    memset(edgeSet, 0, sizeof edgeSet);
    const char* p = text;
    while (*p) {
        const char* end = strchr(p, ',');
        size_t len = end ? size_t(end - p) : strlen(p);
        std::string item(p, len);
        int a, b;
        if (sscanf(item.c_str(), "%d-%d", &a, &b) != 2) {
            fprintf(stderr, "bad edge %s\n", item.c_str());
            exit(2);
        }
        edgeSet[a][b] = edgeSet[b][a] = true;
        p += len;
        if (end) ++p;
    }
}

inline bool isGap(const State& s, size_t i) { return uint8_t(s[2 * i]) == GAP; }

long potential(const State& s) {
    long total = 0;
    for (size_t i = 0; i * 2 < s.size(); ++i) {
        if (isGap(s, i)) continue;
        total += (s[2 * i] == s[2 * i + 1]) ? A : B;
    }
    return total;
}

// Prefix reversal at object boundary `cut` (1-based object count), then
// greedy left-to-right chain merges on declared edges.
State advanceState(const State& s, size_t cut) {
    size_t n = s.size() / 2;
    State seq;
    seq.reserve(s.size());
    for (size_t i = cut; i-- > 0;) {
        seq.push_back(s[2 * i + 1]);
        seq.push_back(s[2 * i]);
    }
    seq.append(s, 2 * cut, std::string::npos);
    State out;
    out.reserve(seq.size());
    for (size_t i = 0; i * 2 < seq.size(); ++i) {
        uint8_t first = uint8_t(seq[2 * i]);
        uint8_t last = uint8_t(seq[2 * i + 1]);
        if (first != GAP && out.size() >= 2) {
            uint8_t prevLast = uint8_t(out[out.size() - 1]);
            if (prevLast != GAP && edgeSet[prevLast][first]) {
                out[out.size() - 1] = char(last);
                continue;
            }
        }
        out.push_back(char(first));
        out.push_back(char(last));
    }
    return out;
}

long componentFloor(const State& s) {
    // union-find over tokens joined by declared edges between endpoints
    std::vector<std::pair<uint8_t, uint8_t>> tokens;
    for (size_t i = 0; i * 2 < s.size(); ++i)
        if (!isGap(s, i))
            tokens.push_back({uint8_t(s[2 * i]), uint8_t(s[2 * i + 1])});
    std::vector<int> parent(tokens.size());
    for (size_t i = 0; i < parent.size(); ++i) parent[i] = int(i);
    std::vector<int> owner(64, -1);
    auto find = [&](int x) {
        while (parent[x] != x) x = parent[x] = parent[parent[x]];
        return x;
    };
    for (int a = 0; a < 64; ++a) owner[a] = -1;
    for (size_t i = 0; i < tokens.size(); ++i) {
        owner[tokens[i].first] = int(i);
        owner[tokens[i].second] = int(i);
    }
    for (int a = 0; a < 64; ++a)
        for (int b = a + 1; b < 64; ++b)
            if (edgeSet[a][b] && owner[a] >= 0 && owner[b] >= 0) {
                int ra = find(owner[a]), rb = find(owner[b]);
                if (ra != rb) parent[ra] = rb;
            }
    std::unordered_map<int, int> sizes;
    for (size_t i = 0; i < tokens.size(); ++i) ++sizes[find(int(i))];
    long floor = 0;
    for (auto& kv : sizes) {
        if (kv.second == 1) {
            auto& t = tokens[size_t(kv.first)];
            floor += (t.first == t.second) ? A : B;
        } else {
            floor += B;
        }
    }
    return floor;
}

// Minimum slack a passing word must have beyond paying for its flips
// (--debt=N). Used to search for words that also repay an earlier deficit.
long gDebt = 0;

struct Result {
    std::string status;
    long depth = 0;
    std::vector<int> path;
    long slack = 0;
    uint64_t generated = 0;
    long ceiling = 0;
};

// Depth-limited DFS used to reconstruct a path to any state whose drop pays
// at exactly `targetDepth` flips.
bool reconstruct(const State& s, long depth, long targetDepth, long initP,
                 std::vector<int>& path,
                 std::unordered_map<State, long>& bestDepth) {
    if (depth == targetDepth) return false;
    size_t n = s.size() / 2;
    for (size_t cut = 1; cut <= n; ++cut) {
        State child = advanceState(s, cut);
        if (child == s) continue;
        long d = depth + 1;
        if (initP - potential(child) >= C * d + gDebt) {
            path.push_back(int(cut));
            return true;
        }
        auto it = bestDepth.find(child);
        if (it != bestDepth.end() && it->second <= d) continue;
        bestDepth[child] = d;
        path.push_back(int(cut));
        if (reconstruct(child, d, targetDepth, initP, path, bestDepth)) return true;
        path.pop_back();
    }
    return false;
}

// Memory-slim best-first: states are interned into an arena; the visited map
// stores arena ids, and parent links are (id, cut) pairs.  Roughly 80 bytes
// per node all-in, so 250M nodes fit under 20GB.
Result internedBestFirst(const State& initial, uint64_t nodeCap, long maxDepth) {
    Result result;
    long initP = potential(initial);
    long floor = componentFloor(initial);
    long ceiling = (initP - floor) / C;
    if (maxDepth > 0 && maxDepth < ceiling) ceiling = maxDepth;
    result.ceiling = ceiling;

    // flat arena: SLOT bytes per state (1 length byte + payload)
    constexpr size_t SLOT = 64;
    std::vector<uint8_t> arena;
    arena.reserve(size_t(1) << 26);
    std::vector<uint8_t> depthOf;
    std::vector<std::pair<uint32_t, uint16_t>> parentCut;

    auto slotView = [&](uint32_t id) -> std::pair<const uint8_t*, size_t> {
        const uint8_t* base = arena.data() + size_t(id) * SLOT;
        return {base + 1, size_t(base[0])};
    };
    struct ArenaHash {
        std::vector<uint8_t>* arena;
        size_t operator()(uint32_t id) const {
            const uint8_t* base = arena->data() + size_t(id) * SLOT;
            size_t h = 1469598103934665603ull;
            for (size_t i = 0; i <= size_t(base[0]); ++i) {
                h ^= base[i];
                h *= 1099511628211ull;
            }
            return h;
        }
    };
    struct ArenaEq {
        std::vector<uint8_t>* arena;
        bool operator()(uint32_t a, uint32_t b) const {
            const uint8_t* pa = arena->data() + size_t(a) * SLOT;
            const uint8_t* pb = arena->data() + size_t(b) * SLOT;
            return pa[0] == pb[0] && memcmp(pa + 1, pb + 1, pa[0]) == 0;
        }
    };
    std::unordered_set<uint32_t, ArenaHash, ArenaEq> intern(
        1 << 20, ArenaHash{&arena}, ArenaEq{&arena});

    auto internState = [&](const State& s) -> std::pair<uint32_t, bool> {
        if (s.size() + 1 > SLOT) {
            fprintf(stderr, "state exceeds slot size\n");
            exit(3);
        }
        uint32_t id = uint32_t(arena.size() / SLOT);
        arena.resize(arena.size() + SLOT, 0);
        uint8_t* base = arena.data() + size_t(id) * SLOT;
        base[0] = uint8_t(s.size());
        memcpy(base + 1, s.data(), s.size());
        auto [it, inserted] = intern.insert(id);
        if (!inserted) {
            arena.resize(arena.size() - SLOT);
            return {*it, false};
        }
        depthOf.push_back(255);
        parentCut.push_back({0, 0});
        return {id, true};
    };
    auto stateOf = [&](uint32_t id) -> State {
        auto [data, len] = slotView(id);
        return State(reinterpret_cast<const char*>(data), len);
    };

    struct Node {
        long score;
        long drop;
        uint32_t id;
        uint8_t depth;
        bool operator<(const Node& other) const {
            if (score != other.score) return score < other.score;
            return drop < other.drop;
        }
    };
    std::priority_queue<Node> queue;
    auto [rootId, rootNew] = internState(initial);
    depthOf[rootId] = 0;
    queue.push({0, 0, rootId, 0});
    uint64_t generated = 1;

    while (!queue.empty()) {
        Node node = queue.top();
        queue.pop();
        if (depthOf[node.id] < node.depth) continue;
        if (node.depth >= ceiling) continue;
        State current = stateOf(node.id);
        size_t n = current.size() / 2;
        uint8_t depth = uint8_t(node.depth + 1);
        for (size_t cut = 1; cut <= n; ++cut) {
            State child = advanceState(current, cut);
            if (child == current) continue;
            long drop = initP - potential(child);
            if (drop >= C * long(depth) + gDebt) {
                result.status = "pass";
                result.depth = depth;
                result.slack = drop - C * long(depth) - gDebt;
                result.generated = generated;
                std::vector<int> path{int(cut)};
                uint32_t walk = node.id;
                while (walk != rootId) {
                    path.push_back(parentCut[walk].second);
                    walk = parentCut[walk].first;
                }
                std::reverse(path.begin(), path.end());
                result.path = path;
                return result;
            }
            auto [childId, isNew] = internState(child);
            if (!isNew && depthOf[childId] <= depth) continue;
            depthOf[childId] = depth;
            parentCut[childId] = {node.id, uint16_t(cut)};
            ++generated;
            if (generated >= nodeCap) {
                result.status = "resource_limit";
                result.depth = depth;
                result.generated = generated;
                return result;
            }
            queue.push({drop - gFlipWeight * long(depth), drop, childId, depth});
        }
    }
    result.status = "holds";
    result.depth = ceiling;
    result.generated = generated;
    return result;
}

// Best-first pass hunt: explore states in order of slack-so-far
// (drop - 1100*depth), which is admissible for finding *some* paying word
// fast without exhausting shallow layers.  Not a hold-proof: on exhaustion
// without a pass the caller reports resource_limit.
Result bestFirstSearch(const State& initial, uint64_t nodeCap, long maxDepth) {
    Result result;
    long initP = potential(initial);
    long floor = componentFloor(initial);
    long ceiling = (initP - floor) / C;
    if (maxDepth > 0 && maxDepth < ceiling) ceiling = maxDepth;
    result.ceiling = ceiling;

    struct Node {
        long score;
        long depth;
        State state;
        bool operator<(const Node& other) const { return score < other.score; }
    };
    std::priority_queue<Node> queue;
    std::unordered_map<State, long> bestDepth;
    std::unordered_map<State, std::pair<State, int>> parentOf;
    bestDepth.reserve(1 << 20);
    parentOf.reserve(1 << 20);
    queue.push({0, 0, initial});
    bestDepth[initial] = 0;
    uint64_t generated = 1;

    while (!queue.empty()) {
        Node node = queue.top();
        queue.pop();
        auto it = bestDepth.find(node.state);
        if (it != bestDepth.end() && it->second < node.depth) continue;
        if (node.depth >= ceiling) continue;
        size_t n = node.state.size() / 2;
        long depth = node.depth + 1;
        for (size_t cut = 1; cut <= n; ++cut) {
            State child = advanceState(node.state, cut);
            if (child == node.state) continue;
            long drop = initP - potential(child);
            if (drop >= C * depth + gDebt) {
                result.status = "pass";
                result.depth = depth;
                result.slack = drop - C * depth - gDebt;
                result.generated = generated;
                std::vector<int> path{int(cut)};
                State walk = node.state;
                while (walk != initial) {
                    auto entry = parentOf.find(walk);
                    if (entry == parentOf.end()) {
                        result.status = "reconstruction_failed";
                        break;
                    }
                    path.push_back(entry->second.second);
                    walk = entry->second.first;
                }
                std::reverse(path.begin(), path.end());
                result.path = path;
                return result;
            }
            auto found = bestDepth.find(child);
            if (found != bestDepth.end() && found->second <= depth) continue;
            bestDepth[child] = depth;
            parentOf[child] = {node.state, int(cut)};
            ++generated;
            if (generated >= nodeCap) {
                result.status = "resource_limit";
                result.depth = depth;
                result.generated = generated;
                return result;
            }
            queue.push({drop - C * depth, depth, std::move(child)});
        }
    }
    result.status = "holds";
    result.depth = ceiling;
    result.generated = generated;
    return result;
}

Result search(const State& initial, uint64_t nodeCap, long maxDepth) {
    Result result;
    long initP = potential(initial);
    long floor = componentFloor(initial);
    long ceiling = (initP - floor) / C;
    if (maxDepth > 0 && maxDepth < ceiling) ceiling = maxDepth;
    result.ceiling = ceiling;

    std::unordered_set<State> seen;
    seen.reserve(1 << 20);
    std::vector<State> frontier{initial};
    seen.insert(initial);
    uint64_t generated = 1;

    for (long depth = 1; depth <= ceiling; ++depth) {
        std::vector<State> next;
        long threshold = C * depth + gDebt;
        for (const State& s : frontier) {
            size_t n = s.size() / 2;
            for (size_t cut = 1; cut <= n; ++cut) {
                State child = advanceState(s, cut);
                if (child == s) continue;
                if (!seen.insert(child).second) continue;
                ++generated;
                if (initP - potential(child) >= threshold) {
                    result.status = "pass";
                    result.depth = depth;
                    result.slack = initP - potential(child) - threshold;
                    result.generated = generated;
                    // phase 2: rebuild one witness path
                    std::vector<int> path;
                    std::unordered_map<State, long> bestDepth;
                    bestDepth.reserve(1 << 20);
                    if (!reconstruct(initial, 0, depth, initP, path, bestDepth)) {
                        result.status = "reconstruction_failed";
                    }
                    result.path = path;
                    return result;
                }
                next.push_back(std::move(child));
                if (generated >= nodeCap) {
                    result.status = "resource_limit";
                    result.depth = depth;
                    result.generated = generated;
                    return result;
                }
            }
        }
        fprintf(stderr, "depth %ld: frontier %zu, generated %llu\n", depth,
                next.size(), (unsigned long long)generated);
        if (next.empty()) {
            result.status = "holds";
            result.depth = depth - 1;
            result.generated = generated;
            return result;
        }
        frontier = std::move(next);
    }
    result.status = "holds";
    result.depth = ceiling;
    result.generated = generated;
    return result;
}

}  // namespace

int main(int argc, char** argv) {
    if (argc < 4) {
        fprintf(stderr,
                "usage: case_search <tokens> <edges> <nodeCapMillions> [maxDepth]\n");
        return 2;
    }
    State initial = parseTokens(argv[1]);
    parseEdges(argv[2]);
    uint64_t nodeCap = uint64_t(atol(argv[3])) * 1000000ull;
    long maxDepth = 0;
    bool bestFirst = false;
    for (int i = 4; i < argc; ++i) {
        std::string arg = argv[i];
        if (arg == "--best-first") bestFirst = true;
        else if (arg.rfind("--debt=", 0) == 0) gDebt = atol(arg.c_str() + 7);
        else if (arg.rfind("--flip-weight=", 0) == 0)
            gFlipWeight = atol(arg.c_str() + 14);
        else maxDepth = atol(arg.c_str());
    }
    Result r = bestFirst ? internedBestFirst(initial, nodeCap, maxDepth)
                         : search(initial, nodeCap, maxDepth);
    printf("{\"status\": \"%s\", \"depth\": %ld, \"ceiling\": %ld, "
           "\"generated\": %llu, \"slack\": %ld, \"path\": [",
           r.status.c_str(), r.depth, r.ceiling,
           (unsigned long long)r.generated, r.slack);
    for (size_t i = 0; i < r.path.size(); ++i)
        printf("%s%d", i ? ", " : "", r.path[i]);
    printf("]}\n");
    return 0;
}
