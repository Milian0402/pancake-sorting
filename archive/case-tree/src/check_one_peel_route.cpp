// Exact audit of the first block-interior-cut experiment from PR #70.
//
// The input is the stubborn child 8-8c-a@8@5 at weights
// (singleton, block, flip) = (1799, 2395, 1100). The controller may use
// ordinary prefix reversals at tracked run boundaries and at most one cut
// immediately inside either endpoint of a tracked block. After that cut it
// may continue with arbitrary boundary reversals.
//
// An opaque block endpoint cut has two length outcomes: the exposed interior
// endpoint is already the other named endpoint (length two), or it is fresh
// (length at least three). This checker inserts both outcomes as separate
// controller moves. That is a relaxation of the real AND-OR problem because
// the controller is allowed to choose the hidden length outcome. Therefore a
// complete hold in this graph proves that no uniform one-peel strategy exists.
//
// The pre-peel state remembers whether every internal connection was opaque
// or was a direct named adjacency created by an earlier merge. This is needed
// because peeling a composite block can reveal an old named endpoint. Once
// the sole peel has occurred, ordinary endpoint states suffice.
//
// Build:
//   c++ -std=c++17 -O3 src/check_one_peel_route.cpp -o check_one_peel_route
// Optional parallel tail scan:
//   c++ -std=c++17 -O3 -fopenmp ...
// Run:
//   ./check_one_peel_route --smoke
//   ./check_one_peel_route --full

#include <algorithm>
#include <array>
#include <atomic>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <iostream>
#include <limits>
#include <string>
#include <unordered_set>
#include <utility>
#include <vector>

#ifdef _OPENMP
#include <omp.h>
#endif

namespace {

constexpr long SINGLETON_WEIGHT = 1799;
constexpr long BLOCK_WEIGHT = 2395;
constexpr long FLIP_COST = 1100;
constexpr long MAX_DROP_PER_FLIP = BLOCK_WEIGHT;
constexpr std::uint8_t GAP = 255;
constexpr std::uint8_t NO_ENDPOINT = 255;
constexpr std::uint8_t FRESH_ENDPOINT = 63;
constexpr int MAX_DEPTH = 10;

constexpr const char* CASE_NAME = "8-8c-a@8@5";
constexpr const char* CASE_TOKENS =
    "0,1;g;2,2;g;3,3;g;4,5;6,7;g;8,8;g;9,10;g;11,11;g";
constexpr const char* CASE_EDGES = "0-5,1-11,2-4,3-7,6-10,8-9";

bool declared_edge[64][64];

enum class Link : std::uint8_t { Opaque = 0, Direct = 1 };

struct Run {
    std::vector<std::uint8_t> ends;
    std::vector<Link> links;
};

struct Object {
    bool gap = false;
    Run run;
};

Run reverse_run(const Run& run) {
    Run result;
    result.ends.assign(run.ends.rbegin(), run.ends.rend());
    result.links.assign(run.links.rbegin(), run.links.rend());
    return result;
}

void validate_run(const Run& run) {
    assert(!run.ends.empty());
    assert(run.links.size() + 1 == run.ends.size());
}

void parse_edges(const std::string& text) {
    std::memset(declared_edge, 0, sizeof(declared_edge));
    std::size_t begin = 0;
    while (begin < text.size()) {
        std::size_t end = text.find(',', begin);
        if (end == std::string::npos) {
            end = text.size();
        }
        int left = -1;
        int right = -1;
        const std::string item = text.substr(begin, end - begin);
        if (std::sscanf(item.c_str(), "%d-%d", &left, &right) != 2 ||
            left < 0 || right < 0 || left >= 64 || right >= 64) {
            std::cerr << "bad edge: " << item << '\n';
            std::exit(2);
        }
        declared_edge[left][right] = true;
        declared_edge[right][left] = true;
        begin = end + 1;
    }
}

std::vector<Object> parse_tokens(const std::string& text) {
    std::vector<Object> objects;
    std::size_t begin = 0;
    while (begin <= text.size()) {
        std::size_t end = text.find(';', begin);
        if (end == std::string::npos) {
            end = text.size();
        }
        const std::string item = text.substr(begin, end - begin);
        if (!item.empty()) {
            if (item == "g") {
                objects.push_back(Object{true, {}});
            } else {
                int first = -1;
                int last = -1;
                if (std::sscanf(item.c_str(), "%d,%d", &first, &last) != 2 ||
                    first < 0 || last < 0 || first >= 63 || last >= 63) {
                    std::cerr << "bad token: " << item << '\n';
                    std::exit(2);
                }
                Run run;
                run.ends.push_back(static_cast<std::uint8_t>(first));
                if (first != last) {
                    run.links.push_back(Link::Opaque);
                    run.ends.push_back(static_cast<std::uint8_t>(last));
                }
                validate_run(run);
                objects.push_back(Object{false, std::move(run)});
            }
        }
        if (end == text.size()) {
            break;
        }
        begin = end + 1;
    }
    return objects;
}

// Compact pre-peel encoding. A gap is one zero byte. A run is its endpoint
// count, first endpoint, then (link type + 1, next endpoint) pairs.
std::string encode_pre(const std::vector<Object>& objects) {
    std::string encoded;
    for (const Object& object : objects) {
        if (object.gap) {
            encoded.push_back(char(0));
            continue;
        }
        validate_run(object.run);
        assert(object.run.ends.size() < 64);
        encoded.push_back(char(object.run.ends.size()));
        encoded.push_back(char(object.run.ends.front()));
        for (std::size_t index = 0; index < object.run.links.size(); ++index) {
            encoded.push_back(char(static_cast<std::uint8_t>(object.run.links[index]) + 1));
            encoded.push_back(char(object.run.ends[index + 1]));
        }
    }
    return encoded;
}

std::vector<Object> decode_pre(const std::string& encoded) {
    std::vector<Object> objects;
    std::size_t offset = 0;
    while (offset < encoded.size()) {
        const std::uint8_t length = static_cast<std::uint8_t>(encoded[offset++]);
        if (length == 0) {
            objects.push_back(Object{true, {}});
            continue;
        }
        if (offset >= encoded.size()) {
            std::abort();
        }
        Run run;
        run.ends.push_back(static_cast<std::uint8_t>(encoded[offset++]));
        for (std::uint8_t index = 1; index < length; ++index) {
            if (offset + 1 >= encoded.size()) {
                std::abort();
            }
            const std::uint8_t encoded_link =
                static_cast<std::uint8_t>(encoded[offset++]);
            if (encoded_link == 0 || encoded_link > 2) {
                std::abort();
            }
            run.links.push_back(static_cast<Link>(encoded_link - 1));
            run.ends.push_back(static_cast<std::uint8_t>(encoded[offset++]));
        }
        validate_run(run);
        objects.push_back(Object{false, std::move(run)});
    }
    return objects;
}

bool has_declared_edge(std::uint8_t left, std::uint8_t right) {
    return declared_edge[left][right];
}

void greedy_merge_pre(std::vector<Object>& objects) {
    std::vector<Object> result;
    result.reserve(objects.size());
    for (Object& object : objects) {
        if (!object.gap && !result.empty() && !result.back().gap &&
            has_declared_edge(result.back().run.ends.back(), object.run.ends.front())) {
            Run& previous = result.back().run;
            previous.links.push_back(Link::Direct);
            previous.ends.insert(
                previous.ends.end(), object.run.ends.begin(), object.run.ends.end());
            previous.links.insert(
                previous.links.end(), object.run.links.begin(), object.run.links.end());
            validate_run(previous);
        } else {
            result.push_back(std::move(object));
        }
    }
    objects.swap(result);
}

std::string flip_pre(const std::string& encoded, std::size_t cut) {
    std::vector<Object> objects = decode_pre(encoded);
    assert(cut >= 1 && cut <= objects.size());
    std::vector<Object> result;
    result.reserve(objects.size());
    for (std::size_t index = cut; index-- > 0;) {
        if (objects[index].gap) {
            result.push_back(Object{true, {}});
        } else {
            result.push_back(Object{false, reverse_run(objects[index].run)});
        }
    }
    for (std::size_t index = cut; index < objects.size(); ++index) {
        result.push_back(std::move(objects[index]));
    }
    greedy_merge_pre(result);
    return encode_pre(result);
}

long potential_pre(const std::string& encoded) {
    long value = 0;
    for (const Object& object : decode_pre(encoded)) {
        if (object.gap) {
            continue;
        }
        value += object.run.ends.size() == 1 ? SINGLETON_WEIGHT : BLOCK_WEIGHT;
    }
    return value;
}

enum class FlatKind : std::uint8_t { Gap = 0, Singleton = 1, Block = 2 };

struct FlatState {
    std::string encoded;
    std::uint8_t broken_left = NO_ENDPOINT;
    std::uint8_t broken_right = NO_ENDPOINT;
};

std::size_t flat_object_count(const std::string& encoded) {
    assert(encoded.size() % 3 == 0);
    return encoded.size() / 3;
}

std::uint8_t flat_first(const std::string& encoded, std::size_t index) {
    return static_cast<std::uint8_t>(encoded[3 * index]);
}

std::uint8_t flat_last(const std::string& encoded, std::size_t index) {
    return static_cast<std::uint8_t>(encoded[3 * index + 1]);
}

FlatKind flat_kind(const std::string& encoded, std::size_t index) {
    return static_cast<FlatKind>(static_cast<std::uint8_t>(encoded[3 * index + 2]));
}

bool flat_gap(const std::string& encoded, std::size_t index) {
    return flat_kind(encoded, index) == FlatKind::Gap;
}

void append_flat(
    std::string& encoded,
    std::uint8_t first,
    std::uint8_t last,
    FlatKind kind
) {
    encoded.push_back(char(first));
    encoded.push_back(char(last));
    encoded.push_back(char(static_cast<std::uint8_t>(kind)));
}

bool flat_edge(
    const FlatState& state,
    std::uint8_t left,
    std::uint8_t right
) {
    if (has_declared_edge(left, right)) {
        return true;
    }
    return state.broken_left != NO_ENDPOINT &&
           ((left == state.broken_left && right == state.broken_right) ||
            (left == state.broken_right && right == state.broken_left));
}

void greedy_merge_flat(FlatState& state) {
    std::string result;
    result.reserve(state.encoded.size());
    const std::size_t count = flat_object_count(state.encoded);
    for (std::size_t index = 0; index < count; ++index) {
        if (!flat_gap(state.encoded, index) && !result.empty()) {
            const std::size_t previous = flat_object_count(result) - 1;
            if (!flat_gap(result, previous) &&
                flat_edge(
                    state,
                    flat_last(result, previous),
                    flat_first(state.encoded, index))) {
                const std::uint8_t first = flat_first(result, previous);
                const std::uint8_t last = flat_last(state.encoded, index);
                result.resize(result.size() - 3);
                append_flat(result, first, last, FlatKind::Block);
                continue;
            }
        }
        append_flat(
            result,
            flat_first(state.encoded, index),
            flat_last(state.encoded, index),
            flat_kind(state.encoded, index));
    }
    state.encoded.swap(result);
}

FlatState collapse_to_flat(
    const std::vector<Object>& objects,
    std::uint8_t broken_left,
    std::uint8_t broken_right
) {
    FlatState state;
    state.broken_left = broken_left;
    state.broken_right = broken_right;
    for (const Object& object : objects) {
        if (object.gap) {
            append_flat(state.encoded, GAP, GAP, FlatKind::Gap);
        } else {
            validate_run(object.run);
            append_flat(
                state.encoded,
                object.run.ends.front(),
                object.run.ends.back(),
                object.run.ends.size() == 1 ? FlatKind::Singleton : FlatKind::Block);
        }
    }
    greedy_merge_flat(state);
    return state;
}

FlatState flip_flat(const FlatState& state, std::size_t cut) {
    const std::size_t count = flat_object_count(state.encoded);
    assert(cut >= 1 && cut <= count);
    FlatState result = state;
    result.encoded.clear();
    result.encoded.reserve(state.encoded.size());
    for (std::size_t index = cut; index-- > 0;) {
        if (flat_gap(state.encoded, index)) {
            append_flat(result.encoded, GAP, GAP, FlatKind::Gap);
        } else {
            append_flat(
                result.encoded,
                flat_last(state.encoded, index),
                flat_first(state.encoded, index),
                flat_kind(state.encoded, index));
        }
    }
    result.encoded.append(state.encoded, 3 * cut, std::string::npos);
    greedy_merge_flat(result);
    return result;
}

long potential_flat(const FlatState& state) {
    long value = 0;
    const std::size_t count = flat_object_count(state.encoded);
    for (std::size_t index = 0; index < count; ++index) {
        switch (flat_kind(state.encoded, index)) {
            case FlatKind::Gap:
                break;
            case FlatKind::Singleton:
                value += SINGLETON_WEIGHT;
                break;
            case FlatKind::Block:
                value += BLOCK_WEIGHT;
                break;
        }
    }
    return value;
}

// Return the relaxed outcomes of one physical endpoint-near interior cut.
// side == 0 cuts immediately after the top physical pancake.
// side == 1 cuts immediately before the bottom physical pancake.
std::vector<FlatState> split_outcomes(
    const std::string& encoded,
    std::size_t object_index,
    int side
) {
    const std::vector<Object> objects = decode_pre(encoded);
    if (object_index >= objects.size() || objects[object_index].gap ||
        objects[object_index].run.ends.size() < 2) {
        return {};
    }
    const Run& original = objects[object_index].run;
    const std::size_t link_index = side == 0 ? 0 : original.links.size() - 1;
    const bool direct = original.links[link_index] == Link::Direct;
    std::vector<FlatState> outcomes;

    auto add_outcome = [&](bool long_opaque_segment) {
        std::vector<Object> result;
        result.reserve(objects.size() + 1);
        std::uint8_t broken_left = NO_ENDPOINT;
        std::uint8_t broken_right = NO_ENDPOINT;

        if (side == 0) {
            // P [a ... b] R -> [a] reverse(P) [... b] R.
            const std::uint8_t peeled = original.ends.front();
            Run remainder = original;
            remainder.ends.erase(remainder.ends.begin());
            remainder.links.erase(remainder.links.begin());
            std::uint8_t exposed = remainder.ends.front();
            if (long_opaque_segment) {
                exposed = FRESH_ENDPOINT;
                remainder.ends.insert(remainder.ends.begin(), FRESH_ENDPOINT);
                remainder.links.insert(remainder.links.begin(), Link::Opaque);
            }
            Run singleton;
            singleton.ends.push_back(peeled);
            result.push_back(Object{false, std::move(singleton)});
            for (std::size_t index = object_index; index-- > 0;) {
                if (objects[index].gap) {
                    result.push_back(Object{true, {}});
                } else {
                    result.push_back(Object{false, reverse_run(objects[index].run)});
                }
            }
            result.push_back(Object{false, std::move(remainder)});
            for (std::size_t index = object_index + 1; index < objects.size(); ++index) {
                result.push_back(objects[index]);
            }
            broken_left = peeled;
            broken_right = exposed;
        } else {
            // P [a ... z b] R -> [z ... a] reverse(P) [b] R.
            const std::uint8_t peeled = original.ends.back();
            Run remainder = original;
            remainder.ends.pop_back();
            remainder.links.pop_back();
            std::uint8_t exposed = remainder.ends.back();
            if (long_opaque_segment) {
                exposed = FRESH_ENDPOINT;
                remainder.links.push_back(Link::Opaque);
                remainder.ends.push_back(FRESH_ENDPOINT);
            }
            result.push_back(Object{false, reverse_run(remainder)});
            for (std::size_t index = object_index; index-- > 0;) {
                if (objects[index].gap) {
                    result.push_back(Object{true, {}});
                } else {
                    result.push_back(Object{false, reverse_run(objects[index].run)});
                }
            }
            Run singleton;
            singleton.ends.push_back(peeled);
            result.push_back(Object{false, std::move(singleton)});
            for (std::size_t index = object_index + 1; index < objects.size(); ++index) {
                result.push_back(objects[index]);
            }
            broken_left = exposed;
            broken_right = peeled;
        }

        outcomes.push_back(collapse_to_flat(result, broken_left, broken_right));
    };

    if (direct) {
        add_outcome(false);
    } else {
        add_outcome(false);  // opaque segment has physical length one
        add_outcome(true);   // opaque segment has physical length at least two
    }
    return outcomes;
}

struct State {
    bool split_used = false;
    std::string encoded;
    std::uint8_t broken_left = NO_ENDPOINT;
    std::uint8_t broken_right = NO_ENDPOINT;

    bool operator==(const State& other) const {
        return split_used == other.split_used && encoded == other.encoded &&
               broken_left == other.broken_left && broken_right == other.broken_right;
    }
};

struct StateHash {
    std::size_t operator()(const State& state) const {
        std::size_t hash = 1469598103934665603ull;
        for (unsigned char byte : state.encoded) {
            hash ^= byte;
            hash *= 1099511628211ull;
        }
        hash ^= static_cast<std::size_t>(state.split_used);
        hash *= 1099511628211ull;
        hash ^= state.broken_left;
        hash *= 1099511628211ull;
        hash ^= state.broken_right;
        return hash;
    }
};

long potential(const State& state) {
    if (!state.split_used) {
        return potential_pre(state.encoded);
    }
    return potential_flat(FlatState{
        state.encoded, state.broken_left, state.broken_right});
}

std::size_t object_count(const State& state) {
    return state.split_used ? flat_object_count(state.encoded)
                            : decode_pre(state.encoded).size();
}

State boundary_flip(const State& state, std::size_t cut) {
    if (!state.split_used) {
        return State{false, flip_pre(state.encoded, cut), NO_ENDPOINT, NO_ENDPOINT};
    }
    FlatState next = flip_flat(
        FlatState{state.encoded, state.broken_left, state.broken_right}, cut);
    return State{true, std::move(next.encoded), next.broken_left, next.broken_right};
}

void append_unique(std::vector<State>& states, State&& candidate) {
    if (std::find(states.begin(), states.end(), candidate) == states.end()) {
        states.push_back(std::move(candidate));
    }
}

std::vector<State> successors(const State& state) {
    std::vector<State> result;
    const std::size_t count = object_count(state);
    result.reserve(count + 32);
    for (std::size_t cut = 1; cut <= count; ++cut) {
        State next = boundary_flip(state, cut);
        if (!(next == state)) {
            append_unique(result, std::move(next));
        }
    }
    if (!state.split_used) {
        const std::vector<Object> objects = decode_pre(state.encoded);
        for (std::size_t index = 0; index < objects.size(); ++index) {
            if (objects[index].gap || objects[index].run.ends.size() < 2) {
                continue;
            }
            for (int side = 0; side <= 1; ++side) {
                for (FlatState& outcome : split_outcomes(state.encoded, index, side)) {
                    append_unique(
                        result,
                        State{
                            true,
                            std::move(outcome.encoded),
                            outcome.broken_left,
                            outcome.broken_right});
                }
            }
        }
    }
    return result;
}

struct DisjointSet {
    std::array<int, 64> parent{};
    std::array<bool, 64> present{};

    DisjointSet() {
        for (int index = 0; index < 64; ++index) {
            parent[index] = index;
        }
    }

    int find(int value) {
        while (parent[value] != value) {
            parent[value] = parent[parent[value]];
            value = parent[value];
        }
        return value;
    }

    void unite(int left, int right) {
        left = find(left);
        right = find(right);
        if (left != right) {
            parent[left] = right;
        }
    }
};

long component_floor(const std::vector<Object>& initial) {
    DisjointSet dsu;
    for (const Object& object : initial) {
        if (object.gap) {
            continue;
        }
        for (std::uint8_t endpoint : object.run.ends) {
            dsu.present[endpoint] = true;
        }
        if (object.run.ends.size() > 1) {
            dsu.unite(object.run.ends.front(), object.run.ends.back());
        }
    }
    for (int left = 0; left < 64; ++left) {
        if (!dsu.present[left]) {
            continue;
        }
        for (int right = left + 1; right < 64; ++right) {
            if (dsu.present[right] && declared_edge[left][right]) {
                dsu.unite(left, right);
            }
        }
    }

    std::array<int, 64> labels{};
    std::array<bool, 64> contains_initial_block{};
    for (int endpoint = 0; endpoint < 64; ++endpoint) {
        if (dsu.present[endpoint]) {
            ++labels[dsu.find(endpoint)];
        }
    }
    for (const Object& object : initial) {
        if (!object.gap && object.run.ends.size() > 1) {
            contains_initial_block[dsu.find(object.run.ends.front())] = true;
        }
    }

    long floor = 0;
    for (int root = 0; root < 64; ++root) {
        if (labels[root] == 0) {
            continue;
        }
        floor += labels[root] == 1 && !contains_initial_block[root]
                     ? SINGLETON_WEIGHT
                     : BLOCK_WEIGHT;
    }
    return floor;
}

void atomic_max(std::atomic<long>& destination, long value) {
    long old = destination.load(std::memory_order_relaxed);
    while (old < value &&
           !destination.compare_exchange_weak(
               old, value, std::memory_order_relaxed)) {
    }
}

struct Metrics {
    std::array<std::uint64_t, MAX_DEPTH + 1> unique_frontier{};
    std::array<std::uint64_t, MAX_DEPTH + 1> actions{};
    std::array<std::uint64_t, MAX_DEPTH + 1> survivors{};
    std::array<long, MAX_DEPTH + 1> best_slack{};
};

struct AtomicMetrics {
    std::array<std::atomic<std::uint64_t>, MAX_DEPTH + 1> actions;
    std::array<std::atomic<std::uint64_t>, MAX_DEPTH + 1> survivors;
    std::array<std::atomic<long>, MAX_DEPTH + 1> best_slack;

    AtomicMetrics() {
        for (int depth = 0; depth <= MAX_DEPTH; ++depth) {
            actions[depth].store(0);
            survivors[depth].store(0);
            best_slack[depth].store(std::numeric_limits<long>::min());
        }
    }
};

struct TailContext {
    long initial_potential = 0;
    long floor = 0;
    int ceiling = 0;
    std::atomic<bool> found{false};
    std::atomic<int> found_depth{0};
    AtomicMetrics metrics;
};

void scan_tail(const State& state, int depth, TailContext& context) {
    if (context.found.load(std::memory_order_relaxed) || depth >= context.ceiling) {
        return;
    }
    const long parent_potential = potential(state);
    const int next_depth = depth + 1;
    for (State& child : successors(state)) {
        if (context.found.load(std::memory_order_relaxed)) {
            return;
        }
        context.metrics.actions[next_depth].fetch_add(1, std::memory_order_relaxed);
        const long child_potential = potential(child);
        if (parent_potential - child_potential > MAX_DROP_PER_FLIP) {
            std::cerr << "single-move drop exceeds the proved ceiling\n";
            std::abort();
        }
        if (child_potential < context.floor) {
            std::cerr << "state fell below component floor\n";
            std::abort();
        }
        const long drop = context.initial_potential - child_potential;
        const long slack = drop - FLIP_COST * next_depth;
        atomic_max(context.metrics.best_slack[next_depth], slack);
        if (slack >= 0) {
            context.found.store(true, std::memory_order_relaxed);
            context.found_depth.store(next_depth, std::memory_order_relaxed);
            return;
        }
        if (next_depth >= context.ceiling) {
            continue;
        }

        // Since one prefix reversal can lower the potential by at most B and
        // B > C, failure to reach the ceiling-depth threshold also rules out
        // payment at every earlier remaining depth.
        const long optimistic_drop =
            drop + (context.ceiling - next_depth) * MAX_DROP_PER_FLIP;
        if (optimistic_drop < context.ceiling * FLIP_COST) {
            continue;
        }
        context.metrics.survivors[next_depth].fetch_add(1, std::memory_order_relaxed);
        scan_tail(child, next_depth, context);
    }
}

void assert_flat_signature(
    const FlatState& state,
    const std::vector<std::array<int, 3>>& expected
) {
    assert(flat_object_count(state.encoded) == expected.size());
    for (std::size_t index = 0; index < expected.size(); ++index) {
        assert(flat_first(state.encoded, index) == expected[index][0]);
        assert(flat_last(state.encoded, index) == expected[index][1]);
        assert(static_cast<int>(flat_kind(state.encoded, index)) == expected[index][2]);
    }
}

void self_test() {
    std::memset(declared_edge, 0, sizeof(declared_edge));
    const std::string simple = encode_pre(parse_tokens("10,10;0,3;11,11"));
    const std::vector<FlatState> top = split_outcomes(simple, 1, 0);
    const std::vector<FlatState> bottom = split_outcomes(simple, 1, 1);
    assert(top.size() == 2);
    assert(bottom.size() == 2);

    assert_flat_signature(
        top[0],
        {{{0, 0, 1}, {10, 10, 1}, {3, 3, 1}, {11, 11, 1}}});
    assert_flat_signature(
        top[1],
        {{{0, 0, 1}, {10, 10, 1}, {63, 3, 2}, {11, 11, 1}}});
    assert_flat_signature(
        bottom[0],
        {{{0, 0, 1}, {10, 10, 1}, {3, 3, 1}, {11, 11, 1}}});
    assert_flat_signature(
        bottom[1],
        {{{63, 0, 2}, {10, 10, 1}, {3, 3, 1}, {11, 11, 1}}});

    // A named direct final connection has only one length outcome and reveals
    // the old endpoint, rather than a fresh symbol.
    parse_edges("1-2");
    std::vector<Object> composite = parse_tokens("0,1;2,2");
    greedy_merge_pre(composite);
    assert(composite.size() == 1);
    const std::vector<FlatState> direct_bottom =
        split_outcomes(encode_pre(composite), 0, 1);
    assert(direct_bottom.size() == 1);
    assert_flat_signature(
        direct_bottom[0],
        {{{1, 0, 2}, {2, 2, 1}}});
}

Metrics run_audit(bool full) {
    parse_edges(CASE_EDGES);
    const std::vector<Object> initial_objects = parse_tokens(CASE_TOKENS);
    const State root{false, encode_pre(initial_objects), NO_ENDPOINT, NO_ENDPOINT};
    const long initial_potential = potential(root);
    const long floor = component_floor(initial_objects);
    const int ceiling = static_cast<int>((initial_potential - floor) / FLIP_COST);
    if (initial_potential != 16776 || floor != 4790 || ceiling != 10) {
        std::cerr << "hard-case arithmetic changed unexpectedly\n";
        std::exit(2);
    }

    Metrics result;
    result.best_slack.fill(std::numeric_limits<long>::min());
    result.unique_frontier[0] = 1;
    result.survivors[0] = 1;

    const int stored_depth = full ? 5 : 3;
    std::vector<State> frontier{root};
    std::unordered_set<State, StateHash> seen;
    seen.reserve(full ? 3000000 : 20000);
    seen.insert(root);

    for (int depth = 1; depth <= stored_depth; ++depth) {
        std::vector<State> next;
        if (full) {
            next.reserve(frontier.size() * 8);
        }
        for (const State& state : frontier) {
            const long parent_potential = potential(state);
            for (State& child : successors(state)) {
                ++result.actions[depth];
                const long child_potential = potential(child);
                if (parent_potential - child_potential > MAX_DROP_PER_FLIP) {
                    std::cerr << "single-move drop exceeds the proved ceiling\n";
                    std::abort();
                }
                if (child_potential < floor) {
                    std::cerr << "state fell below component floor\n";
                    std::abort();
                }
                const long slack =
                    initial_potential - child_potential - FLIP_COST * depth;
                result.best_slack[depth] =
                    std::max(result.best_slack[depth], slack);
                if (slack >= 0) {
                    std::cerr << "one-peel route pays at depth " << depth << '\n';
                    std::exit(1);
                }
                if (seen.insert(child).second) {
                    next.push_back(std::move(child));
                }
            }
        }
        result.unique_frontier[depth] = next.size();
        result.survivors[depth] = next.size();
        frontier.swap(next);
    }

    if (!full) {
        if (result.unique_frontier[1] != 27 ||
            result.unique_frontier[2] != 557 ||
            result.unique_frontier[3] != 9922 ||
            result.best_slack[1] != -504 ||
            result.best_slack[2] != -401 ||
            result.best_slack[3] != -905) {
            std::cerr << "smoke census changed unexpectedly\n";
            std::exit(2);
        }
        return result;
    }

    TailContext context;
    context.initial_potential = initial_potential;
    context.floor = floor;
    context.ceiling = ceiling;

#ifdef _OPENMP
#pragma omp parallel for schedule(dynamic, 64)
#endif
    for (long long index = 0; index < static_cast<long long>(frontier.size()); ++index) {
        if (!context.found.load(std::memory_order_relaxed)) {
            scan_tail(frontier[static_cast<std::size_t>(index)], stored_depth, context);
        }
    }

    if (context.found.load(std::memory_order_relaxed)) {
        std::cerr << "one-peel route pays at depth "
                  << context.found_depth.load(std::memory_order_relaxed) << '\n';
        std::exit(1);
    }
    for (int depth = stored_depth + 1; depth <= ceiling; ++depth) {
        result.actions[depth] =
            context.metrics.actions[depth].load(std::memory_order_relaxed);
        result.survivors[depth] =
            context.metrics.survivors[depth].load(std::memory_order_relaxed);
        result.best_slack[depth] =
            context.metrics.best_slack[depth].load(std::memory_order_relaxed);
    }
    return result;
}

void print_metrics(const Metrics& metrics, bool full) {
    const int last_depth = full ? 10 : 3;
    std::cout << "case\t" << CASE_NAME << '\n';
    std::cout << "mode\t" << (full ? "full" : "smoke") << '\n';
    std::cout << "initial_potential\t16776\n";
    std::cout << "component_floor\t4790\n";
    std::cout << "structural_ceiling\t10\n";
    std::cout << "depth\tunique_frontier\tactions\tsurvivors\tbest_slack\n";
    for (int depth = 0; depth <= last_depth; ++depth) {
        std::cout << depth << '\t';
        if (depth <= (full ? 5 : 3)) {
            std::cout << metrics.unique_frontier[depth];
        } else {
            std::cout << "NA";
        }
        std::cout << '\t' << metrics.actions[depth]
                  << '\t' << metrics.survivors[depth] << '\t';
        if (depth == 0 ||
            metrics.best_slack[depth] == std::numeric_limits<long>::min()) {
            std::cout << "NA";
        } else {
            std::cout << metrics.best_slack[depth];
        }
        std::cout << '\n';
    }
    std::cout << "status\t"
              << (full ? "hold_through_structural_ceiling" : "smoke_pass")
              << '\n';
}

}  // namespace

int main(int argc, char** argv) {
    bool full = false;
    if (argc == 2 && std::string(argv[1]) == "--full") {
        full = true;
    } else if (argc == 2 && std::string(argv[1]) == "--smoke") {
        full = false;
    } else if (argc != 1) {
        std::cerr << "usage: " << argv[0] << " [--smoke|--full]\n";
        return 2;
    }

    self_test();
    print_metrics(run_audit(full), full);
    return 0;
}
