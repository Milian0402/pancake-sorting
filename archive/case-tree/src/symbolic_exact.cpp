// Exact certificate search for one symbolic pancake case.
//
// The staged symbolic_fast search is optimized for finding certificates. This
// program is optimized for the opposite question: after the heuristic fails,
// does any paying path exist in the finite symbolic state graph at all?
//
// A state is a sequence of tracked run tokens and wildcard gaps. A legal move
// reverses a prefix of whole symbolic objects and collapses every newly exposed
// declared target adjacency, exactly as verify_certificates does. For positive
// flip cost C, every paying path has bounded depth because the final state has
// at least one tracked run. A best-first search with an admissible component
// bound can therefore exhaust the complete reachable graph.
//
// "unresolved" in the output means complete rejection in this symbolic move
// model, not a budget failure. "budget" means the requested per-case state
// limit was reached before completeness.
//
// Build:
//   c++ -std=c++20 -O3 -DNDEBUG -march=native src/symbolic_exact.cpp \
//       -o symbolic_exact
//
// Run:
//   ./symbolic_exact cases.tsv out.tsv -A 13 -B 18 -C 8 -j 8

#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <queue>
#include <sstream>
#include <stdexcept>
#include <string>
#include <thread>
#include <unordered_map>
#include <vector>

namespace {

constexpr int kBase = 32;
constexpr int kMaxTokens = 32;
constexpr std::uint16_t kGap = 1023;

struct Weights {
    int singleton = 13;
    int block = 18;
    int flip = 8;
};

struct State {
    std::array<std::uint16_t, kMaxTokens> token{};
    std::uint8_t size = 0;

    bool operator==(const State& other) const {
        return size == other.size &&
               std::equal(token.begin(), token.begin() + size,
                          other.token.begin());
    }
};

struct StateHash {
    std::size_t operator()(const State& state) const noexcept {
        std::uint64_t hash =
            static_cast<std::uint64_t>(state.size) + 0x9e3779b97f4a7c15ULL;
        for (int index = 0; index < state.size; ++index) {
            hash ^= static_cast<std::uint64_t>(state.token[index]) +
                    0x9e3779b97f4a7c15ULL + (hash << 6) + (hash >> 2);
            hash *= 0xbf58476d1ce4e5b9ULL;
        }
        return static_cast<std::size_t>(hash ^ (hash >> 32));
    }
};

struct CaseDef {
    std::string id;
    State root;
    std::array<std::uint32_t, kBase> adjacency{};
    std::array<std::uint8_t, kBase> component{};
};

struct Counts {
    int singletons = 0;
    int blocks = 0;
    int optimistic_future = 0;
};

struct TrailNode {
    State state;
    std::int32_t parent = -1;
    std::uint8_t cut = 0;
    std::uint8_t depth = 0;
};

struct QueueNode {
    int lower_bound = 0;
    int spent_plus_potential = 0;
    int depth = 0;
    std::int32_t trail_index = 0;

    // std::priority_queue keeps the largest element, so reverse the numerical
    // comparisons to pop the smallest admissible lower bound first.
    bool operator<(const QueueNode& other) const {
        if (lower_bound != other.lower_bound) {
            return lower_bound > other.lower_bound;
        }
        if (spent_plus_potential != other.spent_plus_potential) {
            return spent_plus_potential > other.spent_plus_potential;
        }
        return depth < other.depth;
    }
};

struct Result {
    enum class Status { pass, unresolved, budget } status = Status::unresolved;
    std::vector<int> path;
    std::uint64_t generated = 0;
    std::uint64_t states = 0;
    double seconds = 0.0;
};

std::vector<std::string> split(const std::string& text, char delimiter) {
    std::vector<std::string> parts;
    std::stringstream stream(text);
    std::string part;
    while (std::getline(stream, part, delimiter)) {
        parts.push_back(part);
    }
    return parts;
}

int parse_node(const std::string& text) {
    std::size_t used = 0;
    const int node = std::stoi(text, &used);
    if (used != text.size() || node < 0 || node >= kBase) {
        throw std::runtime_error("invalid node id: " + text);
    }
    return node;
}

std::vector<CaseDef> load_cases(const std::string& path) {
    std::ifstream input(path);
    if (!input) {
        throw std::runtime_error("cannot open cases file: " + path);
    }

    std::vector<CaseDef> cases;
    std::string line;
    std::size_t line_number = 0;
    while (std::getline(input, line)) {
        ++line_number;
        if (line.empty()) {
            continue;
        }
        const auto columns = split(line, '\t');
        if (columns.empty() || columns[0] == "id") {
            continue;
        }
        if (columns.size() < 3) {
            throw std::runtime_error("cases line " + std::to_string(line_number) +
                                     ": fewer than three columns");
        }

        CaseDef definition;
        definition.id = columns[0];
        std::array<int, kBase> parent{};
        for (int node = 0; node < kBase; ++node) {
            parent[node] = node;
        }
        const auto find = [&](int node) {
            while (parent[node] != node) {
                parent[node] = parent[parent[node]];
                node = parent[node];
            }
            return node;
        };
        const auto unite = [&](int left, int right) {
            left = find(left);
            right = find(right);
            if (left != right) {
                parent[right] = left;
            }
        };

        for (const std::string& token : split(columns[2], ';')) {
            if (definition.root.size >= kMaxTokens) {
                throw std::runtime_error("cases line " +
                                         std::to_string(line_number) +
                                         ": too many objects");
            }
            if (token == "g") {
                definition.root.token[definition.root.size++] = kGap;
                continue;
            }
            const auto endpoints = split(token, ',');
            if (endpoints.size() != 2) {
                throw std::runtime_error("cases line " +
                                         std::to_string(line_number) +
                                         ": invalid token " + token);
            }
            const int left = parse_node(endpoints[0]);
            const int right = parse_node(endpoints[1]);
            definition.root.token[definition.root.size++] =
                static_cast<std::uint16_t>(left * kBase + right);
            if (left != right) {
                unite(left, right);
            }
        }

        if (columns.size() > 3 && !columns[3].empty()) {
            for (const std::string& text : split(columns[3], ',')) {
                const auto endpoints = split(text, '-');
                if (endpoints.size() != 2) {
                    throw std::runtime_error("cases line " +
                                             std::to_string(line_number) +
                                             ": invalid edge " + text);
                }
                const int left = parse_node(endpoints[0]);
                const int right = parse_node(endpoints[1]);
                definition.adjacency[left] |= 1u << right;
                definition.adjacency[right] |= 1u << left;
                unite(left, right);
            }
        }
        for (int node = 0; node < kBase; ++node) {
            definition.component[node] =
                static_cast<std::uint8_t>(find(node));
        }
        cases.push_back(std::move(definition));
    }
    return cases;
}

bool advance(const CaseDef& definition, const State& state, int cut,
             State& output) {
    std::array<std::uint16_t, kMaxTokens> buffer{};
    int count = 0;
    for (int index = cut - 1; index >= 0; --index) {
        const std::uint16_t token = state.token[index];
        buffer[count++] = token == kGap
                              ? kGap
                              : static_cast<std::uint16_t>(
                                    (token % kBase) * kBase + token / kBase);
    }
    for (int index = cut; index < state.size; ++index) {
        buffer[count++] = state.token[index];
    }

    output.size = 0;
    for (int index = 0; index < count; ++index) {
        const std::uint16_t token = buffer[index];
        if (token != kGap && output.size > 0 &&
            output.token[output.size - 1] != kGap) {
            const std::uint16_t previous = output.token[output.size - 1];
            if ((definition.adjacency[previous % kBase] >>
                 (token / kBase)) &
                1u) {
                output.token[output.size - 1] =
                    static_cast<std::uint16_t>((previous / kBase) * kBase +
                                               token % kBase);
                continue;
            }
        }
        output.token[output.size++] = token;
    }
    return !(output == state);
}

Counts count(const CaseDef& definition, const State& state,
             const Weights& weights) {
    Counts result;
    std::array<int, kBase> component_singletons{};
    std::array<int, kBase> component_blocks{};

    for (int index = 0; index < state.size; ++index) {
        const std::uint16_t token = state.token[index];
        if (token == kGap) {
            continue;
        }
        const int component = definition.component[token / kBase];
        if (token / kBase == token % kBase) {
            ++result.singletons;
            ++component_singletons[component];
        } else {
            ++result.blocks;
            ++component_blocks[component];
        }
    }

    for (int component = 0; component < kBase; ++component) {
        const int singletons = component_singletons[component];
        const int blocks = component_blocks[component];
        const int runs = singletons + blocks;
        if (runs <= 1) {
            continue;
        }
        // At least runs-1 flips are needed to merge a component to one block,
        // because a prefix reversal creates at most one new declared adjacency.
        // The expression is therefore an upper bound on any future net gain.
        const int gain = weights.singleton * singletons +
                         weights.block * blocks - weights.block -
                         weights.flip * (runs - 1);
        result.optimistic_future += std::max(0, gain);
    }
    return result;
}

Result solve(const CaseDef& definition, const Weights& weights,
             std::uint64_t node_budget) {
    const auto started = std::chrono::steady_clock::now();
    const Counts root_counts = count(definition, definition.root, weights);
    const int root_potential = weights.singleton * root_counts.singletons +
                               weights.block * root_counts.blocks;
    const int minimum_state_potential =
        std::min(weights.singleton, weights.block);
    const int maximum_depth =
        std::max(0, (root_potential - minimum_state_potential) / weights.flip);

    std::vector<TrailNode> trail;
    trail.push_back(TrailNode{definition.root, -1, 0, 0});
    std::priority_queue<QueueNode> queue;
    queue.push(QueueNode{root_potential - root_counts.optimistic_future,
                         root_potential, 0, 0});

    std::unordered_map<State, std::uint8_t, StateHash> shallowest;
    shallowest.emplace(definition.root, 0);

    Result result;
    while (!queue.empty()) {
        const QueueNode queued = queue.top();
        queue.pop();
        if (queued.lower_bound > root_potential) {
            break;
        }

        const TrailNode current = trail[queued.trail_index];
        if (current.depth >= maximum_depth) {
            continue;
        }

        for (int cut = 1; cut <= current.state.size; ++cut) {
            if (++result.generated > node_budget) {
                result.status = Result::Status::budget;
                goto finished;
            }
            State child;
            if (!advance(definition, current.state, cut, child)) {
                continue;
            }
            const int depth = current.depth + 1;
            const Counts child_counts = count(definition, child, weights);
            const int score = weights.flip * depth +
                              weights.singleton * child_counts.singletons +
                              weights.block * child_counts.blocks;
            if (score <= root_potential) {
                result.status = Result::Status::pass;
                result.path.resize(depth);
                result.path[depth - 1] = cut;
                int walk = queued.trail_index;
                while (walk > 0) {
                    const TrailNode& step = trail[walk];
                    result.path[step.depth - 1] = step.cut;
                    walk = step.parent;
                }
                goto finished;
            }
            if (depth >= maximum_depth) {
                continue;
            }
            const int lower_bound = score - child_counts.optimistic_future;
            if (lower_bound > root_potential) {
                continue;
            }

            const auto found = shallowest.find(child);
            if (found != shallowest.end() && found->second <= depth) {
                continue;
            }
            shallowest[child] = static_cast<std::uint8_t>(depth);
            const int index = static_cast<int>(trail.size());
            trail.push_back(TrailNode{child, queued.trail_index,
                                      static_cast<std::uint8_t>(cut),
                                      static_cast<std::uint8_t>(depth)});
            queue.push(QueueNode{lower_bound, score, depth, index});
        }
    }

finished:
    result.states = shallowest.size();
    result.seconds =
        std::chrono::duration<double>(std::chrono::steady_clock::now() - started)
            .count();
    return result;
}

const char* status_name(Result::Status status) {
    switch (status) {
        case Result::Status::pass:
            return "pass";
        case Result::Status::unresolved:
            return "unresolved";
        case Result::Status::budget:
            return "budget";
    }
    return "invalid";
}

int as_int(const char* text) {
    return static_cast<int>(std::strtol(text, nullptr, 10));
}

}  // namespace

int main(int argc, char** argv) {
    if (argc < 3) {
        std::cerr
            << "usage: symbolic_exact cases.tsv out.tsv [options]\n"
               "  -A n -B n -C n   potential weights (default 13 18 8)\n"
               "  -nodes n          generated-node budget per case\n"
               "                    (default 100000000)\n"
               "  -j n              worker threads (default: all cores)\n";
        return 2;
    }

    Weights weights;
    std::uint64_t node_budget = 100000000;
    int threads = 0;
    for (int index = 3; index < argc; ++index) {
        const std::string flag = argv[index];
        const auto value = [&]() -> const char* {
            if (index + 1 >= argc) {
                throw std::runtime_error("missing value for " + flag);
            }
            return argv[++index];
        };
        if (flag == "-A") {
            weights.singleton = as_int(value());
        } else if (flag == "-B") {
            weights.block = as_int(value());
        } else if (flag == "-C") {
            weights.flip = as_int(value());
        } else if (flag == "-nodes") {
            node_budget = std::strtoull(value(), nullptr, 10);
        } else if (flag == "-j") {
            threads = as_int(value());
        } else {
            throw std::runtime_error("unknown option: " + flag);
        }
    }
    if (weights.singleton <= 0 || weights.block <= 0 || weights.flip <= 0) {
        std::cerr << "all weights must be positive\n";
        return 2;
    }

    try {
        const auto cases = load_cases(argv[1]);
        if (threads <= 0) {
            threads = static_cast<int>(std::thread::hardware_concurrency());
        }
        threads = std::max(1, std::min(threads, static_cast<int>(cases.size())));

        std::vector<Result> results(cases.size());
        std::atomic<std::size_t> next{0};
        const auto worker = [&]() {
            for (;;) {
                const std::size_t index = next.fetch_add(1);
                if (index >= cases.size()) {
                    return;
                }
                results[index] = solve(cases[index], weights, node_budget);
            }
        };
        std::vector<std::thread> pool;
        for (int index = 1; index < threads; ++index) {
            pool.emplace_back(worker);
        }
        worker();
        for (std::thread& thread : pool) {
            thread.join();
        }

        std::ofstream output(argv[2]);
        if (!output) {
            throw std::runtime_error("cannot open output file: " +
                                     std::string(argv[2]));
        }
        output << "id\tstatus\tdepth\tpath\tgenerated\tstage\tseconds\n";
        std::size_t passed = 0;
        std::size_t unresolved = 0;
        std::size_t budget = 0;
        std::uint64_t generated = 0;
        std::uint64_t states = 0;
        for (std::size_t index = 0; index < cases.size(); ++index) {
            const Result& result = results[index];
            output << cases[index].id << '\t' << status_name(result.status) << '\t'
                   << result.path.size() << '\t';
            for (std::size_t step = 0; step < result.path.size(); ++step) {
                if (step > 0) {
                    output << ',';
                }
                output << result.path[step];
            }
            output << '\t' << result.generated << "\texact\t" << result.seconds
                   << '\n';
            passed += result.status == Result::Status::pass;
            unresolved += result.status == Result::Status::unresolved;
            budget += result.status == Result::Status::budget;
            generated += result.generated;
            states += result.states;
        }
        std::cerr << "cases=" << cases.size() << " pass=" << passed
                  << " unresolved=" << unresolved << " budget=" << budget
                  << " generated=" << generated << " states=" << states
                  << " threads=" << threads << '\n';
        return 0;
    } catch (const std::exception& error) {
        std::cerr << error.what() << '\n';
        return 2;
    }
}
