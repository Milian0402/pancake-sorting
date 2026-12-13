// Exact candidate search for an end-aware cyclic-run potential.
//
// This program searches the finite tracked symbolic state graph. It treats a
// gap as one opaque object and therefore does not, by itself, prove that an end
// credit is valid for every filling of that gap. Every retained path must be
// replayed by verify_gap_end_certificates.py, which preserves gap identity,
// orientation, emptiness, and endpoint run types.
//
// Potential used for candidate discovery:
//
//   Phi = A*S + B*B - E*T_known,
//
// where T_known counts tracked nonsingleton tokens visibly occupying the top
// or bottom of the symbolic state. Search is complete for this tracked state
// model up to the exact maximum paying depth, or through an explicit smaller
// --maximum-depth cap. "unresolved" means complete rejection through that
// chosen depth; "budget" means the optional generated-node limit was reached.
//
// Build:
//   c++ -std=c++20 -O3 -DNDEBUG -march=native src/end_potential_exact.cpp -o end_potential_exact
//
// Run:
//   ./end_potential_exact cases.tsv results.tsv --threads 8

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
    int block = 26;
    int end_credit = 2;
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
        for (std::size_t index = 0; index < state.size; ++index) {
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
};

struct TrailNode {
    State state;
    std::int32_t parent = -1;
    std::uint8_t cut = 0;
    std::uint8_t depth = 0;
};

struct Result {
    enum class Status { pass, unresolved, budget } status = Status::unresolved;
    std::vector<int> path;
    std::uint64_t generated = 0;
    std::uint64_t states = 0;
    double seconds = 0.0;
};

enum class SearchOrder { breadth_first, best_first };

struct FrontierEntry {
    int score = 0;
    std::uint8_t depth = 0;
    std::int32_t trail_index = 0;
};

struct WorseFrontierEntry {
    bool operator()(const FrontierEntry& left,
                    const FrontierEntry& right) const noexcept {
        if (left.score != right.score) {
            return left.score > right.score;
        }
        if (left.depth != right.depth) {
            return left.depth > right.depth;
        }
        return left.trail_index > right.trail_index;
    }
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
        for (const std::string& item : split(columns[2], ';')) {
            if (definition.root.size >= kMaxTokens) {
                throw std::runtime_error("cases line " +
                                         std::to_string(line_number) +
                                         ": too many symbolic objects");
            }
            if (item == "g") {
                definition.root.token[definition.root.size++] = kGap;
                continue;
            }
            const auto endpoints = split(item, ',');
            if (endpoints.size() != 2) {
                throw std::runtime_error("cases line " +
                                         std::to_string(line_number) +
                                         ": invalid token " + item);
            }
            const int left = parse_node(endpoints[0]);
            const int right = parse_node(endpoints[1]);
            definition.root.token[definition.root.size++] =
                static_cast<std::uint16_t>(left * kBase + right);
        }
        if (definition.root.size == 0) {
            throw std::runtime_error("cases line " +
                                     std::to_string(line_number) +
                                     ": empty symbolic state");
        }

        if (columns.size() > 3 && !columns[3].empty()) {
            for (const std::string& item : split(columns[3], ',')) {
                const auto endpoints = split(item, '-');
                if (endpoints.size() != 2) {
                    throw std::runtime_error("cases line " +
                                             std::to_string(line_number) +
                                             ": invalid edge " + item);
                }
                const int left = parse_node(endpoints[0]);
                const int right = parse_node(endpoints[1]);
                definition.adjacency[static_cast<std::size_t>(left)] |=
                    1u << right;
                definition.adjacency[static_cast<std::size_t>(right)] |=
                    1u << left;
            }
        }
        cases.push_back(std::move(definition));
    }
    return cases;
}

int left_endpoint(std::uint16_t token) { return token / kBase; }
int right_endpoint(std::uint16_t token) { return token % kBase; }
bool is_block(std::uint16_t token) {
    return token != kGap && left_endpoint(token) != right_endpoint(token);
}

std::uint16_t reverse_token(std::uint16_t token) {
    if (token == kGap) {
        return kGap;
    }
    return static_cast<std::uint16_t>(right_endpoint(token) * kBase +
                                      left_endpoint(token));
}

bool advance(const CaseDef& definition, const State& state, int cut,
             State& output) {
    std::array<std::uint16_t, kMaxTokens> sequence{};
    int count = 0;
    for (int index = cut - 1; index >= 0; --index) {
        sequence[static_cast<std::size_t>(count++)] =
            reverse_token(state.token[static_cast<std::size_t>(index)]);
    }
    for (int index = cut; index < state.size; ++index) {
        sequence[static_cast<std::size_t>(count++)] =
            state.token[static_cast<std::size_t>(index)];
    }

    output.size = 0;
    for (int index = 0; index < count; ++index) {
        const std::uint16_t token =
            sequence[static_cast<std::size_t>(index)];
        if (token != kGap && output.size > 0 &&
            output.token[output.size - 1] != kGap) {
            const std::uint16_t previous = output.token[output.size - 1];
            if ((definition.adjacency[static_cast<std::size_t>(
                     right_endpoint(previous))] >>
                 left_endpoint(token)) &
                1u) {
                output.token[output.size - 1] = static_cast<std::uint16_t>(
                    left_endpoint(previous) * kBase + right_endpoint(token));
                continue;
            }
        }
        output.token[output.size++] = token;
    }
    return !(output == state);
}

int potential(const State& state, const Weights& weights) {
    int singletons = 0;
    int blocks = 0;
    for (std::size_t index = 0; index < state.size; ++index) {
        const std::uint16_t token = state.token[index];
        if (token == kGap) {
            continue;
        }
        if (is_block(token)) {
            ++blocks;
        } else {
            ++singletons;
        }
    }

    int visible_block_ends = 0;
    if (state.size > 0 && is_block(state.token[0])) {
        ++visible_block_ends;
    }
    if (state.size > 0 && is_block(state.token[state.size - 1])) {
        ++visible_block_ends;
    }
    return weights.singleton * singletons + weights.block * blocks -
           weights.end_credit * visible_block_ends;
}

Result solve(const CaseDef& definition, const Weights& weights,
             std::uint64_t generated_budget, int requested_maximum_depth,
             SearchOrder search_order) {
    const auto started = std::chrono::steady_clock::now();
    const int root_potential = potential(definition.root, weights);
    const int minimum_object_potential =
        std::min(weights.singleton, weights.block - 2 * weights.end_credit);
    if (minimum_object_potential <= 0 || weights.flip <= 0) {
        throw std::runtime_error("weights must leave every nonempty state positive");
    }
    int maximum_depth =
        std::max(0, (root_potential - minimum_object_potential) / weights.flip);
    if (requested_maximum_depth >= 0) {
        maximum_depth = std::min(maximum_depth, requested_maximum_depth);
    }

    std::vector<TrailNode> trail;
    trail.push_back(TrailNode{definition.root, -1, 0, 0});
    std::size_t queue_index = 0;
    std::priority_queue<FrontierEntry, std::vector<FrontierEntry>,
                        WorseFrontierEntry>
        best_frontier;
    if (search_order == SearchOrder::best_first) {
        best_frontier.push(FrontierEntry{root_potential, 0, 0});
    }

    std::unordered_map<State, std::uint8_t, StateHash> shallowest;
    shallowest.emplace(definition.root, 0);

    Result result;
    while (search_order == SearchOrder::best_first ? !best_frontier.empty()
                                                    : queue_index < trail.size()) {
        const std::int32_t parent_index =
            search_order == SearchOrder::best_first
                ? best_frontier.top().trail_index
                : static_cast<std::int32_t>(queue_index++);
        if (search_order == SearchOrder::best_first) {
            best_frontier.pop();
        }
        const TrailNode current = trail[static_cast<std::size_t>(parent_index)];
        const auto current_depth = shallowest.find(current.state);
        if (current_depth != shallowest.end() &&
            current_depth->second < current.depth) {
            continue;
        }
        if (current.depth >= maximum_depth) {
            continue;
        }

        for (int cut = 1; cut <= current.state.size; ++cut) {
            if (++result.generated > generated_budget) {
                result.status = Result::Status::budget;
                goto finished;
            }

            State child;
            if (!advance(definition, current.state, cut, child)) {
                continue;
            }
            const int depth = current.depth + 1;
            if (weights.flip * depth + potential(child, weights) <=
                root_potential) {
                result.status = Result::Status::pass;
                result.path.resize(static_cast<std::size_t>(depth));
                result.path[static_cast<std::size_t>(depth - 1)] = cut;
                int walk = parent_index;
                while (walk > 0) {
                    const TrailNode& step =
                        trail[static_cast<std::size_t>(walk)];
                    result.path[static_cast<std::size_t>(step.depth - 1)] =
                        step.cut;
                    walk = step.parent;
                }
                goto finished;
            }

            if (depth >= maximum_depth) {
                continue;
            }
            const auto found = shallowest.find(child);
            if (found != shallowest.end() && found->second <= depth) {
                continue;
            }
            shallowest[child] = static_cast<std::uint8_t>(depth);
            trail.push_back(TrailNode{
                child,
                parent_index,
                static_cast<std::uint8_t>(cut),
                static_cast<std::uint8_t>(depth),
            });
            if (search_order == SearchOrder::best_first) {
                best_frontier.push(FrontierEntry{
                    weights.flip * depth + potential(child, weights),
                    static_cast<std::uint8_t>(depth),
                    static_cast<std::int32_t>(trail.size() - 1),
                });
            }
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

int parse_int(const char* text) {
    return static_cast<int>(std::strtol(text, nullptr, 10));
}

}  // namespace

int main(int argc, char** argv) {
    if (argc < 3) {
        std::cerr
            << "usage: end_potential_exact cases.tsv results.tsv [options]\n"
               "  --singleton n   singleton weight (default 13)\n"
               "  --block n       block weight (default 26)\n"
               "  --end-credit n  credit per visible block end (default 2)\n"
               "  --flip-cost n   flip cost (default 8)\n"
               "  --nodes n       generated-node budget per case\n"
               "                  (default 100000000)\n"
               "  --maximum-depth n  stop after this many flips\n"
               "  --search-order s  bfs (complete) or best (certificate search)\n"
               "  --threads n     worker threads (default: all cores)\n";
        return 2;
    }

    Weights weights;
    std::uint64_t generated_budget = 100000000;
    int maximum_depth = -1;
    SearchOrder search_order = SearchOrder::breadth_first;
    int threads = 0;
    for (int index = 3; index < argc; ++index) {
        const std::string flag = argv[index];
        const auto value = [&]() -> const char* {
            if (index + 1 >= argc) {
                throw std::runtime_error("missing value for " + flag);
            }
            return argv[++index];
        };
        if (flag == "--singleton") {
            weights.singleton = parse_int(value());
        } else if (flag == "--block") {
            weights.block = parse_int(value());
        } else if (flag == "--end-credit") {
            weights.end_credit = parse_int(value());
        } else if (flag == "--flip-cost") {
            weights.flip = parse_int(value());
        } else if (flag == "--nodes") {
            generated_budget = std::strtoull(value(), nullptr, 10);
        } else if (flag == "--maximum-depth") {
            maximum_depth = parse_int(value());
            if (maximum_depth < 0 || maximum_depth > 255) {
                throw std::runtime_error("maximum depth must be in [0,255]");
            }
        } else if (flag == "--search-order") {
            const std::string order = value();
            if (order == "bfs") {
                search_order = SearchOrder::breadth_first;
            } else if (order == "best") {
                search_order = SearchOrder::best_first;
            } else {
                throw std::runtime_error("search order must be bfs or best");
            }
        } else if (flag == "--threads") {
            threads = parse_int(value());
        } else {
            throw std::runtime_error("unknown option: " + flag);
        }
    }

    try {
        const auto cases = load_cases(argv[1]);
        if (cases.empty()) {
            std::ofstream output(argv[2]);
            output << "id\tstatus\tdepth\tpath\tgenerated\tstates\tstage\tseconds\n";
            return 0;
        }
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
                results[index] =
                    solve(cases[index], weights, generated_budget, maximum_depth,
                          search_order);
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
            throw std::runtime_error("cannot open results file: " +
                                     std::string(argv[2]));
        }
        output << "id\tstatus\tdepth\tpath\tgenerated\tstates\tstage\tseconds\n";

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
            output << '\t' << result.generated << '\t' << result.states
                   << "\tend-exact\t" << result.seconds << '\n';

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
