#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

namespace {

constexpr int kMaxNode = 32;

struct Object {
    int left = -1;
    int right = -1;
    bool gap = false;

    bool operator==(const Object&) const = default;
};

struct Case {
    std::vector<Object> objects;
    std::array<std::array<std::uint8_t, kMaxNode>, kMaxNode> edges{};
};

std::vector<std::string> split(const std::string& value, char delimiter) {
    std::vector<std::string> parts;
    std::stringstream stream(value);
    std::string part;
    while (std::getline(stream, part, delimiter)) {
        parts.push_back(part);
    }
    return parts;
}

int parse_node(const std::string& value) {
    std::size_t used = 0;
    const int node = std::stoi(value, &used);
    if (used != value.size() || node < 0 || node >= kMaxNode) {
        throw std::runtime_error("invalid node: " + value);
    }
    return node;
}

Case parse_case(const std::vector<std::string>& columns) {
    if (columns.size() < 3) {
        throw std::runtime_error("case row has fewer than three columns");
    }

    Case result;
    for (const auto& token : split(columns[2], ';')) {
        if (token == "g") {
            result.objects.push_back(Object{.gap = true});
            continue;
        }

        const auto endpoints = split(token, ',');
        if (endpoints.size() != 2) {
            throw std::runtime_error("invalid object: " + token);
        }
        result.objects.push_back(
            Object{parse_node(endpoints[0]), parse_node(endpoints[1]), false});
    }

    if (result.objects.empty() || result.objects.size() > 32) {
        throw std::runtime_error("case has an invalid object count");
    }

    if (columns.size() > 3 && !columns[3].empty()) {
        for (const auto& edge : split(columns[3], ',')) {
            const auto endpoints = split(edge, '-');
            if (endpoints.size() != 2) {
                throw std::runtime_error("invalid edge: " + edge);
            }
            const int a = parse_node(endpoints[0]);
            const int b = parse_node(endpoints[1]);
            result.edges[a][b] = 1;
            result.edges[b][a] = 1;
        }
    }

    return result;
}

Object reverse(Object object) {
    if (!object.gap) {
        std::swap(object.left, object.right);
    }
    return object;
}

std::vector<Object> flip(const Case& input, const std::vector<Object>& state,
                         int cut) {
    if (cut < 1 || cut > static_cast<int>(state.size())) {
        throw std::runtime_error("flip cut is outside the current state");
    }

    std::vector<Object> reversed;
    reversed.reserve(state.size());
    for (int index = cut - 1; index >= 0; --index) {
        reversed.push_back(reverse(state[index]));
    }
    reversed.insert(reversed.end(), state.begin() + cut, state.end());

    std::vector<Object> collapsed;
    collapsed.reserve(reversed.size());
    for (const auto& object : reversed) {
        if (!object.gap && !collapsed.empty() && !collapsed.back().gap &&
            input.edges[collapsed.back().right][object.left]) {
            collapsed.back().right = object.right;
        } else {
            collapsed.push_back(object);
        }
    }
    return collapsed;
}

std::pair<int, int> counts(const std::vector<Object>& state) {
    int singletons = 0;
    int blocks = 0;
    for (const auto& object : state) {
        if (object.gap) {
            continue;
        }
        if (object.left == object.right) {
            ++singletons;
        } else {
            ++blocks;
        }
    }
    return {singletons, blocks};
}

std::unordered_map<std::string, Case> load_cases(const std::string& path) {
    std::ifstream input(path);
    if (!input) {
        throw std::runtime_error("cannot open cases file: " + path);
    }

    std::unordered_map<std::string, Case> cases;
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
        try {
            if (!cases.emplace(columns[0], parse_case(columns)).second) {
                throw std::runtime_error("duplicate case id: " + columns[0]);
            }
        } catch (const std::exception& error) {
            throw std::runtime_error("cases line " + std::to_string(line_number) +
                                     ": " + error.what());
        }
    }
    return cases;
}

}  // namespace

int main(int argc, char** argv) {
    if (argc < 3 || argc > 6) {
        std::cerr << "usage: verify_certificates cases.tsv results.tsv [A B C]\n";
        return 2;
    }

    const int A = argc > 3 ? std::stoi(argv[3]) : 18;
    const int B = argc > 4 ? std::stoi(argv[4]) : 24;
    const int C = argc > 5 ? std::stoi(argv[5]) : 11;

    try {
        const auto cases = load_cases(argv[1]);
        std::ifstream input(argv[2]);
        if (!input) {
            throw std::runtime_error("cannot open results file: " +
                                     std::string(argv[2]));
        }

        std::unordered_set<std::string> seen;
        std::size_t verified = 0;
        std::size_t unchecked = 0;
        std::size_t errors = 0;
        std::size_t line_number = 0;
        std::string line;

        while (std::getline(input, line)) {
            ++line_number;
            if (line.empty()) {
                continue;
            }

            const auto columns = split(line, '\t');
            if (columns.empty() || columns[0] == "id") {
                continue;
            }
            if (columns.size() < 2) {
                std::cerr << "results line " << line_number
                          << ": fewer than two columns\n";
                ++errors;
                continue;
            }

            const auto found = cases.find(columns[0]);
            if (found == cases.end()) {
                std::cerr << "results line " << line_number
                          << ": unknown case id " << columns[0] << '\n';
                ++errors;
                continue;
            }
            if (!seen.insert(columns[0]).second) {
                std::cerr << "results line " << line_number
                          << ": duplicate result id " << columns[0] << '\n';
                ++errors;
                continue;
            }

            if (columns[1] != "pass") {
                ++unchecked;
                continue;
            }
            if (columns.size() < 4) {
                std::cerr << "results line " << line_number
                          << ": passing result has no certificate columns\n";
                ++errors;
                continue;
            }

            try {
                const int declared_depth = std::stoi(columns[2]);
                std::vector<int> path;
                if (!columns[3].empty()) {
                    for (const auto& cut : split(columns[3], ',')) {
                        path.push_back(std::stoi(cut));
                    }
                }
                if (declared_depth <= 0 ||
                    declared_depth != static_cast<int>(path.size())) {
                    throw std::runtime_error("depth does not match a nonempty path");
                }

                const Case& current_case = found->second;
                std::vector<Object> state = current_case.objects;
                const auto [before_singletons, before_blocks] = counts(state);

                for (const int cut : path) {
                    auto next = flip(current_case, state, cut);
                    if (next == state) {
                        throw std::runtime_error("certificate contains a no-op flip");
                    }
                    state = std::move(next);
                }

                const auto [after_singletons, after_blocks] = counts(state);
                const long long before =
                    static_cast<long long>(A) * before_singletons +
                    static_cast<long long>(B) * before_blocks;
                const long long after =
                    static_cast<long long>(C) * declared_depth +
                    static_cast<long long>(A) * after_singletons +
                    static_cast<long long>(B) * after_blocks;
                if (after > before) {
                    throw std::runtime_error("certificate does not pay");
                }
                ++verified;
            } catch (const std::exception& error) {
                std::cerr << "results line " << line_number << " ("
                          << columns[0] << "): " << error.what() << '\n';
                ++errors;
            }
        }

        std::cout << "cases=" << cases.size() << " results=" << seen.size()
                  << " verified=" << verified << " unchecked=" << unchecked
                  << " errors=" << errors << '\n';
        return errors == 0 ? 0 : 1;
    } catch (const std::exception& error) {
        std::cerr << error.what() << '\n';
        return 2;
    }
}
