// Dense exact checker for the isolated two-pair cells defined in hunter_cells.py.
//
// This is deliberately limited to that finite signed-atom model. It does not
// prove the extension or composition lemmas for general mixed Hunter states.

#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iomanip>
#include <iostream>
#include <limits>
#include <numeric>
#include <sstream>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

#include <sys/resource.h>

namespace {

constexpr std::uint8_t unvisited = std::numeric_limits<std::uint8_t>::max();

struct TargetOrder {
    std::vector<int> units;
    std::vector<int> atoms;
};

std::uint32_t factorial(int value) {
    std::uint32_t result = 1;
    for (int factor = 2; factor <= value; ++factor) {
        result *= static_cast<std::uint32_t>(factor);
    }
    return result;
}

std::uint32_t rank_permutation(const std::vector<std::uint8_t>& permutation) {
    std::uint32_t rank = 0;
    const int size = static_cast<int>(permutation.size());
    for (int index = 0; index < size; ++index) {
        int smaller = 0;
        for (int later = index + 1; later < size; ++later) {
            smaller += permutation[later] < permutation[index];
        }
        rank = rank * static_cast<std::uint32_t>(size - index) +
               static_cast<std::uint32_t>(smaller);
    }
    return rank;
}

std::string atom_name(int atom, int blocks) {
    if (atom == 0) {
        return "A";
    }
    if (atom < blocks) {
        return "B" + std::to_string(atom);
    }
    switch (atom - blocks) {
        case 0:
            return "q";
        case 1:
            return "q'";
        case 2:
            return "x";
        case 3:
            return "x'";
        default:
            throw std::logic_error("unknown atom");
    }
}

std::string unit_name(int unit, int blocks) {
    if (unit == blocks) {
        return "Q";
    }
    if (unit == blocks + 1) {
        return "X";
    }
    return atom_name(unit, blocks);
}

std::string format_order(const TargetOrder& order, int blocks) {
    std::ostringstream output;
    for (std::size_t index = 0; index < order.units.size(); ++index) {
        if (index != 0) {
            output << '-';
        }
        output << unit_name(order.units[index], blocks);
    }
    return output.str();
}

std::string format_state(const std::vector<std::uint8_t>& permutation,
                         std::uint32_t orientation, int blocks) {
    std::ostringstream output;
    for (std::size_t index = 0; index < permutation.size(); ++index) {
        if (index != 0) {
            output << ',';
        }
        const int atom = permutation[index];
        output << atom_name(atom, blocks);
        if (atom < blocks) {
            output << (((orientation >> atom) & 1u) ? '-' : '+');
        }
    }
    return output.str();
}

std::vector<TargetOrder> target_orders(int blocks) {
    const int unit_count = blocks + 2;
    std::vector<TargetOrder> result;
    for (int q_position = 1; q_position < unit_count; ++q_position) {
        for (int x_position = q_position + 1; x_position < unit_count;
             ++x_position) {
            TargetOrder order;
            order.units.push_back(0);
            int next_block = 1;
            for (int position = 1; position < unit_count; ++position) {
                if (position == q_position) {
                    order.units.push_back(blocks);
                } else if (position == x_position) {
                    order.units.push_back(blocks + 1);
                } else {
                    order.units.push_back(next_block++);
                }
            }
            for (int unit : order.units) {
                if (unit == blocks) {
                    order.atoms.push_back(blocks);
                    order.atoms.push_back(blocks + 1);
                } else if (unit == blocks + 1) {
                    order.atoms.push_back(blocks + 2);
                    order.atoms.push_back(blocks + 3);
                } else {
                    order.atoms.push_back(unit);
                }
            }
            result.push_back(std::move(order));
        }
    }
    return result;
}

class DenseCellGraph {
public:
    explicit DenseCellGraph(int blocks)
        : blocks_(blocks), atoms_(blocks + 4), orientation_count_(1u << blocks),
          permutation_count_(factorial(atoms_)) {
        if (blocks < 1 || blocks > 5) {
            throw std::invalid_argument("this exact checker supports q in [1,5]");
        }
        const std::uint64_t states =
            static_cast<std::uint64_t>(permutation_count_) * orientation_count_;
        if (states > std::numeric_limits<std::uint32_t>::max()) {
            throw std::overflow_error("state ids do not fit in 32 bits");
        }
        state_count_ = static_cast<std::uint32_t>(states);
        build_transitions();
    }

    struct Result {
        std::uint32_t complete_states = 0;
        std::uint32_t valid_states = 0;
        int worst = -1;
        std::uint32_t worst_states = 0;
        std::string witness;
        std::string cuts;
        double bfs_seconds = 0.0;
        double filter_seconds = 0.0;
    };

    Result check(const TargetOrder& order) const {
        Result result;
        std::vector<std::uint8_t> distance(state_count_, unvisited);
        std::vector<std::uint32_t> queue;
        queue.reserve(state_count_);

        const auto bfs_start = std::chrono::steady_clock::now();
        add_goals(order.atoms, distance, queue);
        std::size_t head = 0;
        while (head < queue.size()) {
            const std::uint32_t state = queue[head++];
            const std::uint32_t permutation = state / orientation_count_;
            const std::uint32_t orientation = state % orientation_count_;
            const std::uint8_t next_distance =
                static_cast<std::uint8_t>(distance[state] + 1);
            if (next_distance == unvisited) {
                throw std::overflow_error("cell distance exceeds uint8 range");
            }
            const std::size_t base =
                static_cast<std::size_t>(permutation) * atoms_;
            for (int cut = 0; cut < atoms_; ++cut) {
                const std::uint32_t successor =
                    transitions_[base + cut] * orientation_count_ +
                    (orientation ^ toggles_[base + cut]);
                if (distance[successor] == unvisited) {
                    distance[successor] = next_distance;
                    queue.push_back(successor);
                }
            }
        }
        result.complete_states = static_cast<std::uint32_t>(queue.size());
        if (result.complete_states != state_count_) {
            throw std::runtime_error("prefix BFS did not cover the full cell graph");
        }
        result.bfs_seconds = seconds_since(bfs_start);

        const auto filter_start = std::chrono::steady_clock::now();
        std::vector<std::uint8_t> permutation(atoms_);
        std::iota(permutation.begin(), permutation.end(), 0);
        std::uint32_t permutation_rank = 0;
        std::uint32_t witness_state = 0;
        do {
            if (permutation.front() == 0) {
                for (std::uint32_t orientation = 0;
                     orientation < orientation_count_; ++orientation) {
                    if (!is_valid_start(order, permutation, orientation)) {
                        continue;
                    }
                    ++result.valid_states;
                    const std::uint32_t state =
                        permutation_rank * orientation_count_ + orientation;
                    const int state_distance = distance[state];
                    const std::string formatted =
                        format_state(permutation, orientation, blocks_);
                    if (state_distance > result.worst) {
                        result.worst = state_distance;
                        result.worst_states = 1;
                        result.witness = formatted;
                        witness_state = state;
                    } else if (state_distance == result.worst) {
                        ++result.worst_states;
                        if (formatted < result.witness) {
                            result.witness = formatted;
                            witness_state = state;
                        }
                    }
                }
            }
            ++permutation_rank;
        } while (std::next_permutation(permutation.begin(), permutation.end()));
        if (permutation_rank != permutation_count_) {
            throw std::logic_error("permutation enumeration disagrees with rank space");
        }
        result.cuts = shortest_path(witness_state, distance);
        result.filter_seconds = seconds_since(filter_start);
        return result;
    }

    std::uint32_t state_count() const { return state_count_; }

private:
    int blocks_;
    int atoms_;
    std::uint32_t orientation_count_;
    std::uint32_t permutation_count_;
    std::uint32_t state_count_ = 0;
    std::vector<std::uint32_t> transitions_;
    std::vector<std::uint8_t> toggles_;

    static double seconds_since(std::chrono::steady_clock::time_point start) {
        return std::chrono::duration<double>(std::chrono::steady_clock::now() - start)
            .count();
    }

    void build_transitions() {
        const std::size_t entries =
            static_cast<std::size_t>(permutation_count_) * atoms_;
        transitions_.resize(entries);
        toggles_.resize(entries);
        std::vector<std::uint8_t> permutation(atoms_);
        std::iota(permutation.begin(), permutation.end(), 0);
        std::uint32_t permutation_rank = 0;
        do {
            std::uint8_t toggle = 0;
            for (int cut = 1; cut <= atoms_; ++cut) {
                const int atom = permutation[cut - 1];
                if (atom < blocks_) {
                    toggle ^= static_cast<std::uint8_t>(1u << atom);
                }
                auto changed = permutation;
                std::reverse(changed.begin(), changed.begin() + cut);
                const std::size_t entry =
                    static_cast<std::size_t>(permutation_rank) * atoms_ +
                    static_cast<std::size_t>(cut - 1);
                transitions_[entry] = rank_permutation(changed);
                toggles_[entry] = toggle;
            }
            ++permutation_rank;
        } while (std::next_permutation(permutation.begin(), permutation.end()));
        if (permutation_rank != permutation_count_) {
            throw std::logic_error("transition table has the wrong permutation count");
        }
    }

    void add_goals(const std::vector<int>& target,
                   std::vector<std::uint8_t>& distance,
                   std::vector<std::uint32_t>& queue) const {
        auto add_rotations = [&](std::vector<int> word,
                                 std::uint32_t orientation) {
            for (int shift = 0; shift < atoms_; ++shift) {
                std::vector<std::uint8_t> permutation;
                permutation.reserve(atoms_);
                for (int offset = 0; offset < atoms_; ++offset) {
                    permutation.push_back(static_cast<std::uint8_t>(
                        word[(shift + offset) % atoms_]));
                }
                const std::uint32_t state =
                    rank_permutation(permutation) * orientation_count_ + orientation;
                if (distance[state] == unvisited) {
                    distance[state] = 0;
                    queue.push_back(state);
                }
            }
        };

        add_rotations(target, 0);
        std::vector<int> reversed(target.rbegin(), target.rend());
        add_rotations(reversed, orientation_count_ - 1);
    }

    bool is_valid_start(const TargetOrder& order,
                        const std::vector<std::uint8_t>& permutation,
                        std::uint32_t orientation) const {
        const int physical_size = 2 * blocks_ + 4;
        std::vector<std::array<int, 2>> block_values(blocks_);
        std::array<int, 4> singleton_values{};
        int next_value = 0;
        for (int unit : order.units) {
            if (unit < blocks_) {
                block_values[unit] = {next_value, next_value + 1};
            } else if (unit == blocks_) {
                singleton_values[0] = next_value;
                singleton_values[1] = next_value + 1;
            } else {
                singleton_values[2] = next_value;
                singleton_values[3] = next_value + 1;
            }
            next_value += 2;
        }

        std::vector<int> expanded;
        expanded.reserve(physical_size);
        for (int atom : permutation) {
            if (atom < blocks_) {
                const auto values = block_values[atom];
                if ((orientation >> atom) & 1u) {
                    expanded.push_back(values[1]);
                    expanded.push_back(values[0]);
                } else {
                    expanded.push_back(values[0]);
                    expanded.push_back(values[1]);
                }
            } else {
                expanded.push_back(singleton_values[atom - blocks_]);
            }
        }

        std::vector<int> positions(physical_size);
        std::vector<int> runs(physical_size);
        int run = 0;
        for (int index = 0; index < physical_size; ++index) {
            positions[expanded[index]] = index;
            if (index > 0) {
                const int difference =
                    std::abs(expanded[index - 1] - expanded[index]);
                if (difference != 1 && difference != physical_size - 1) {
                    ++run;
                }
            }
            runs[index] = run;
        }

        int singletons = 0;
        std::vector<std::uint8_t> block_runs(physical_size);
        for (int value = 0; value < physical_size; ++value) {
            const int value_run = runs[positions[value]];
            const int partner_run = runs[positions[value ^ 1]];
            if (value_run != partner_run) {
                ++singletons;
            } else {
                block_runs[value_run] = 1;
            }
        }
        const int block_count =
            std::accumulate(block_runs.begin(), block_runs.end(), 0);
        return singletons == 4 && block_count == blocks_;
    }

    std::string shortest_path(
        std::uint32_t state,
        const std::vector<std::uint8_t>& distance) const {
        std::ostringstream result;
        bool first = true;
        while (distance[state] > 0) {
            const std::uint32_t permutation = state / orientation_count_;
            const std::uint32_t orientation = state % orientation_count_;
            const std::size_t base =
                static_cast<std::size_t>(permutation) * atoms_;
            bool descended = false;
            for (int cut = 0; cut < atoms_; ++cut) {
                const std::uint32_t successor =
                    transitions_[base + cut] * orientation_count_ +
                    (orientation ^ toggles_[base + cut]);
                if (distance[successor] + 1 == distance[state]) {
                    if (!first) {
                        result << ',';
                    }
                    result << cut + 1;
                    first = false;
                    state = successor;
                    descended = true;
                    break;
                }
            }
            if (!descended) {
                throw std::logic_error("distance table has no descending edge");
            }
        }
        return result.str();
    }
};

double peak_rss_mib() {
    rusage usage{};
    if (getrusage(RUSAGE_SELF, &usage) != 0) {
        return -1.0;
    }
#if defined(__APPLE__)
    return static_cast<double>(usage.ru_maxrss) / (1024.0 * 1024.0);
#else
    return static_cast<double>(usage.ru_maxrss) / 1024.0;
#endif
}

}  // namespace

int main(int argc, char** argv) {
    try {
        const int minimum_blocks = argc > 1 ? std::stoi(argv[1]) : 4;
        const int maximum_blocks = argc > 2 ? std::stoi(argv[2]) : minimum_blocks;
        if (minimum_blocks < 1 || maximum_blocks > 5 ||
            minimum_blocks > maximum_blocks) {
            std::cerr << "usage: hunter_two_pair_cells_exact [min-q [max-q]], "
                         "with 1 <= q <= 5\n";
            return 2;
        }

        std::cout << "blocks\torder\ttarget_units\tcomplete_states\t"
                     "valid_a_top_states\tworst\tworst_states\t"
                     "potential_budget\tslack\twitness\tcuts\t"
                     "bfs_seconds\tfilter_seconds\tpeak_rss_mib\n";
        for (int blocks = minimum_blocks; blocks <= maximum_blocks; ++blocks) {
            const auto graph_start = std::chrono::steady_clock::now();
            DenseCellGraph graph(blocks);
            const double graph_seconds =
                std::chrono::duration<double>(std::chrono::steady_clock::now() -
                                              graph_start)
                    .count();
            std::cerr << "q=" << blocks << " states=" << graph.state_count()
                      << " transition_seconds=" << std::fixed
                      << std::setprecision(3) << graph_seconds
                      << " peak_rss_mib=" << peak_rss_mib() << '\n';

            const auto orders = target_orders(blocks);
            int order_number = 0;
            for (const auto& order : orders) {
                ++order_number;
                const auto result = graph.check(order);
                const int budget = 2 * blocks + 4;
                std::cout << blocks << '\t' << order_number << '\t'
                          << format_order(order, blocks) << '\t'
                          << result.complete_states << '\t' << result.valid_states
                          << '\t' << result.worst << '\t' << result.worst_states
                          << '\t' << budget << '\t' << budget - result.worst << '\t'
                          << result.witness << '\t' << result.cuts << '\t'
                          << std::fixed << std::setprecision(3) << result.bfs_seconds
                          << '\t' << result.filter_seconds << '\t' << peak_rss_mib()
                          << '\n';
                std::cout.flush();
            }
        }
    } catch (const std::exception& error) {
        std::cerr << "error: " << error.what() << '\n';
        return 1;
    }
    return 0;
}
