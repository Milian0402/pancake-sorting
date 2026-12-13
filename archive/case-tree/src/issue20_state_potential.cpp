// Exact target-dihedral scanner for the queue-free issue #20 potential.
//
// Candidate, scaled by two:
//   Psi = 30 S + 47 B + 28 H - 19 BB - 82 T + 84 E + 62 U + 4,
// with cost 28 per prefix reversal. Here E means both stack ends are blocks
// and B >= 2. This is finite falsification machinery, not an arbitrary-n proof.
//
// Build:
//   c++ -std=c++20 -O3 -DNDEBUG -march=native -fopenmp
//     -Wall -Wextra -Wpedantic -Wconversion -Wshadow -Werror
//     src/issue20_state_potential.cpp -o issue20_state_potential
//
// Run:
//   ./issue20_state_potential 12 14 --all-block
//   ./issue20_state_potential 12 14 --all-block
//     --all-block-equality /tmp/issue20-all-block-equality.tsv

#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <limits>
#include <numeric>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

#ifdef _OPENMP
#include <omp.h>
#endif

namespace {

constexpr int SINGLETON_WEIGHT = 30;
constexpr int BLOCK_WEIGHT = 47;
constexpr int HARD_WEIGHT = 28;
constexpr int BB_WEIGHT = -19;
constexpr int END_WEIGHT = -82;
constexpr int TWO_END_WEIGHT = 84;
constexpr int NO_BLOCK_WEIGHT = 62;
constexpr int CONSTANT = 4;
constexpr int FLIP_COST = 28;

struct Features {
    int singleton = 0;
    int block = 0;
    int hard = 0;
    int top = 0;
    int bottom = 0;
    int both_ends = 0;
    int no_block = 0;
    int ss = 0;
    int sb = 0;
    int bb = 0;
};

struct Run {
    int length = 0;
    int orientation = 0;
    int left = 0;
    int right = 0;
};

class Scanner {
  public:
    Scanner(int size, int max_depth)
        : size_(size), max_depth_(max_depth) {
        if (size_ < 4 || size_ > 12 || max_depth_ < 1) {
            throw std::runtime_error("supported range: 4 <= n <= 12");
        }
        build_representatives();
        build_transitions();
    }

    int run_coverage() const {
        constexpr int infinity = std::numeric_limits<int>::max() / 16;
        std::vector<std::int32_t> previous = base_;
        std::vector<std::int32_t> current(orbit_count_);
        std::vector<std::int32_t> best(orbit_count_, infinity);
        std::vector<std::uint8_t> first_depth(orbit_count_, 0);

        std::uint64_t failures = 0;
        int worst = -1;
        int closing_depth = 0;

        for (int depth = 1; depth <= max_depth_; ++depth) {
#ifdef _OPENMP
#pragma omp parallel for schedule(static)
#endif
            for (long long raw = 0;
                 raw < static_cast<long long>(orbit_count_); ++raw) {
                const auto state = static_cast<std::size_t>(raw);
                const auto *row =
                    &transitions_[state * static_cast<std::size_t>(size_ - 1)];
                int value = infinity;
                for (int move = 0; move < size_ - 1; ++move) {
                    value = std::min(
                        value,
                        static_cast<int>(previous[row[move]]));
                }
                current[state] = value + FLIP_COST;
            }

            failures = 0;
            worst = -1;
#ifdef _OPENMP
#pragma omp parallel for reduction(+ : failures) reduction(max : worst)
#endif
            for (long long raw = 0;
                 raw < static_cast<long long>(orbit_count_); ++raw) {
                const auto state = static_cast<std::size_t>(raw);
                best[state] = std::min(best[state], current[state]);
                if (!terminal_[state] && first_depth[state] == 0 &&
                    best[state] <= base_[state]) {
                    first_depth[state] = static_cast<std::uint8_t>(depth);
                }
                if (!terminal_[state] && best[state] > base_[state]) {
                    ++failures;
                    worst = std::max(
                        worst,
                        static_cast<int>(best[state] - base_[state]));
                }
            }

            std::cerr << "depth=" << depth << " failures=" << failures
                      << " worst=" << worst << '\n';
            if (failures == 0) {
                closing_depth = depth;
                break;
            }
            previous.swap(current);
        }

        std::uint64_t last_closing = 0;
        std::uint64_t equality = 0;
        if (closing_depth > 0) {
            for (std::size_t state = 0; state < orbit_count_; ++state) {
                if (terminal_[state] || first_depth[state] != closing_depth) {
                    continue;
                }
                ++last_closing;
                if (best[state] == base_[state]) {
                    ++equality;
                }
            }
        }

        std::cout << "coverage,n=" << size_
                  << ",orbits=" << orbit_count_
                  << ",represented="
                  << orbit_count_ * static_cast<std::size_t>(2 * size_)
                  << ",closing_depth=" << closing_depth
                  << ",failures=" << failures
                  << ",worst=" << worst
                  << ",last_closing=" << last_closing
                  << ",equality=" << equality << '\n';
        return failures == 0 ? 0 : 1;
    }

    int run_all_block(const std::string &equality_path) const {
        constexpr auto unseen = std::numeric_limits<std::uint16_t>::max();
        std::vector<std::uint16_t> distance(orbit_count_, unseen);
        std::vector<std::uint32_t> queue;
        queue.reserve(orbit_count_);

        for (std::size_t state = 0; state < orbit_count_; ++state) {
            if (terminal_[state]) {
                distance[state] = 0;
                queue.push_back(static_cast<std::uint32_t>(state));
            }
        }

        std::size_t head = 0;
        while (head < queue.size()) {
            const auto state = static_cast<std::size_t>(queue[head++]);
            const auto next_distance =
                static_cast<std::uint16_t>(distance[state] + 1U);
            const auto *row =
                &transitions_[state * static_cast<std::size_t>(size_ - 1)];
            for (int move = 0; move < size_ - 1; ++move) {
                const auto next = static_cast<std::size_t>(row[move]);
                if (distance[next] == unseen) {
                    distance[next] = next_distance;
                    queue.push_back(static_cast<std::uint32_t>(next));
                }
            }
        }
        if (queue.size() != orbit_count_) {
            throw std::runtime_error("prefix-reversal graph is disconnected");
        }

        std::ofstream equality_output;
        if (!equality_path.empty()) {
            equality_output.open(equality_path);
            if (!equality_output) {
                throw std::runtime_error("cannot open all-block equality output");
            }
            equality_output
                << "orbit\tpermutation\tB\tH\tdistance\tbound\tflips\n";
        }

        std::uint64_t all_block_orbits = 0;
        std::uint64_t failures = 0;
        std::uint64_t equality = 0;
        int max_distance = 0;
        int min_slack = std::numeric_limits<int>::max();
        int worst_deficit = -1;
        std::size_t witness = 0;

        for (std::size_t state = 0; state < orbit_count_; ++state) {
            if (terminal_[state]) {
                continue;
            }
            const auto value = features(
                &representatives_[state * static_cast<std::size_t>(size_)]);
            if (value.singleton != 0) {
                continue;
            }

            ++all_block_orbits;
            const int bound = value.block + value.hard + 2;
            const int exact_distance = static_cast<int>(distance[state]);
            const int slack = bound - exact_distance;
            max_distance = std::max(max_distance, exact_distance);
            min_slack = std::min(min_slack, slack);

            if (slack == 0) {
                ++equality;
                if (equality_output) {
                    const auto cuts = shortest_terminal_path(state, distance);
                    equality_output << state << '\t' << permutation_string(state)
                                    << '\t' << value.block << '\t' << value.hard
                                    << '\t' << exact_distance << '\t' << bound
                                    << '\t';
                    for (std::size_t index = 0; index < cuts.size(); ++index) {
                        if (index != 0) {
                            equality_output << ',';
                        }
                        equality_output << cuts[index];
                    }
                    equality_output << '\n';
                }
            } else if (slack < 0) {
                ++failures;
                if (-slack > worst_deficit) {
                    worst_deficit = -slack;
                    witness = state;
                }
            }
        }

        std::cout << "all_block,n=" << size_
                  << ",orbits=" << all_block_orbits
                  << ",represented="
                  << all_block_orbits * static_cast<std::uint64_t>(2 * size_)
                  << ",max_distance=" << max_distance
                  << ",min_slack="
                  << (min_slack == std::numeric_limits<int>::max()
                          ? -1
                          : min_slack)
                  << ",equality=" << equality
                  << ",failures=" << failures;
        if (failures != 0) {
            std::cout << ",worst_deficit=" << worst_deficit
                      << ",witness=" << permutation_string(witness);
        }
        std::cout << '\n';
        return failures == 0 ? 0 : 1;
    }

  private:
    int size_;
    int max_depth_;
    std::size_t tail_permutations_ = 0;
    std::size_t orbit_count_ = 0;
    std::vector<std::int32_t> rank_to_orbit_;
    std::vector<std::uint8_t> representatives_;
    std::vector<std::uint32_t> transitions_;
    std::vector<std::int32_t> base_;
    std::vector<std::uint8_t> terminal_;

    bool adjacent(int left, int right) const {
        const int distance = std::abs(left - right);
        return distance == 1 || distance == size_ - 1;
    }

    int signed_gap(int value) const {
        value %= size_;
        if (value < 0) {
            value += size_;
        }
        if (value > size_ / 2) {
            value -= size_;
        }
        return value;
    }

    Features features(const std::uint8_t *permutation) const {
        std::array<Run, 32> decomposition{};
        Features result;
        int run_count = 0;

        for (int begin = 0; begin < size_;) {
            int end = begin;
            while (end + 1 < size_ &&
                   adjacent(permutation[end], permutation[end + 1])) {
                ++end;
            }
            const int length = end - begin + 1;
            int orientation = 0;
            if (length > 1) {
                orientation =
                    ((static_cast<int>(permutation[begin + 1]) -
                      static_cast<int>(permutation[begin]) + size_) %
                         size_ ==
                     1)
                        ? 1
                        : -1;
            }
            decomposition[static_cast<std::size_t>(run_count++)] = Run{
                length,
                orientation,
                static_cast<int>(permutation[begin]),
                static_cast<int>(permutation[end]),
            };
            if (length == 1) {
                ++result.singleton;
            } else {
                ++result.block;
            }
            begin = end + 1;
        }

        result.top = decomposition[0].length > 1;
        result.bottom =
            decomposition[static_cast<std::size_t>(run_count - 1)].length > 1;
        result.both_ends =
            result.top && result.bottom && result.block >= 2;
        result.no_block = result.block == 0;

        for (int index = 0; index + 1 < run_count; ++index) {
            const auto &left = decomposition[static_cast<std::size_t>(index)];
            const auto &right =
                decomposition[static_cast<std::size_t>(index + 1)];
            const bool left_block = left.length > 1;
            const bool right_block = right.length > 1;
            if (left_block && right_block) {
                ++result.bb;
            } else if (left_block || right_block) {
                ++result.sb;
            } else {
                ++result.ss;
            }
            if (left_block && right_block &&
                left.orientation == right.orientation &&
                std::abs(signed_gap(right.left - left.right)) == 3) {
                ++result.hard;
            }
        }
        return result;
    }

    static int potential(const Features &value) {
        return SINGLETON_WEIGHT * value.singleton +
               BLOCK_WEIGHT * value.block + HARD_WEIGHT * value.hard +
               BB_WEIGHT * value.bb +
               END_WEIGHT * (value.top + value.bottom) +
               TWO_END_WEIGHT * value.both_ends +
               NO_BLOCK_WEIGHT * value.no_block + CONSTANT;
    }

    std::uint32_t rank_tail(const std::uint8_t *permutation) const {
        std::uint32_t rank = 0;
        for (int index = 1; index < size_; ++index) {
            int smaller = 0;
            for (int later = index + 1; later < size_; ++later) {
                smaller += permutation[later] < permutation[index];
            }
            rank = rank * static_cast<std::uint32_t>(size_ - index) +
                   static_cast<std::uint32_t>(smaller);
        }
        return rank;
    }

    void canonicalize(std::uint8_t *permutation) const {
        const int offset = permutation[0];
        for (int index = 0; index < size_; ++index) {
            permutation[index] = static_cast<std::uint8_t>(
                (static_cast<int>(permutation[index]) - offset + size_) % size_);
        }
        for (int index = 1; index < size_; ++index) {
            const int value = permutation[index];
            const int reflected = (size_ - value) % size_;
            if (value < reflected) {
                return;
            }
            if (value > reflected) {
                for (int later = 1; later < size_; ++later) {
                    permutation[later] = static_cast<std::uint8_t>(
                        (size_ - permutation[later]) % size_);
                }
                return;
            }
        }
    }

    void build_representatives() {
        tail_permutations_ = 1;
        for (int value = 2; value < size_; ++value) {
            tail_permutations_ *= static_cast<std::size_t>(value);
        }
        rank_to_orbit_.assign(tail_permutations_, -1);

        std::vector<int> tail(static_cast<std::size_t>(size_ - 1));
        std::iota(tail.begin(), tail.end(), 1);
        std::array<std::uint8_t, 32> permutation{};
        permutation[0] = 0;
        std::size_t orbit = 0;

        do {
            for (int index = 1; index < size_; ++index) {
                permutation[static_cast<std::size_t>(index)] =
                    static_cast<std::uint8_t>(
                        tail[static_cast<std::size_t>(index - 1)]);
            }
            bool keep = true;
            for (int index = 1; index < size_; ++index) {
                const int value = permutation[static_cast<std::size_t>(index)];
                const int reflected = (size_ - value) % size_;
                if (value < reflected) {
                    keep = true;
                    break;
                }
                if (value > reflected) {
                    keep = false;
                    break;
                }
            }
            if (keep) {
                rank_to_orbit_[rank_tail(permutation.data())] =
                    static_cast<std::int32_t>(orbit++);
                representatives_.insert(
                    representatives_.end(),
                    permutation.begin(),
                    permutation.begin() + size_);
            }
        } while (std::next_permutation(tail.begin(), tail.end()));

        orbit_count_ = orbit;
        if (orbit_count_ != tail_permutations_ / 2) {
            throw std::runtime_error("target-dihedral orbit count mismatch");
        }

        base_.resize(orbit_count_);
        terminal_.resize(orbit_count_);
#ifdef _OPENMP
#pragma omp parallel for schedule(static)
#endif
        for (long long raw = 0;
             raw < static_cast<long long>(orbit_count_); ++raw) {
            const auto state = static_cast<std::size_t>(raw);
            const auto value = features(
                &representatives_[state * static_cast<std::size_t>(size_)]);
            base_[state] = potential(value);
            terminal_[state] = static_cast<std::uint8_t>(
                value.singleton == 0 && value.block == 1);
        }
    }

    void build_transitions() {
        transitions_.resize(
            orbit_count_ * static_cast<std::size_t>(size_ - 1));
#ifdef _OPENMP
#pragma omp parallel for schedule(static)
#endif
        for (long long raw = 0;
             raw < static_cast<long long>(orbit_count_); ++raw) {
            const auto state = static_cast<std::size_t>(raw);
            const auto *permutation =
                &representatives_[state * static_cast<std::size_t>(size_)];
            std::array<std::uint8_t, 32> changed{};
            for (int length = 2; length <= size_; ++length) {
                std::copy(
                    permutation,
                    permutation + size_,
                    changed.begin());
                std::reverse(changed.begin(), changed.begin() + length);
                canonicalize(changed.data());
                const auto next = rank_to_orbit_[rank_tail(changed.data())];
                if (next < 0) {
                    std::abort();
                }
                transitions_[
                    state * static_cast<std::size_t>(size_ - 1) +
                    static_cast<std::size_t>(length - 2)] =
                    static_cast<std::uint32_t>(next);
            }
        }
    }

    std::string permutation_string(std::size_t state) const {
        std::ostringstream output;
        const auto *permutation =
            &representatives_[state * static_cast<std::size_t>(size_)];
        for (int index = 0; index < size_; ++index) {
            if (index != 0) {
                output << ',';
            }
            output << static_cast<int>(permutation[index]);
        }
        return output.str();
    }

    std::vector<int> shortest_terminal_path(
        std::size_t state,
        const std::vector<std::uint16_t> &distance) const {
        std::vector<int> cuts;
        while (distance[state] > 0) {
            const auto *row =
                &transitions_[state * static_cast<std::size_t>(size_ - 1)];
            int chosen = -1;
            for (int move = 0; move < size_ - 1; ++move) {
                const auto next = static_cast<std::size_t>(row[move]);
                if (static_cast<unsigned>(distance[next]) + 1U ==
                    static_cast<unsigned>(distance[state])) {
                    chosen = move;
                    state = next;
                    break;
                }
            }
            if (chosen < 0) {
                throw std::runtime_error("terminal path reconstruction failed");
            }
            cuts.push_back(chosen + 2);
        }
        return cuts;
    }
};

struct Arguments {
    int size = 0;
    int max_depth = 0;
    bool all_block = false;
    std::string all_block_equality_path;
};

Arguments parse_arguments(int argc, char **argv) {
    if (argc < 3) {
        throw std::runtime_error(
            "usage: issue20_state_potential N MAX_DEPTH [--all-block] "
            "[--all-block-equality PATH]");
    }
    Arguments result;
    result.size = std::stoi(argv[1]);
    result.max_depth = std::stoi(argv[2]);
    for (int index = 3; index < argc; ++index) {
        const std::string argument = argv[index];
        if (argument == "--all-block") {
            result.all_block = true;
        } else if (argument == "--all-block-equality") {
            if (index + 1 >= argc) {
                throw std::runtime_error("--all-block-equality needs a path");
            }
            result.all_block = true;
            result.all_block_equality_path = argv[++index];
        } else {
            throw std::runtime_error("unknown argument: " + argument);
        }
    }
    return result;
}

} // namespace

int main(int argc, char **argv) {
    try {
        const auto arguments = parse_arguments(argc, argv);
        const Scanner scanner(arguments.size, arguments.max_depth);
        int result = scanner.run_coverage();
        if (arguments.all_block) {
            result |= scanner.run_all_block(arguments.all_block_equality_path);
        }
        return result;
    } catch (const std::exception &error) {
        std::cerr << error.what() << '\n';
        return 2;
    }
}
