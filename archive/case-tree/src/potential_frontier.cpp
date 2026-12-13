// Exact finite search for additive pancake-sorting potentials.
//
// The state space is quotiented by rotations and reflections of the cyclic
// target order. These symmetries preserve every feature used below. For every
// orbit, dynamic programming computes
//
//   min_{1 <= d <= limit} d * flip_cost + potential(after d flips).
//
// A nonterminal orbit is covered when this value is at most its starting
// potential. Coverage of all orbits is finite evidence only. It is not an
// arbitrary-n theorem without a universal structural coverage argument.
//
// Default candidate:
//
//   P = 11 S + 18 B + 3 H + 2 SB + BB - 4 T + 2 U + J,
//
// with flip cost 10. Definitions are documented in POTENTIAL_FRONTIER.md.
//
// Build:
//   c++ -std=c++20 -O3 -DNDEBUG -march=native -fopenmp
//       src/potential_frontier.cpp -o potential_frontier
//
// Run:
//   ./potential_frontier 12 20
//
// Optional positional coefficients:
//   singleton block hard top bottom two_end_blocks no_block ss sb bb flip

#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>

#ifdef _OPENMP
#include <omp.h>
#endif

namespace {

struct Coefficients {
    int singleton = 11;
    int block = 18;
    int hard = 3;
    int top_block = -4;
    int bottom_block = -4;
    int two_end_blocks = 1;
    int no_block = 2;
    int ss = 0;
    int sb = 2;
    int bb = 1;
    int flip = 10;
};

struct Features {
    int singleton = 0;
    int block = 0;
    int hard = 0;
    int top_block = 0;
    int bottom_block = 0;
    int two_end_blocks = 0;
    int no_block = 0;
    int ss = 0;
    int sb = 0;
    int bb = 0;
};

class Scanner {
public:
    Scanner(int size, int max_depth, Coefficients coefficients)
        : n_(size), max_depth_(max_depth), coefficients_(coefficients) {
        build_representatives();
        build_transitions();
    }

    int run() const {
        const int infinity = std::numeric_limits<int>::max() / 8;
        std::vector<std::int32_t> current = base_;
        std::vector<std::int32_t> next(orbits_);
        std::vector<std::int32_t> best(orbits_, infinity);

        std::uint64_t failures = 0;
        int worst = -1;
        int closing_depth = 0;

        for (int depth = 1; depth <= max_depth_; ++depth) {
#ifdef _OPENMP
#pragma omp parallel for schedule(static)
#endif
            for (long long state = 0; state < static_cast<long long>(orbits_);
                 ++state) {
                const auto state_index = static_cast<std::size_t>(state);
                int value = infinity;
                const auto* transitions =
                    &transitions_[state_index *
                                  static_cast<std::size_t>(n_ - 1)];
                for (int move = 0; move < n_ - 1; ++move) {
                    value = std::min(value, static_cast<int>(current[transitions[move]]));
                }
                next[state_index] = value + coefficients_.flip;
            }
            current.swap(next);

#ifdef _OPENMP
#pragma omp parallel for schedule(static)
#endif
            for (long long state = 0; state < static_cast<long long>(orbits_);
                 ++state) {
                const auto state_index = static_cast<std::size_t>(state);
                best[state_index] =
                    std::min(best[state_index], current[state_index]);
            }

            failures = 0;
            worst = -1;
#ifdef _OPENMP
#pragma omp parallel for reduction(+ : failures) reduction(max : worst)
#endif
            for (long long state = 0; state < static_cast<long long>(orbits_);
                 ++state) {
                const auto state_index = static_cast<std::size_t>(state);
                if (terminal_[state_index]) {
                    continue;
                }
                const int deficit = static_cast<int>(
                    best[state_index] - base_[state_index]);
                if (deficit > 0) {
                    ++failures;
                    worst = std::max(worst, deficit);
                }
            }
            std::cerr << "depth=" << depth << " failures=" << failures
                      << " worst=" << worst << '\n';
            if (failures == 0) {
                closing_depth = depth;
                break;
            }
        }

        std::cout
            << "n,max_depth,singleton,block,hard,top_block,bottom_block,"
               "two_end_blocks,no_block,ss,sb,bb,flip,orbits,"
               "covered_permutations,closing_depth,failures,worst\n"
            << n_ << ',' << max_depth_ << ',' << coefficients_.singleton << ','
            << coefficients_.block << ',' << coefficients_.hard << ','
            << coefficients_.top_block << ',' << coefficients_.bottom_block << ','
            << coefficients_.two_end_blocks << ',' << coefficients_.no_block << ','
            << coefficients_.ss << ',' << coefficients_.sb << ','
            << coefficients_.bb << ',' << coefficients_.flip << ',' << orbits_
            << ',' << orbits_ * static_cast<std::size_t>(2 * n_) << ','
            << closing_depth << ',' << failures << ',' << worst << '\n';
        return failures == 0 ? 0 : 1;
    }

private:
    struct Run {
        int length = 0;
        int orientation = 0;
        int left = 0;
        int right = 0;
    };

    int n_;
    int max_depth_;
    Coefficients coefficients_;
    std::size_t tail_permutations_ = 0;
    std::size_t orbits_ = 0;
    std::vector<std::int32_t> rank_to_orbit_;
    std::vector<std::uint8_t> representatives_;
    std::vector<std::uint32_t> transitions_;
    std::vector<std::int32_t> base_;
    std::vector<std::uint8_t> terminal_;

    std::uint32_t rank_tail(const std::uint8_t* permutation) const {
        std::uint32_t rank = 0;
        for (int index = 1; index < n_; ++index) {
            int smaller = 0;
            for (int later = index + 1; later < n_; ++later) {
                smaller += permutation[later] < permutation[index];
            }
            rank = rank * static_cast<std::uint32_t>(n_ - index) +
                   static_cast<std::uint32_t>(smaller);
        }
        return rank;
    }

    void canonicalize(std::uint8_t* permutation) const {
        const int offset = permutation[0];
        for (int index = 0; index < n_; ++index) {
            permutation[index] = static_cast<std::uint8_t>(
                (static_cast<int>(permutation[index]) - offset + n_) % n_);
        }
        for (int index = 1; index < n_; ++index) {
            const int value = permutation[index];
            const int reflected = (n_ - value) % n_;
            if (value < reflected) {
                return;
            }
            if (value > reflected) {
                for (int later = 1; later < n_; ++later) {
                    permutation[later] =
                        static_cast<std::uint8_t>((n_ - permutation[later]) % n_);
                }
                return;
            }
        }
    }

    bool adjacent(int left, int right) const {
        const int distance = std::abs(left - right);
        return distance == 1 || distance == n_ - 1;
    }

    int signed_gap(int value) const {
        value %= n_;
        if (value < 0) {
            value += n_;
        }
        if (value > n_ / 2) {
            value -= n_;
        }
        return value;
    }

    Features features(const std::uint8_t* permutation) const {
        std::array<Run, 32> runs{};
        Features result;
        int run_count = 0;
        for (int begin = 0; begin < n_;) {
            int end = begin;
            while (end + 1 < n_ &&
                   adjacent(permutation[end], permutation[end + 1])) {
                ++end;
            }
            const int length = end - begin + 1;
            int orientation = 0;
            if (length > 1) {
                orientation =
                    ((static_cast<int>(permutation[begin + 1]) -
                      static_cast<int>(permutation[begin]) + n_) %
                         n_ ==
                     1)
                        ? 1
                        : -1;
            }
            runs[static_cast<std::size_t>(run_count++)] =
                Run{length, orientation, permutation[begin], permutation[end]};
            if (length == 1) {
                ++result.singleton;
            } else {
                ++result.block;
            }
            begin = end + 1;
        }

        result.top_block = runs[0].length > 1;
        result.bottom_block =
            runs[static_cast<std::size_t>(run_count - 1)].length > 1;
        result.two_end_blocks =
            result.top_block && result.bottom_block && result.block == 2;
        result.no_block = result.block == 0;

        for (int index = 0; index + 1 < run_count; ++index) {
            const auto left_index = static_cast<std::size_t>(index);
            const auto right_index = static_cast<std::size_t>(index + 1);
            const bool left_block = runs[left_index].length > 1;
            const bool right_block = runs[right_index].length > 1;
            if (!left_block && !right_block) {
                ++result.ss;
            } else if (left_block && right_block) {
                ++result.bb;
            } else {
                ++result.sb;
            }
            if (left_block && right_block &&
                runs[left_index].orientation == runs[right_index].orientation &&
                std::abs(signed_gap(runs[right_index].left -
                                    runs[left_index].right)) == 3) {
                ++result.hard;
            }
        }
        return result;
    }

    int potential(const Features& features) const {
        return coefficients_.singleton * features.singleton +
               coefficients_.block * features.block +
               coefficients_.hard * features.hard +
               coefficients_.top_block * features.top_block +
               coefficients_.bottom_block * features.bottom_block +
               coefficients_.two_end_blocks * features.two_end_blocks +
               coefficients_.no_block * features.no_block +
               coefficients_.ss * features.ss +
               coefficients_.sb * features.sb +
               coefficients_.bb * features.bb;
    }

    void build_representatives() {
        tail_permutations_ = 1;
        for (int value = 2; value < n_; ++value) {
            tail_permutations_ *= static_cast<std::size_t>(value);
        }
        rank_to_orbit_.assign(tail_permutations_, -1);

        std::vector<int> tail(static_cast<std::size_t>(n_ - 1));
        std::iota(tail.begin(), tail.end(), 1);
        std::array<std::uint8_t, 32> permutation{};
        permutation[0] = 0;
        std::size_t orbit = 0;
        do {
            for (int index = 1; index < n_; ++index) {
                const auto position = static_cast<std::size_t>(index);
                permutation[position] = static_cast<std::uint8_t>(
                    tail[static_cast<std::size_t>(index - 1)]);
            }
            bool keep = true;
            for (int index = 1; index < n_; ++index) {
                const int value = permutation[static_cast<std::size_t>(index)];
                const int reflected = (n_ - value) % n_;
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
                representatives_.insert(representatives_.end(),
                                        permutation.begin(),
                                        permutation.begin() + n_);
            }
        } while (std::next_permutation(tail.begin(), tail.end()));

        orbits_ = orbit;
        if (orbits_ != tail_permutations_ / 2) {
            throw std::runtime_error("target-dihedral orbit count mismatch");
        }
        std::cerr << "n=" << n_ << " orbits=" << orbits_ << '\n';

        base_.resize(orbits_);
        terminal_.resize(orbits_);
#ifdef _OPENMP
#pragma omp parallel for schedule(static)
#endif
        for (long long state = 0; state < static_cast<long long>(orbits_);
             ++state) {
            const Features state_features =
                features(&representatives_[static_cast<std::size_t>(state) *
                                           static_cast<std::size_t>(n_)]);
            const auto state_index = static_cast<std::size_t>(state);
            base_[state_index] = potential(state_features);
            terminal_[state_index] =
                static_cast<std::uint8_t>(state_features.singleton == 0 &&
                                          state_features.block == 1);
        }
    }

    void build_transitions() {
        transitions_.resize(orbits_ * static_cast<std::size_t>(n_ - 1));
#ifdef _OPENMP
#pragma omp parallel for schedule(static)
#endif
        for (long long state = 0; state < static_cast<long long>(orbits_);
             ++state) {
            std::array<std::uint8_t, 32> changed{};
            const auto* permutation =
                &representatives_[static_cast<std::size_t>(state) *
                                  static_cast<std::size_t>(n_)];
            for (int cut = 2; cut <= n_; ++cut) {
                std::copy(permutation, permutation + n_, changed.begin());
                std::reverse(changed.begin(), changed.begin() + cut);
                canonicalize(changed.data());
                const std::int32_t next =
                    rank_to_orbit_[rank_tail(changed.data())];
                if (next < 0) {
                    std::abort();
                }
                transitions_[static_cast<std::size_t>(state) *
                                 static_cast<std::size_t>(n_ - 1) +
                             static_cast<std::size_t>(cut - 2)] =
                    static_cast<std::uint32_t>(next);
            }
        }

        representatives_.clear();
        representatives_.shrink_to_fit();
        rank_to_orbit_.clear();
        rank_to_orbit_.shrink_to_fit();
    }
};

int parse_int(const char* value) {
    return std::stoi(value);
}

}  // namespace

int main(int argc, char** argv) {
    if (argc < 3) {
        std::cerr
            << "usage: potential_frontier n max_depth "
               "[singleton block hard top bottom two_end_blocks no_block "
               "ss sb bb flip]\n";
        return 2;
    }

    const int n = parse_int(argv[1]);
    const int max_depth = parse_int(argv[2]);
    if (n < 4 || n > 12 || max_depth < 1) {
        return 2;
    }

    Coefficients coefficients;
    if (argc == 14) {
        coefficients.singleton = parse_int(argv[3]);
        coefficients.block = parse_int(argv[4]);
        coefficients.hard = parse_int(argv[5]);
        coefficients.top_block = parse_int(argv[6]);
        coefficients.bottom_block = parse_int(argv[7]);
        coefficients.two_end_blocks = parse_int(argv[8]);
        coefficients.no_block = parse_int(argv[9]);
        coefficients.ss = parse_int(argv[10]);
        coefficients.sb = parse_int(argv[11]);
        coefficients.bb = parse_int(argv[12]);
        coefficients.flip = parse_int(argv[13]);
    } else if (argc != 3) {
        return 2;
    }

    try {
        return Scanner(n, max_depth, coefficients).run();
    } catch (const std::exception& error) {
        std::cerr << error.what() << '\n';
        return 2;
    }
}
