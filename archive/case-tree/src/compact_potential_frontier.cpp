// Exact block-preserving stress test for an additive pancake potential.
//
// The command line supplies the target-order lengths of already formed cyclic
// blocks. The scanner enumerates every permutation and orientation of those
// blocks, then performs dynamic programming over prefix flips that never cut a
// currently joined run. This reaches much larger total pancake counts than the
// concrete n! scanner, but it is an abstraction and not a universal proof.
//
// Build:
//   c++ -std=c++20 -O3 -DNDEBUG -march=native -fopenmp
//       src/compact_potential_frontier.cpp -o compact_potential_frontier
//
// Run with the default 11/10 candidate:
//   ./compact_potential_frontier 32 1 2 3 3 4 4

#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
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

class Scanner {
public:
    Scanner(int max_depth, std::vector<int> lengths, Coefficients coefficients)
        : max_depth_(max_depth),
          lengths_(std::move(lengths)),
          coefficients_(coefficients),
          m_(static_cast<int>(lengths_.size())) {
        if (m_ < 1 || m_ > 11) {
            throw std::runtime_error("the compact scanner supports 1 to 11 blocks");
        }
        initialize_blocks();
        build_permutations();
        state_count_ = permutation_count_ * static_cast<std::size_t>(orientation_count_);
    }

    int run() const {
        const int infinity = std::numeric_limits<int>::max() / 8;
        std::vector<std::int32_t> base(state_count_);
        std::vector<std::int32_t> current(state_count_);
        std::vector<std::int32_t> next(state_count_);
        std::vector<std::int32_t> best(state_count_, infinity);
        std::vector<std::uint16_t> allowed(state_count_);
        std::vector<std::uint8_t> terminal(state_count_);

#ifdef _OPENMP
#pragma omp parallel for schedule(static)
#endif
        for (long long permutation_id = 0;
             permutation_id < static_cast<long long>(permutation_count_);
             ++permutation_id) {
            const auto* permutation =
                &permutations_[static_cast<std::size_t>(permutation_id) * m_];
            for (int orientation = 0; orientation < orientation_count_;
                 ++orientation) {
                const std::size_t state =
                    static_cast<std::size_t>(permutation_id) * orientation_count_ +
                    orientation;
                base[state] = current[state] =
                    potential(static_cast<std::size_t>(permutation_id), orientation);
                terminal[state] = static_cast<std::uint8_t>(
                    run_count(static_cast<std::size_t>(permutation_id), orientation) == 1);

                std::uint16_t mask = 0;
                if (lengths_[permutation[0]] > 1 &&
                    (m_ == 1 || !joins(permutation[0], permutation[1], orientation))) {
                    mask |= 1u;
                }
                for (int cut = 2; cut < m_; ++cut) {
                    if (!joins(permutation[cut - 1], permutation[cut], orientation)) {
                        mask |= static_cast<std::uint16_t>(1u << (cut - 1));
                    }
                }
                mask |= static_cast<std::uint16_t>(1u << (m_ - 1));
                allowed[state] = mask;
            }
        }

        std::uint64_t failures = 0;
        int worst = -1;
        std::size_t witness = 0;
        int closing_depth = 0;

        for (int depth = 1; depth <= max_depth_; ++depth) {
#ifdef _OPENMP
#pragma omp parallel for schedule(static)
#endif
            for (long long permutation_id = 0;
                 permutation_id < static_cast<long long>(permutation_count_);
                 ++permutation_id) {
                for (int orientation = 0; orientation < orientation_count_;
                     ++orientation) {
                    const std::size_t state =
                        static_cast<std::size_t>(permutation_id) *
                            orientation_count_ +
                        orientation;
                    int value = infinity;
                    std::uint16_t moves = allowed[state];
                    while (moves) {
                        const int move = __builtin_ctz(static_cast<unsigned>(moves));
                        moves &= static_cast<std::uint16_t>(moves - 1);
                        const std::size_t next_state =
                            static_cast<std::size_t>(
                                transitions_[static_cast<std::size_t>(permutation_id) *
                                                 m_ +
                                             move]) *
                                orientation_count_ +
                            static_cast<std::size_t>(
                                orientation ^
                                toggles_[static_cast<std::size_t>(permutation_id) *
                                             m_ +
                                         move]);
                        value = std::min(value, static_cast<int>(current[next_state]));
                    }
                    next[state] = value + coefficients_.flip;
                }
            }
            current.swap(next);

#ifdef _OPENMP
#pragma omp parallel for schedule(static)
#endif
            for (long long state = 0;
                 state < static_cast<long long>(state_count_); ++state) {
                best[state] = std::min(best[state], current[state]);
            }

            failures = 0;
            worst = -1;
            witness = 0;
            for (std::size_t state = 0; state < state_count_; ++state) {
                if (terminal[state]) {
                    continue;
                }
                const int deficit = static_cast<int>(best[state] - base[state]);
                if (deficit > 0) {
                    ++failures;
                    if (deficit > worst) {
                        worst = deficit;
                        witness = state;
                    }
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
            << "blocks,pancakes,max_depth,states,closing_depth,failures,worst,"
               "witness\n"
            << m_ << ',' << label_count_ << ',' << max_depth_ << ','
            << state_count_ << ',' << closing_depth << ',' << failures << ','
            << worst << ',' << (failures ? state_string(witness) : "") << '\n';
        return failures == 0 ? 0 : 1;
    }

private:
    struct Run {
        int left = 0;
        int right = 0;
        int length = 0;
        int orientation = 0;
        bool block = false;
    };

    int max_depth_;
    std::vector<int> lengths_;
    Coefficients coefficients_;
    int m_;
    int label_count_ = 0;
    int oriented_block_count_ = 0;
    int orientation_count_ = 1;
    std::size_t permutation_count_ = 0;
    std::size_t state_count_ = 0;
    std::vector<int> low_;
    std::vector<int> high_;
    std::vector<std::int8_t> orientation_bit_;
    std::vector<std::uint8_t> permutations_;
    std::vector<std::uint32_t> transitions_;
    std::vector<std::uint16_t> toggles_;

    void initialize_blocks() {
        low_.resize(m_);
        high_.resize(m_);
        orientation_bit_.assign(m_, -1);
        for (int block = 0; block < m_; ++block) {
            if (lengths_[block] < 1) {
                throw std::runtime_error("block lengths must be positive");
            }
            low_[block] = label_count_;
            label_count_ += lengths_[block];
            high_[block] = label_count_ - 1;
            if (lengths_[block] > 1) {
                orientation_bit_[block] =
                    static_cast<std::int8_t>(oriented_block_count_++);
            }
        }
        orientation_count_ = 1 << oriented_block_count_;
    }

    std::uint32_t rank_permutation(const int* permutation) const {
        std::uint32_t rank = 0;
        for (int index = 0; index < m_; ++index) {
            int smaller = 0;
            for (int later = index + 1; later < m_; ++later) {
                smaller += permutation[later] < permutation[index];
            }
            rank = rank * (m_ - index) + smaller;
        }
        return rank;
    }

    bool reversed(int block, int orientation) const {
        const int bit = orientation_bit_[block];
        return bit >= 0 && ((orientation >> bit) & 1);
    }

    int left_endpoint(int block, int orientation) const {
        return reversed(block, orientation) ? high_[block] : low_[block];
    }

    int right_endpoint(int block, int orientation) const {
        return reversed(block, orientation) ? low_[block] : high_[block];
    }

    bool joins(int left_block, int right_block, int orientation) const {
        const int distance =
            std::abs(right_endpoint(left_block, orientation) -
                     left_endpoint(right_block, orientation));
        return distance == 1 || distance == label_count_ - 1;
    }

    int signed_gap(int value) const {
        value %= label_count_;
        if (value < 0) {
            value += label_count_;
        }
        if (value > label_count_ / 2) {
            value -= label_count_;
        }
        return value;
    }

    int run_count(std::size_t permutation_id, int orientation) const {
        const auto* permutation = &permutations_[permutation_id * m_];
        int count = 1;
        for (int index = 0; index + 1 < m_; ++index) {
            count += !joins(permutation[index], permutation[index + 1], orientation);
        }
        return count;
    }

    int potential(std::size_t permutation_id, int orientation) const {
        std::array<Run, 16> runs{};
        int run_count = 0;
        int singleton = 0;
        int block_count = 0;
        int hard = 0;
        int ss = 0;
        int sb = 0;
        int bb = 0;

        const auto* permutation = &permutations_[permutation_id * m_];
        int begin = 0;
        while (begin < m_) {
            int end = begin;
            while (end + 1 < m_ &&
                   joins(permutation[end], permutation[end + 1], orientation)) {
                ++end;
            }
            int length = 0;
            for (int index = begin; index <= end; ++index) {
                length += lengths_[permutation[index]];
            }
            const bool is_block = length > 1;
            const int left = left_endpoint(permutation[begin], orientation);
            const int right = right_endpoint(permutation[end], orientation);
            int direction = 0;
            if (is_block) {
                // Endpoints alone do not determine orientation when n is even
                // and a run spans n/2 edges: both directions have the same
                // endpoints. Read the first actual target step instead.
                const int first_block = permutation[begin];
                if (lengths_[static_cast<std::size_t>(first_block)] > 1) {
                    direction = reversed(first_block, orientation) ? -1 : 1;
                } else {
                    if (begin == end) {
                        throw std::runtime_error(
                            "nonsingleton run has no orientation-defining step");
                    }
                    const int second = left_endpoint(permutation[begin + 1], orientation);
                    const int step = (second - left + label_count_) % label_count_;
                    direction = step == 1 ? 1 : -1;
                }
                ++block_count;
            } else {
                ++singleton;
            }
            runs[run_count++] = Run{left, right, length, direction, is_block};
            begin = end + 1;
        }

        for (int index = 0; index + 1 < run_count; ++index) {
            const bool left_block = runs[index].block;
            const bool right_block = runs[index + 1].block;
            if (!left_block && !right_block) {
                ++ss;
            } else if (left_block && right_block) {
                ++bb;
            } else {
                ++sb;
            }
            if (left_block && right_block &&
                runs[index].orientation == runs[index + 1].orientation &&
                std::abs(signed_gap(runs[index + 1].left -
                                    runs[index].right)) == 3) {
                ++hard;
            }
        }

        const int top_block = runs[0].block;
        const int bottom_block = runs[run_count - 1].block;
        const int two_end_blocks =
            top_block && bottom_block && block_count == 2;
        const int no_block = block_count == 0;

        return coefficients_.singleton * singleton +
               coefficients_.block * block_count + coefficients_.hard * hard +
               coefficients_.top_block * top_block +
               coefficients_.bottom_block * bottom_block +
               coefficients_.two_end_blocks * two_end_blocks +
               coefficients_.no_block * no_block + coefficients_.ss * ss +
               coefficients_.sb * sb + coefficients_.bb * bb;
    }

    void build_permutations() {
        permutation_count_ = 1;
        for (int value = 2; value <= m_; ++value) {
            permutation_count_ *= value;
        }
        permutations_.resize(permutation_count_ * m_);
        transitions_.resize(permutation_count_ * m_);
        toggles_.resize(permutation_count_ * m_);

        std::vector<int> order(m_);
        std::iota(order.begin(), order.end(), 0);
        std::array<int, 16> permutation{};
        std::array<int, 16> changed{};
        std::size_t permutation_id = 0;
        do {
            for (int index = 0; index < m_; ++index) {
                permutation[index] = order[index];
                permutations_[permutation_id * m_ + index] =
                    static_cast<std::uint8_t>(permutation[index]);
            }
            for (int cut = 1; cut <= m_; ++cut) {
                std::copy(permutation.begin(), permutation.begin() + m_,
                          changed.begin());
                for (int left = 0, right = cut - 1; left < right;
                     ++left, --right) {
                    const int temporary = changed[left];
                    changed[left] = changed[right];
                    changed[right] = temporary;
                }
                transitions_[permutation_id * m_ + cut - 1] =
                    rank_permutation(changed.data());
                std::uint16_t toggle = 0;
                for (int index = 0; index < cut; ++index) {
                    const int bit = orientation_bit_[permutation[index]];
                    if (bit >= 0) {
                        toggle ^= static_cast<std::uint16_t>(1u << bit);
                    }
                }
                toggles_[permutation_id * m_ + cut - 1] = toggle;
            }
            ++permutation_id;
        } while (std::next_permutation(order.begin(), order.end()));
    }

    std::string state_string(std::size_t state) const {
        const std::size_t permutation_id = state / orientation_count_;
        const int orientation = static_cast<int>(state % orientation_count_);
        const auto* permutation = &permutations_[permutation_id * m_];
        std::ostringstream output;
        for (int index = 0; index < m_; ++index) {
            if (index) {
                output << ' ';
            }
            const int block = permutation[index];
            output << (reversed(block, orientation) ? '-' : '+') << block << '['
                   << lengths_[block] << ']';
        }
        return output.str();
    }
};

int parse_int(const char* value) {
    return std::stoi(value);
}

}  // namespace

int main(int argc, char** argv) {
    if (argc < 3) {
        std::cerr
            << "usage: compact_potential_frontier max_depth len1 len2 ...\n"
               "or: compact_potential_frontier max_depth --coeff "
               "singleton block hard top bottom two_end_blocks no_block "
               "ss sb bb flip -- len1 len2 ...\n";
        return 2;
    }

    try {
        const int max_depth = parse_int(argv[1]);
        if (max_depth < 1) {
            throw std::invalid_argument("max_depth must be positive");
        }
        Coefficients coefficients;
        std::vector<int> lengths;
        if (std::string(argv[2]) == "--coeff") {
            if (argc < 16 || std::string(argv[14]) != "--") {
                return 2;
            }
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
            for (int index = 15; index < argc; ++index) {
                lengths.push_back(parse_int(argv[index]));
            }
        } else {
            for (int index = 2; index < argc; ++index) {
                lengths.push_back(parse_int(argv[index]));
            }
        }
        return Scanner(max_depth, std::move(lengths), coefficients).run();
    } catch (const std::exception& error) {
        std::cerr << error.what() << '\n';
        return 2;
    }
}
