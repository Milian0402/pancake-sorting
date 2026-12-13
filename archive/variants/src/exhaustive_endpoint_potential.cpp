// Exact finite checker for endpoint-corrected cyclic-run potentials.
//
// Split a permutation into maximal cyclic runs, where adjacent values differ
// by 1 modulo n. Let S be the number of singleton runs, B the number of longer
// runs, and T_top/T_bottom indicate that the first/last run is longer. This
// checker evaluates potentials
//
//   Phi = A*S + B*B - E_top*T_top - E_bottom*T_bottom
//
// at flip cost C. A path of d prefix reversals pays when
//
//   C*d + Phi(after) <= Phi(before).
//
// Every permutation is checked exactly through the free action of target-cycle
// rotations and reflections. The min-plus dynamic program is complete once d
// exceeds (max Phi - min Phi)/C. It is not beam search or random sampling.
//
// Build:
//   c++ -std=c++20 -O3 -DNDEBUG -march=native src/exhaustive_endpoint_potential.cpp -o endpoint_scan
// Add -fopenmp when available.
//
// Run:
//   ./endpoint_scan 12 --preset ten-ninths
//   ./endpoint_scan 11 --preset plain-five-fourths
//   ./endpoint_scan 10 --weights 10 20 5 5 9

#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <numeric>
#include <stdexcept>
#include <string>
#include <string_view>
#include <vector>

#ifdef _OPENMP
#include <omp.h>
#endif

namespace {

constexpr int kMaxN = 12;
constexpr std::uint16_t kInfinity = 60000;

struct Potential {
    std::string name;
    int singleton = 10;
    int block = 20;
    int top_discount = 5;
    int bottom_discount = 5;
    int flip_cost = 9;
};

Potential preset(std::string_view name) {
    if (name == "five-fourths") {
        return {"five-fourths", 5, 8, 1, 1, 4};
    }
    if (name == "nine-eighths") {
        return {"nine-eighths", 9, 17, 4, 4, 8};
    }
    if (name == "ten-ninths") {
        return {"ten-ninths", 10, 20, 5, 5, 9};
    }
    if (name == "plain-five-fourths") {
        return {"plain-five-fourths", 5, 8, 0, 0, 4};
    }
    throw std::runtime_error("unknown preset: " + std::string(name));
}

void validate(const Potential& potential) {
    if (potential.singleton <= 0 || potential.block <= 0 ||
        potential.flip_cost <= 0 || potential.top_discount < 0 ||
        potential.bottom_discount < 0) {
        throw std::runtime_error("weights and flip cost must be positive; discounts nonnegative");
    }
    if (potential.block > 2 * potential.singleton) {
        throw std::runtime_error(
            "block weight exceeds two singleton weights; a hidden singleton merge could increase Phi");
    }
    if (potential.top_discount + potential.bottom_discount >= potential.block) {
        throw std::runtime_error("terminal one-block potential must stay positive");
    }
}

class Scanner {
public:
    Scanner(int n, Potential potential, int requested_depth)
        : n_(n), weights_(std::move(potential)) {
        if (n_ < 4 || n_ > kMaxN) {
            throw std::runtime_error("n must satisfy 4 <= n <= 12");
        }
        validate(weights_);
        build_representatives();
        build_transitions();
        complete_depth_ =
            std::max(1, (max_potential_ - min_potential_) / weights_.flip_cost);
        depth_limit_ = requested_depth < 0 ? complete_depth_ : requested_depth;
        if (depth_limit_ < 1) {
            throw std::runtime_error("depth must be positive");
        }
    }

    int run() const {
        std::vector<std::uint16_t> current = potential_;
        std::vector<std::uint16_t> next(orbit_count_);
        std::vector<std::uint16_t> best(orbit_count_, kInfinity);

        std::uint64_t failures = 0;
        int worst_deficit = 0;
        int first_closed_depth = -1;
        std::size_t witness = 0;

        for (int depth = 1; depth <= depth_limit_; ++depth) {
#pragma omp parallel for schedule(static)
            for (long long orbit = 0;
                 orbit < static_cast<long long>(orbit_count_); ++orbit) {
                const std::uint32_t* row =
                    &transition_[static_cast<std::size_t>(orbit) * (n_ - 1)];
                std::uint16_t value = kInfinity;
                for (int move = 0; move < n_ - 1; ++move) {
                    value = std::min(value, current[row[move]]);
                }
                next[orbit] = static_cast<std::uint16_t>(
                    value + weights_.flip_cost);
            }
            current.swap(next);

#pragma omp parallel for schedule(static)
            for (long long orbit = 0;
                 orbit < static_cast<long long>(orbit_count_); ++orbit) {
                best[orbit] = std::min(best[orbit], current[orbit]);
            }

            failures = 0;
            worst_deficit = 0;
#pragma omp parallel for reduction(+ : failures) reduction(max : worst_deficit)
            for (long long orbit = 0;
                 orbit < static_cast<long long>(orbit_count_); ++orbit) {
                if (terminal_[orbit]) {
                    continue;
                }
                const int deficit = static_cast<int>(best[orbit]) -
                                    static_cast<int>(potential_[orbit]);
                if (deficit > 0) {
                    ++failures;
                    worst_deficit = std::max(worst_deficit, deficit);
                }
            }

            std::cerr << "depth=" << depth << " failures=" << failures
                      << " worst_deficit="
                      << (failures == 0 ? 0 : worst_deficit) << '\n';
            if (failures == 0) {
                first_closed_depth = depth;
                break;
            }
        }

        if (failures != 0) {
            for (std::size_t orbit = 0; orbit < orbit_count_; ++orbit) {
                if (terminal_[orbit]) {
                    continue;
                }
                const int deficit = static_cast<int>(best[orbit]) -
                                    static_cast<int>(potential_[orbit]);
                if (deficit == worst_deficit) {
                    witness = orbit;
                    break;
                }
            }
        }

        const bool complete =
            first_closed_depth >= 0 || depth_limit_ >= complete_depth_;
        int coefficient_numerator = weights_.singleton;
        int coefficient_denominator = weights_.flip_cost;
        if (weights_.block > 2 * weights_.singleton) {
            coefficient_numerator = weights_.block;
            coefficient_denominator = 2 * weights_.flip_cost;
        }
        const int divisor =
            std::gcd(coefficient_numerator, coefficient_denominator);
        coefficient_numerator /= divisor;
        coefficient_denominator /= divisor;

        std::cout
            << "preset,n,singleton_weight,block_weight,top_discount,"
               "bottom_discount,flip_cost,coefficient_numerator,"
               "coefficient_denominator,depth_limit,complete_depth,complete,"
               "orbits,permutations,first_closed_depth,failures,"
               "worst_deficit,witness\n";
        std::cout << weights_.name << ',' << n_ << ',' << weights_.singleton
                  << ',' << weights_.block << ',' << weights_.top_discount
                  << ',' << weights_.bottom_discount << ','
                  << weights_.flip_cost << ',' << coefficient_numerator << ','
                  << coefficient_denominator << ',' << depth_limit_ << ','
                  << complete_depth_ << ',' << (complete ? 1 : 0) << ','
                  << orbit_count_ << ','
                  << orbit_count_ * static_cast<std::size_t>(2 * n_) << ','
                  << first_closed_depth << ',' << failures << ','
                  << (failures == 0 ? 0 : worst_deficit) << ',';
        if (failures != 0) {
            const std::uint8_t* permutation = &representative_[witness * n_];
            for (int index = 0; index < n_; ++index) {
                if (index != 0) {
                    std::cout << ' ';
                }
                std::cout << static_cast<int>(permutation[index]);
            }
        }
        std::cout << '\n';

        if (!complete) {
            return 2;
        }
        return failures == 0 ? 0 : 1;
    }

private:
    std::uint32_t rank_tail(const std::uint8_t* permutation) const {
        std::uint32_t rank = 0;
        for (int index = 1; index < n_; ++index) {
            int smaller = 0;
            for (int later = index + 1; later < n_; ++later) {
                smaller += permutation[later] < permutation[index];
            }
            rank = rank * (n_ - index) + smaller;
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
            const int forward = permutation[index];
            const int reflected = (n_ - forward) % n_;
            if (forward < reflected) {
                return;
            }
            if (forward > reflected) {
                for (int position = 1; position < n_; ++position) {
                    permutation[position] = static_cast<std::uint8_t>(
                        (n_ - permutation[position]) % n_);
                }
                return;
            }
        }
    }

    bool adjacent(int left, int right) const {
        const int distance = std::abs(left - right);
        return distance == 1 || distance == n_ - 1;
    }

    int potential_of(const std::uint8_t* permutation,
                     int* run_count = nullptr) const {
        int singletons = 0;
        int blocks = 0;
        int runs = 0;
        bool top_block = false;
        bool bottom_block = false;

        int start = 0;
        while (start < n_) {
            int stop = start;
            while (stop + 1 < n_ &&
                   adjacent(permutation[stop], permutation[stop + 1])) {
                ++stop;
            }
            const bool block = stop > start;
            singletons += !block;
            blocks += block;
            if (runs == 0) {
                top_block = block;
            }
            if (stop == n_ - 1) {
                bottom_block = block;
            }
            ++runs;
            start = stop + 1;
        }

        if (run_count != nullptr) {
            *run_count = runs;
        }
        return weights_.singleton * singletons + weights_.block * blocks -
               weights_.top_discount * static_cast<int>(top_block) -
               weights_.bottom_discount * static_cast<int>(bottom_block);
    }

    void build_representatives() {
        std::size_t tail_factorial = 1;
        for (int value = 2; value < n_; ++value) {
            tail_factorial *= value;
        }
        orbit_of_rank_.assign(tail_factorial, -1);

        std::vector<int> tail(n_ - 1);
        std::iota(tail.begin(), tail.end(), 1);
        std::array<std::uint8_t, kMaxN> permutation{};
        permutation[0] = 0;

        do {
            for (int index = 1; index < n_; ++index) {
                permutation[index] = static_cast<std::uint8_t>(tail[index - 1]);
            }
            bool keep = true;
            for (int index = 1; index < n_; ++index) {
                const int forward = permutation[index];
                const int reflected = (n_ - forward) % n_;
                if (forward < reflected) {
                    keep = true;
                    break;
                }
                if (forward > reflected) {
                    keep = false;
                    break;
                }
            }
            if (!keep) {
                continue;
            }
            const std::uint32_t rank = rank_tail(permutation.data());
            orbit_of_rank_[rank] = static_cast<std::int32_t>(orbit_count_++);
            representative_.insert(representative_.end(), permutation.begin(),
                                   permutation.begin() + n_);
        } while (std::next_permutation(tail.begin(), tail.end()));

        const std::size_t expected = tail_factorial / 2;
        if (orbit_count_ != expected) {
            throw std::runtime_error(
                "target-dihedral representative count mismatch");
        }

        potential_.resize(orbit_count_);
        terminal_.resize(orbit_count_);
        min_potential_ = std::numeric_limits<int>::max();
        max_potential_ = std::numeric_limits<int>::min();

#pragma omp parallel for reduction(min : min_potential_) reduction(max : max_potential_)
        for (long long orbit = 0;
             orbit < static_cast<long long>(orbit_count_); ++orbit) {
            int runs = 0;
            const int value = potential_of(
                &representative_[static_cast<std::size_t>(orbit) * n_], &runs);
            if (value < 0 || value >= kInfinity / 2) {
                std::abort();
            }
            potential_[orbit] = static_cast<std::uint16_t>(value);
            terminal_[orbit] = runs == 1;
            min_potential_ = std::min(min_potential_, value);
            max_potential_ = std::max(max_potential_, value);
        }

        std::cerr << "preset=" << weights_.name << " n=" << n_
                  << " orbits=" << orbit_count_ << " permutations="
                  << orbit_count_ * 2 * n_
                  << " min_potential=" << min_potential_
                  << " max_potential=" << max_potential_ << '\n';
    }

    void build_transitions() {
        transition_.resize(orbit_count_ * static_cast<std::size_t>(n_ - 1));

#pragma omp parallel for schedule(static)
        for (long long orbit = 0;
             orbit < static_cast<long long>(orbit_count_); ++orbit) {
            std::array<std::uint8_t, kMaxN> permutation{};
            const std::uint8_t* source =
                &representative_[static_cast<std::size_t>(orbit) * n_];
            for (int cut = 2; cut <= n_; ++cut) {
                for (int index = 0; index < cut; ++index) {
                    permutation[index] = source[cut - 1 - index];
                }
                for (int index = cut; index < n_; ++index) {
                    permutation[index] = source[index];
                }
                canonicalize(permutation.data());
                const std::int32_t target =
                    orbit_of_rank_[rank_tail(permutation.data())];
                if (target < 0) {
                    std::abort();
                }
                transition_[static_cast<std::size_t>(orbit) * (n_ - 1) +
                            (cut - 2)] = static_cast<std::uint32_t>(target);
            }
        }
    }

    int n_;
    Potential weights_;
    int depth_limit_ = 0;
    int complete_depth_ = 0;
    int min_potential_ = 0;
    int max_potential_ = 0;
    std::size_t orbit_count_ = 0;
    std::vector<std::int32_t> orbit_of_rank_;
    std::vector<std::uint8_t> representative_;
    std::vector<std::uint32_t> transition_;
    std::vector<std::uint16_t> potential_;
    std::vector<std::uint8_t> terminal_;
};

int as_int(const char* text) {
    std::size_t used = 0;
    const int value = std::stoi(text, &used);
    if (used != std::string(text).size()) {
        throw std::runtime_error("invalid integer: " + std::string(text));
    }
    return value;
}

}  // namespace

int main(int argc, char** argv) {
    if (argc < 2) {
        std::cerr
            << "usage: endpoint_scan n [--preset NAME] [--depth N]\n"
               "       endpoint_scan n --weights A B E_TOP E_BOTTOM C "
               "[--depth N]\n"
               "presets: five-fourths, nine-eighths, ten-ninths, "
               "plain-five-fourths\n";
        return 2;
    }

    try {
        const int n = as_int(argv[1]);
        Potential potential = preset("ten-ninths");
        int depth = -1;
        for (int index = 2; index < argc; ++index) {
            const std::string argument = argv[index];
            if (argument == "--preset") {
                if (++index >= argc) {
                    throw std::runtime_error("--preset requires a name");
                }
                potential = preset(argv[index]);
            } else if (argument == "--weights") {
                if (index + 5 >= argc) {
                    throw std::runtime_error(
                        "--weights requires A B E_TOP E_BOTTOM C");
                }
                potential.name = "custom";
                potential.singleton = as_int(argv[++index]);
                potential.block = as_int(argv[++index]);
                potential.top_discount = as_int(argv[++index]);
                potential.bottom_discount = as_int(argv[++index]);
                potential.flip_cost = as_int(argv[++index]);
            } else if (argument == "--depth") {
                if (++index >= argc) {
                    throw std::runtime_error("--depth requires an integer");
                }
                depth = as_int(argv[index]);
            } else {
                throw std::runtime_error("unexpected argument: " + argument);
            }
        }
        return Scanner(n, std::move(potential), depth).run();
    } catch (const std::exception& error) {
        std::cerr << error.what() << '\n';
        return 2;
    }
}
