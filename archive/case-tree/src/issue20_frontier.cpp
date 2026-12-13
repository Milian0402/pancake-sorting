// Corrected target-dihedral scanner for GitHub issue #20.
//
// Candidate:
//   P = 15S + 30B + 2 - H - 3BB - 17T + 5E + 31U,
// where E means both ends are blocks and B >= 2, and each flip costs 14.
//
// The equivalent atom coefficients are:
//   singleton block hard top bottom E U SS SB BB flip
//   17        24    -1   -13 -13   5 31 -2  2  3  14
//
// This is finite falsification machinery only. It does not prove arbitrary-n
// coverage.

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
    Scanner(int n, int max_depth) : n_(n), max_depth_(max_depth) {
        if (n_ < 4 || n_ > 11 || max_depth_ < 1) {
            throw std::runtime_error("supported range: 4 <= n <= 11");
        }
        build_representatives();
        build_transitions();
    }

    int run(const std::string& kernel_path) const {
        constexpr int inf = std::numeric_limits<int>::max() / 16;
        std::vector<std::vector<std::int32_t>> layer(
            static_cast<std::size_t>(max_depth_ + 1),
            std::vector<std::int32_t>(orbits_));
        layer[0] = base_;
        std::vector<std::int32_t> best(orbits_, inf);
        std::vector<std::uint8_t> first_depth(orbits_, 0);

        int closing_depth = 0;
        std::uint64_t failures = 0;
        int worst = -1;

        for (int depth = 1; depth <= max_depth_; ++depth) {
#ifdef _OPENMP
#pragma omp parallel for schedule(static)
#endif
            for (long long raw = 0; raw < static_cast<long long>(orbits_); ++raw) {
                const auto state = static_cast<std::size_t>(raw);
                int value = inf;
                const auto* row = &transitions_[state * static_cast<std::size_t>(n_ - 1)];
                for (int move = 0; move < n_ - 1; ++move) {
                    value = std::min(value, static_cast<int>(
                        layer[static_cast<std::size_t>(depth - 1)][row[move]]));
                }
                layer[static_cast<std::size_t>(depth)][state] = value + 14;
            }

            failures = 0;
            worst = -1;
#ifdef _OPENMP
#pragma omp parallel for reduction(+ : failures) reduction(max : worst)
#endif
            for (long long raw = 0; raw < static_cast<long long>(orbits_); ++raw) {
                const auto state = static_cast<std::size_t>(raw);
                best[state] = std::min(best[state], layer[static_cast<std::size_t>(depth)][state]);
                if (!terminal_[state] && first_depth[state] == 0 && best[state] <= base_[state]) {
                    first_depth[state] = static_cast<std::uint8_t>(depth);
                }
                if (!terminal_[state] && best[state] > base_[state]) {
                    ++failures;
                    worst = std::max(worst, static_cast<int>(best[state] - base_[state]));
                }
            }
            std::cerr << "depth=" << depth << " failures=" << failures
                      << " worst=" << worst << '\n';
            if (failures == 0) {
                closing_depth = depth;
                break;
            }
        }

        std::uint64_t last_closing = 0;
        std::uint64_t last_closing_equal = 0;
        if (closing_depth > 0) {
            for (std::size_t state = 0; state < orbits_; ++state) {
                if (terminal_[state]) continue;
                if (first_depth[state] == closing_depth) {
                    ++last_closing;
                    if (layer[static_cast<std::size_t>(closing_depth)][state] == base_[state]) {
                        ++last_closing_equal;
                    }
                }
            }
        }

        std::cout << "n=" << n_ << " orbits=" << orbits_
                  << " represented=" << orbits_ * static_cast<std::size_t>(2 * n_)
                  << " closing_depth=" << closing_depth
                  << " failures=" << failures
                  << " last_closing=" << last_closing
                  << " last_closing_equal=" << last_closing_equal << '\n';

        if (!kernel_path.empty() && closing_depth > 0) {
            emit_kernel(kernel_path, closing_depth, layer, first_depth);
        }
        return failures == 0 ? 0 : 1;
    }

private:
    int n_;
    int max_depth_;
    std::size_t tail_permutations_ = 0;
    std::size_t orbits_ = 0;
    std::vector<std::int32_t> rank_to_orbit_;
    std::vector<std::uint8_t> representatives_;
    std::vector<std::uint32_t> transitions_;
    std::vector<std::int32_t> base_;
    std::vector<std::uint8_t> terminal_;

    bool adjacent(int a, int b) const {
        const int d = std::abs(a - b);
        return d == 1 || d == n_ - 1;
    }

    int signed_gap(int value) const {
        value %= n_;
        if (value < 0) value += n_;
        if (value > n_ / 2) value -= n_;
        return value;
    }

    Features features(const std::uint8_t* p) const {
        std::array<Run, 32> runs{};
        Features out;
        int count = 0;
        for (int lo = 0; lo < n_;) {
            int hi = lo;
            while (hi + 1 < n_ && adjacent(p[hi], p[hi + 1])) ++hi;
            const int length = hi - lo + 1;
            int orientation = 0;
            if (length > 1) {
                orientation = ((static_cast<int>(p[lo + 1]) - static_cast<int>(p[lo]) + n_) % n_ == 1)
                    ? 1 : -1;
            }
            runs[static_cast<std::size_t>(count++)] = Run{
                length, orientation, static_cast<int>(p[lo]), static_cast<int>(p[hi])};
            if (length == 1) ++out.singleton;
            else ++out.block;
            lo = hi + 1;
        }
        out.top = runs[0].length > 1;
        out.bottom = runs[static_cast<std::size_t>(count - 1)].length > 1;
        out.both_ends = out.top && out.bottom && out.block >= 2;
        out.no_block = out.block == 0;
        for (int i = 0; i + 1 < count; ++i) {
            const auto& left = runs[static_cast<std::size_t>(i)];
            const auto& right = runs[static_cast<std::size_t>(i + 1)];
            const bool lb = left.length > 1;
            const bool rb = right.length > 1;
            if (lb && rb) ++out.bb;
            else if (lb || rb) ++out.sb;
            else ++out.ss;
            if (lb && rb && left.orientation == right.orientation &&
                std::abs(signed_gap(right.left - left.right)) == 3) {
                ++out.hard;
            }
        }
        return out;
    }

    int potential(const Features& f) const {
        return 17 * f.singleton + 24 * f.block - f.hard
            - 13 * f.top - 13 * f.bottom + 5 * f.both_ends
            + 31 * f.no_block - 2 * f.ss + 2 * f.sb + 3 * f.bb;
    }

    std::uint32_t rank_tail(const std::uint8_t* p) const {
        std::uint32_t rank = 0;
        for (int i = 1; i < n_; ++i) {
            int smaller = 0;
            for (int j = i + 1; j < n_; ++j) smaller += p[j] < p[i];
            rank = rank * static_cast<std::uint32_t>(n_ - i)
                + static_cast<std::uint32_t>(smaller);
        }
        return rank;
    }

    void canonicalize(std::uint8_t* p) const {
        const int offset = p[0];
        for (int i = 0; i < n_; ++i) {
            p[i] = static_cast<std::uint8_t>((static_cast<int>(p[i]) - offset + n_) % n_);
        }
        for (int i = 1; i < n_; ++i) {
            const int value = p[i];
            const int reflected = (n_ - value) % n_;
            if (value < reflected) return;
            if (value > reflected) {
                for (int j = 1; j < n_; ++j) {
                    p[j] = static_cast<std::uint8_t>((n_ - p[j]) % n_);
                }
                return;
            }
        }
    }

    void build_representatives() {
        tail_permutations_ = 1;
        for (int i = 2; i < n_; ++i) tail_permutations_ *= static_cast<std::size_t>(i);
        rank_to_orbit_.assign(tail_permutations_, -1);
        std::vector<int> tail(static_cast<std::size_t>(n_ - 1));
        std::iota(tail.begin(), tail.end(), 1);
        std::array<std::uint8_t, 32> p{};
        p[0] = 0;
        std::size_t orbit = 0;
        do {
            for (int i = 1; i < n_; ++i) {
                p[static_cast<std::size_t>(i)] = static_cast<std::uint8_t>(
                    tail[static_cast<std::size_t>(i - 1)]);
            }
            bool keep = true;
            for (int i = 1; i < n_; ++i) {
                const int value = p[static_cast<std::size_t>(i)];
                const int reflected = (n_ - value) % n_;
                if (value < reflected) { keep = true; break; }
                if (value > reflected) { keep = false; break; }
            }
            if (keep) {
                rank_to_orbit_[rank_tail(p.data())] = static_cast<std::int32_t>(orbit++);
                representatives_.insert(representatives_.end(), p.begin(), p.begin() + n_);
            }
        } while (std::next_permutation(tail.begin(), tail.end()));
        orbits_ = orbit;
        if (orbits_ != tail_permutations_ / 2) {
            throw std::runtime_error("orbit count mismatch");
        }
        base_.resize(orbits_);
        terminal_.resize(orbits_);
#ifdef _OPENMP
#pragma omp parallel for schedule(static)
#endif
        for (long long raw = 0; raw < static_cast<long long>(orbits_); ++raw) {
            const auto state = static_cast<std::size_t>(raw);
            const auto f = features(&representatives_[state * static_cast<std::size_t>(n_)]);
            base_[state] = potential(f);
            terminal_[state] = static_cast<std::uint8_t>(f.singleton == 0 && f.block == 1);
        }
    }

    void build_transitions() {
        transitions_.resize(orbits_ * static_cast<std::size_t>(n_ - 1));
#ifdef _OPENMP
#pragma omp parallel for schedule(static)
#endif
        for (long long raw = 0; raw < static_cast<long long>(orbits_); ++raw) {
            const auto state = static_cast<std::size_t>(raw);
            const auto* p = &representatives_[state * static_cast<std::size_t>(n_)];
            std::array<std::uint8_t, 32> q{};
            for (int k = 2; k <= n_; ++k) {
                std::copy(p, p + n_, q.begin());
                std::reverse(q.begin(), q.begin() + k);
                canonicalize(q.data());
                const auto next = rank_to_orbit_[rank_tail(q.data())];
                if (next < 0) std::abort();
                transitions_[state * static_cast<std::size_t>(n_ - 1)
                    + static_cast<std::size_t>(k - 2)] = static_cast<std::uint32_t>(next);
            }
        }
    }

    std::string permutation_string(std::size_t state) const {
        std::ostringstream out;
        const auto* p = &representatives_[state * static_cast<std::size_t>(n_)];
        for (int i = 0; i < n_; ++i) {
            if (i) out << ',';
            out << static_cast<int>(p[i]);
        }
        return out.str();
    }

    static std::string vector_string(const std::vector<int>& values) {
        std::ostringstream out;
        for (std::size_t i = 0; i < values.size(); ++i) {
            if (i) out << ',';
            out << values[i];
        }
        return out.str();
    }

    void emit_kernel(
        const std::string& path,
        int closing_depth,
        const std::vector<std::vector<std::int32_t>>& layer,
        const std::vector<std::uint8_t>& first_depth) const {
        std::ofstream out(path);
        if (!out) throw std::runtime_error("cannot open kernel output");
        out << "orbit\tpermutation\tfeatures\tbase\tdepth\tvalue\tslack\tflips\tend_orbit\n";
        for (std::size_t state = 0; state < orbits_; ++state) {
            if (terminal_[state] || first_depth[state] != closing_depth) continue;
            const int value = layer[static_cast<std::size_t>(closing_depth)][state];
            if (value != base_[state]) continue;

            std::vector<int> cuts;
            cuts.reserve(static_cast<std::size_t>(closing_depth));
            std::size_t current = state;
            for (int remaining = closing_depth; remaining >= 1; --remaining) {
                int best_value = std::numeric_limits<int>::max();
                int best_move = -1;
                std::size_t best_next = 0;
                const auto* row = &transitions_[current * static_cast<std::size_t>(n_ - 1)];
                for (int move = 0; move < n_ - 1; ++move) {
                    const auto next = static_cast<std::size_t>(row[move]);
                    const int candidate = layer[static_cast<std::size_t>(remaining - 1)][next];
                    if (candidate < best_value) {
                        best_value = candidate;
                        best_move = move;
                        best_next = next;
                    }
                }
                if (best_move < 0 || best_value + 14 != layer[static_cast<std::size_t>(remaining)][current]) {
                    throw std::runtime_error("path reconstruction failed");
                }
                cuts.push_back(best_move + 2);
                current = best_next;
            }
            const auto f = features(&representatives_[state * static_cast<std::size_t>(n_)]);
            std::vector<int> fv{
                f.singleton, f.block, f.hard, f.top, f.bottom,
                f.both_ends, f.no_block, f.ss, f.sb, f.bb};
            out << state << '\t' << permutation_string(state) << '\t'
                << vector_string(fv) << '\t' << base_[state] << '\t'
                << closing_depth << '\t' << value << '\t'
                << (base_[state] - value) << '\t' << vector_string(cuts)
                << '\t' << current << '\n';
        }
    }
};

}  // namespace

int main(int argc, char** argv) {
    if (argc < 3 || argc > 4) {
        std::cerr << "usage: issue20_frontier n max_depth [kernel.tsv]\n";
        return 2;
    }
    try {
        const int n = std::stoi(argv[1]);
        const int max_depth = std::stoi(argv[2]);
        const std::string output = argc == 4 ? argv[3] : "";
        Scanner scanner(n, max_depth);
        return scanner.run(output);
    } catch (const std::exception& error) {
        std::cerr << error.what() << '\n';
        return 2;
    }
}
