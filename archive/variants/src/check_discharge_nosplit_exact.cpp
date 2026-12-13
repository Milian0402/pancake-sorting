#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <string>
#include <vector>

namespace {

constexpr int MAX_N = 10;
using Perm = std::array<std::uint8_t, MAX_N>;

std::array<std::uint32_t, MAX_N + 1> factorials() {
    std::array<std::uint32_t, MAX_N + 1> f{};
    f[0] = 1;
    for (int i = 1; i <= MAX_N; ++i) f[i] = f[i - 1] * static_cast<std::uint32_t>(i);
    return f;
}
const auto FACT = factorials();

int select_kth(std::uint16_t mask, int k) {
    for (int value = 0; value < MAX_N; ++value) {
        if ((mask & (std::uint16_t{1} << value)) == 0) continue;
        if (k == 0) return value;
        --k;
    }
    std::abort();
}

void unrank_perm(std::uint32_t rank, int n, Perm &p) {
    std::uint16_t unused = static_cast<std::uint16_t>((std::uint16_t{1} << n) - 1);
    for (int i = 0; i < n; ++i) {
        const auto place = FACT[n - 1 - i];
        const int digit = static_cast<int>(rank / place);
        rank %= place;
        const int value = select_kth(unused, digit);
        p[i] = static_cast<std::uint8_t>(value);
        unused = static_cast<std::uint16_t>(unused & ~(std::uint16_t{1} << value));
    }
}

std::uint32_t rank_perm(const Perm &p, int n) {
    std::uint16_t unused = static_cast<std::uint16_t>((std::uint16_t{1} << n) - 1);
    std::uint32_t rank = 0;
    for (int i = 0; i < n; ++i) {
        const int value = p[i];
        const std::uint16_t below = static_cast<std::uint16_t>(
            unused & ((std::uint16_t{1} << value) - 1));
        const int digit = __builtin_popcount(static_cast<unsigned>(below));
        rank += static_cast<std::uint32_t>(digit) * FACT[n - 1 - i];
        unused = static_cast<std::uint16_t>(unused & ~(std::uint16_t{1} << value));
    }
    return rank;
}

bool target_adjacent(int a, int b, int n) {
    const int d = (a - b + n) % n;
    return d == 1 || d == n - 1;
}

struct Decomposition {
    int singletons = 0;
    int blocks = 0;
    std::uint16_t forbidden_cuts = 0;
};

Decomposition decompose(const Perm &p, int n) {
    Decomposition out;
    int lo = 0;
    while (lo < n) {
        int hi = lo + 1;
        while (hi < n && target_adjacent(p[hi - 1], p[hi], n)) ++hi;

        std::uint16_t run_values = 0;
        for (int i = lo; i < hi; ++i) {
            run_values |= static_cast<std::uint16_t>(std::uint16_t{1} << p[i]);
        }

        int first = -1;
        int last = -1;
        bool gap_after_marked = false;
        for (int i = lo; i < hi; ++i) {
            const int mate = p[i] ^ 1;
            const bool marked = (run_values & (std::uint16_t{1} << mate)) != 0;
            if (marked) {
                if (gap_after_marked) std::abort();
                if (first < 0) first = i;
                last = i;
            } else if (first >= 0) {
                gap_after_marked = true;
            }
        }

        if (first < 0) {
            out.singletons += hi - lo;
        } else {
            if (last <= first) std::abort();
            out.singletons += (first - lo) + (hi - 1 - last);
            ++out.blocks;
            for (int cut = first + 1; cut <= last; ++cut) {
                out.forbidden_cuts |= static_cast<std::uint16_t>(std::uint16_t{1} << cut);
            }
        }
        lo = hi;
    }
    if (out.singletons + 2 * out.blocks > n) std::abort();
    return out;
}

void prefix_reverse(Perm &p, int cut) {
    std::reverse(p.begin(), p.begin() + cut);
}

void print_perm(const Perm &p, int n) {
    std::cout << '(';
    for (int i = 0; i < n; ++i) {
        if (i) std::cout << ',';
        std::cout << static_cast<int>(p[i]);
    }
    std::cout << ')';
}

int run_check(int n) {
    if (n < 2 || n > MAX_N || n % 2 != 0) {
        std::cerr << "n must be even and at most " << MAX_N << '\n';
        return 2;
    }
    const std::uint32_t total = FACT[n];
    constexpr std::uint8_t unseen = std::numeric_limits<std::uint8_t>::max();
    std::vector<std::uint8_t> distance(total, unseen);
    std::vector<std::uint32_t> queue;
    queue.reserve(total);

    Perm p{};
    for (int shift = 0; shift < n; ++shift) {
        for (int i = 0; i < n; ++i) p[i] = static_cast<std::uint8_t>((shift + i) % n);
        for (int orientation = 0; orientation < 2; ++orientation) {
            if (orientation == 1) std::reverse(p.begin(), p.begin() + n);
            const auto rank = rank_perm(p, n);
            if (distance[rank] == unseen) {
                distance[rank] = 0;
                queue.push_back(rank);
            }
            if (orientation == 1) std::reverse(p.begin(), p.begin() + n);
        }
    }

    std::size_t head = 0;
    while (head < queue.size()) {
        const std::uint32_t target_rank = queue[head++];
        unrank_perm(target_rank, n, p);
        const std::uint8_t next_distance = static_cast<std::uint8_t>(distance[target_rank] + 1);
        for (int cut = 2; cut <= n; ++cut) {
            prefix_reverse(p, cut);
            const auto predecessor_rank = rank_perm(p, n);
            if (distance[predecessor_rank] == unseen) {
                const auto dec = decompose(p, n);
                if ((dec.forbidden_cuts & (std::uint16_t{1} << cut)) == 0) {
                    distance[predecessor_rank] = next_distance;
                    queue.push_back(predecessor_rank);
                }
            }
            prefix_reverse(p, cut);
        }
    }

    if (queue.size() != total) {
        std::cerr << "unreachable states: " << (total - queue.size()) << '\n';
        return 1;
    }

    int max_distance = 0;
    int max_deficit2 = std::numeric_limits<int>::min();
    std::uint64_t nonterminal_tight = 0;
    int min_positive_slack2 = std::numeric_limits<int>::max();
    std::vector<std::uint64_t> distance_hist(32, 0);
    std::vector<std::uint64_t> slack_hist(64, 0);
    std::vector<std::uint32_t> max_examples;

    for (std::uint32_t rank = 0; rank < total; ++rank) {
        unrank_perm(rank, n, p);
        const auto dec = decompose(p, n);
        const int d = distance[rank];
        const int budget2 = 3 * dec.singletons + 4 * dec.blocks - 4;
        const int deficit2 = 2 * d - budget2;
        const int slack2 = -deficit2;
        max_distance = std::max(max_distance, d);
        ++distance_hist[d];
        if (slack2 < 0 || slack2 >= static_cast<int>(slack_hist.size())) return 1;
        ++slack_hist[slack2];
        if (slack2 > 0) min_positive_slack2 = std::min(min_positive_slack2, slack2);
        if (deficit2 > max_deficit2) {
            max_deficit2 = deficit2;
            max_examples.clear();
            max_examples.push_back(rank);
        } else if (deficit2 == max_deficit2 && max_examples.size() < 12) {
            max_examples.push_back(rank);
        }
        if (deficit2 == 0 && d > 0) ++nonterminal_tight;
    }

    std::cout << "n=" << n << " states=" << total << " terminals=" << 2 * n
              << " max_distance=" << max_distance << " max_deficit=" << max_deficit2 << "/2"
              << " nonterminal_tight=" << nonterminal_tight;
    if (min_positive_slack2 == std::numeric_limits<int>::max()) {
        std::cout << " min_positive_slack=none";
    } else {
        std::cout << " min_positive_slack=" << min_positive_slack2 << "/2";
    }
    std::cout << '\n';

    std::cout << "max-deficit examples:\n";
    for (const auto rank : max_examples) {
        unrank_perm(rank, n, p);
        const auto dec = decompose(p, n);
        std::cout << "  ";
        print_perm(p, n);
        std::cout << " d=" << static_cast<int>(distance[rank]) << " S=" << dec.singletons
                  << " B=" << dec.blocks << " 2nu=" << 3 * dec.singletons + 4 * dec.blocks << '\n';
    }

    std::cout << "distance histogram:";
    for (std::size_t i = 0; i < distance_hist.size(); ++i) {
        if (distance_hist[i]) std::cout << ' ' << i << ':' << distance_hist[i];
    }
    std::cout << '\n';
    std::cout << "slack/2 histogram:";
    for (std::size_t i = 0; i < slack_hist.size(); ++i) {
        if (slack_hist[i]) std::cout << ' ' << i << "/2:" << slack_hist[i];
    }
    std::cout << '\n';

    if (max_deficit2 > 0) {
        std::cerr << "FAIL: potential inequality violated\n";
        return 1;
    }
    std::cout << "PASS: d_ns(pi, terminal) <= nu(pi)-2 for every state\n";
    return 0;
}

}  // namespace

int main(int argc, char **argv) {
    int n = 10;
    if (argc == 2) n = std::stoi(argv[1]);
    return run_check(n);
}
