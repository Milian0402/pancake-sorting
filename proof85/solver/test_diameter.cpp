// Exact-distance audit independent of the search's gap heuristic.
// A legal replay gives an upper bound d(p). Verify |d(p)-d(flip(p,k))|
// <= 1 on every edge of the undirected graph. Since d(identity)=0,
// each path to the identity must use at least d(p) edges.
#include "pancakes.h"
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>

using Row = std::array<int, 12>;
using Clock = std::chrono::steady_clock;

int rankAfter(const Row &p, int n, int k) {
    // Enumerate in lexical order. For each digit count the unused
    // smaller labels. Only the first k positions are read backwards.
    unsigned seen = 0;
    int index = 0;
    for (int i = 0; i < n; ++i) {
        int x = p[i < k ? k - 1 - i : i];
        unsigned bit = 1U << x;
        int digit = x - __builtin_popcount(seen & (bit - 1));
        index = index * (n - i) + digit;
        seen |= bit;
    }
    return index;
}

void audit(int n) {
    const auto start = Clock::now();
    auto seconds = [&] { return std::chrono::duration<double>(Clock::now() - start).count(); };
    Row p{};
    std::iota(p.begin(), p.end(), 0);
    int size = 1;
    for (int i = 2; i <= n; ++i)
        size *= i;
    const int limit = pancake_cap(n);
    const int expected[] = {0, 0, 1, 3, 4, 5, 7, 8, 9, 10, 11, 13, 14};
    if (limit != expected[n])
        throw std::runtime_error("wrong cap");
    std::vector<std::uint8_t> distances(size);
    std::array<int, 16> histogram{};
    int index = 0;
    std::uint64_t total = 0;
    const int progress = 25000000;
    do {
        const auto original = p;
        int out[16]{}, src = 0;
        // The small-stack prefix path is shared by all three modes.
        int d = pancake_solve(p.data(), n, index % 3, out, limit, &src);
        if (d < 0 || d > limit || p != original || (d == 0) != (index == 0))
            throw std::runtime_error("solver failed");
        Row q = original;
        for (int j = 0; j < d; ++j) {
            if (out[j] < 2 || out[j] > n)
                throw std::runtime_error("invalid prefix");
            std::reverse(q.begin(), q.begin() + out[j]);
        }
        if (!std::is_sorted(q.begin(), q.end()))
            throw std::runtime_error("replay failed");
        ++histogram[d];
        total += d;
        distances.at(index++) = static_cast<std::uint8_t>(d);
        if (index % progress == 0)
            std::cout << "replayed n=" << n << " cases=" << index << " seconds=" << seconds()
                      << std::endl;
    } while (std::next_permutation(p.begin(), p.begin() + n));
    if (index != size || !histogram[limit])
        throw std::runtime_error("missing cases");
    std::cout << "checked words n=" << n << " cases=" << size << " total=" << total
              << " histogram";
    for (int j = 0; j <= limit; ++j)
        std::cout << " " << histogram[j];
    std::cout << " seconds=" << seconds() << std::endl;
    std::uint64_t edges = 0;
    index = 0;
    do {
        if (rankAfter(p, n, 0) != index)
            throw std::runtime_error("rank mismatch");
        for (int k = 2; k <= n; ++k) {
            if (p[0] > p[k - 1])
                continue;
            const int v = rankAfter(p, n, k);
            if (std::abs(distances.at(v) - distances[index]) > 1)
                throw std::runtime_error("distance changed by more than one");
            ++edges;
        }
        if (++index % progress == 0)
            std::cout << "neighbors n=" << n << " cases=" << index << " seconds=" << seconds()
                      << std::endl;
    } while (std::next_permutation(p.begin(), p.begin() + n));
    if (index != size || 2 * edges != std::uint64_t(size) * std::max(n - 1, 0))
        throw std::runtime_error("incomplete edge coverage");
    std::cout << "optimal n=" << n << " states=" << size << " edges=" << edges
              << " diameter=" << limit << " seconds=" << seconds() << std::endl;
}

int main(int argc, char **argv) {
    const int through = argc > 1 ? std::atoi(argv[1]) : 10;
    if (argc > 2 || through < 0 || through > 12)
        return 2;
    for (int n = 0; n <= through; ++n)
        audit(n);
}
