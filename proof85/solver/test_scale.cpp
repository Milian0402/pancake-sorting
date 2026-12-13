#include "pancakes.h"
#include <algorithm>
#include <cassert>
#include <chrono>
#include <climits>
#include <iostream>
#include <numeric>
#include <random>
#include <vector>

using Row = std::vector<int>;
int main(int argc, char **argv) {
    if (argc != 2 && argc != 3)
        return 2;
    bool quick = argc == 3;
    assert(!pancake_open(nullptr) && !pancake_open("") && !pancake_open("nonexistent"));
    pancake_close(nullptr);
    auto book = pancake_open(argv[1]);
    assert(book);
    const int maximum = 2000000;
    assert(pancake_scale_cap(-1) == PANCAKE_RANGE &&
           pancake_scale_cap(maximum + 1) == PANCAKE_RANGE);
    int z[8] = {};
    assert(pancake_scale_check(nullptr, 0, nullptr, 0));
    assert(!pancake_scale_check(nullptr, 1, nullptr, 0));
    assert(!pancake_scale_check(z, 2, nullptr, 0));
    assert(!pancake_scale_check(z, 1, z, -1));
    assert(!pancake_scale_check(z, 1, z, 1));
    assert(!pancake_scale_check(z, 1, nullptr, 1));
    assert(pancake_scale(book, nullptr, 0, 0, nullptr, 0, nullptr) == 0);
    assert(pancake_scale(book, z, 1, 0, nullptr, 0, nullptr) == 0);
    assert(pancake_scale(nullptr, z, 1, 0, nullptr, 0, nullptr) == PANCAKE_INVALID);
    assert(pancake_scale(book, z, 2, 0, z + 2, 0, nullptr) == PANCAKE_RANGE);
    assert(pancake_scale(book, nullptr, 2, 0, z + 2, 6, nullptr) == PANCAKE_INVALID);
    assert(pancake_scale(book, z, 2, 0, nullptr, 6, nullptr) == PANCAKE_INVALID);
    for (int v : {INT_MIN, -2, 65, INT_MAX})
        assert(pancake_scale(book, z, 1, v, z + 2, 6, nullptr) == PANCAKE_INVALID);
    for (int v : {INT_MIN, -1, 0, 2, INT_MAX}) {
        z[0] = v;
        assert(pancake_scale(book, z, 2, 0, z + 2, 6, nullptr) == PANCAKE_INVALID);
    }
    int checks = 0;
    auto test = [&](const Row &p, int samples, bool timing = false) {
        const int n = int(p.size()), limit = pancake_scale_cap(n);
        Row w(limit + 2, INT_MIN), original = p;
        pancake_steps detail{};
        auto start = std::chrono::steady_clock::now();
        int count = pancake_scale(book, p.data(), n, samples, w.data() + 1, limit, &detail);
        double ms =
            std::chrono::duration<double>(std::chrono::steady_clock::now() - start).count() * 1000;
        if (count < 0) {
            std::cerr << "Status " << count << " n=" << n << " samples=" << samples << " after "
                      << checks << " tests\n";
            for (int x : p)
                std::cerr << x << " ";
            std::cerr << std::endl;
        }
        assert(0 <= count && count <= limit && p == original);
        assert(w.front() == INT_MIN && w.back() == INT_MIN);
        assert(pancake_scale_check(p.data(), n, w.data() + 1, count));
        // Independent, straightforward replay of every word.
        for (int i = 1; i <= count; ++i) {
            assert(w[i] >= 2 && w[i] <= n);
            std::reverse(original.begin(), original.begin() + w[i]);
        }
        for (int j = 0; j < n; ++j)
            assert(original[j] == j);
        if (timing)
            std::cout << "n=" << n << " samples=" << samples << " flips=" << count
                      << " cap=" << limit << " ms=" << ms << " episodes=" << detail.episodes
                      << " setups=" << detail.setups << std::endl;
        ++checks;
        return count;
    };
    std::mt19937 gen(71102);
    for (int n = 0; n <= (quick ? 28 : 220); ++n) {
        Row p(n);
        std::iota(p.begin(), p.end(), 0);
        auto all = [&]() {
            for (int f : {-1, 0, 1, 8, 32, 64})
                test(p, f);
        };
        all();
        if (n < 2)
            continue;
        std::reverse(p.begin(), p.end());
        all();
        for (int i = 0; i < (quick ? 16 : 56); ++i) {
            std::shuffle(p.begin(), p.end(), gen);
            all();
            if (i % 4 == 0) {
                std::iota(p.begin(), p.end(), 0);
                for (int j = gen() % (n / 2) + 1; j > 0; --j)
                    std::reverse(p.begin(), p.begin() + 2 + gen() % (n - 1));
                all();
            }
        }
        for (int d = 1; d < n; ++d)
            if (std::gcd(n, d) == 1) {
                int b = gen() % n;
                for (int j = 0; j < n; ++j)
                    p[j] = (b + d * j) % n;
                all();
            }
    }
    std::cout << "Boundary and family checks passed " << checks << std::endl;
    for (int n : {4095, 4096, 4097, 10000, 50000, 200000, maximum}) {
        if (quick && n > 10000)
            continue;
        Row p(n);
        std::iota(p.begin(), p.end(), 0);
        if (n == maximum) {
            std::reverse(p.begin(), p.end());
            assert(test(p, 0) == 1);
            continue;
        }
        std::shuffle(p.begin(), p.end(), gen);
        for (int samples : {-1, 0, 8, 32})
            test(p, samples, true);
        if (n % 4 == 0 && n <= 10000) {
            for (int h : {n / 2 - 1, n / 2 + 1}) {
                for (int j = 0; j < n; ++j)
                    p[j] = int((1LL * h * j) % n);
                assert(test(p, 0) == n + 1);
            }
        }
    }
    pancake_close(book);
    std::cout << "Passed and independently replayed " << checks << " calls" << std::endl;
}
