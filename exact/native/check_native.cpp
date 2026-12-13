// Differential replay tests for the SIMD and scalar kernels.
// The sanitize target in the Makefile builds both variants.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <random>

extern "C" int exact32(const unsigned char *, int, unsigned char *, uint64_t);
extern "C" int scalar32(const unsigned char *, int, unsigned char *, uint64_t);
using Row = std::array<unsigned char, 32>;
using Word = std::array<unsigned char, 64>;

int main() {
#ifdef NDEBUG
#error Enable assertions for the test program
#endif
    Row sorted, p;
    std::iota(sorted.begin(), sorted.end(), 0);
    std::mt19937 engine(12578843);
    int completed = 0, deferred = 0;
    for (int n = 0; n <= 32; ++n) {
        for (int pass = 0; pass < 150; ++pass) {
            p = sorted;
            if (pass == 1)
                std::reverse(p.begin(), p.begin() + n);
            if (pass > 1)
                std::shuffle(p.begin(), p.begin() + n, engine);
            Word a{}, b{};
            const auto before = p;
            const int s = exact32(p.data(), n, a.data(), 200000);
            const int t = scalar32(p.data(), n, b.data(), 200000);
            assert(before == p && s == t && a == b);
            if (s == -2) {
                ++deferred;
                continue;
            }
            assert(s >= 0 && s <= 2 * n);
            for (int k = 0; k < s; ++k) {
                assert(2 <= a[k] && a[k] <= n);
                std::reverse(p.begin(), p.begin() + a[k]);
            }
            assert(p == sorted);
            ++completed;
        }
    }
    Word b{};
    assert(exact32(nullptr, 0, nullptr, 0) == 0);
    assert(exact32(nullptr, 3, b.data(), 0) == -3);
    assert(exact32(sorted.data(), 32, nullptr, 0) == -3);
    assert(exact32(sorted.data(), -1, b.data(), 0) == -3);
    assert(exact32(sorted.data(), 33, b.data(), 0) == -3);
    p = sorted;
    p[31] = 13;
    assert(exact32(p.data(), 32, b.data(), 0) == -3);
    p[31] = 255;
    assert(exact32(p.data(), 32, b.data(), 0) == -3);
    std::cout << "Matched all " << completed + deferred << " calls. Replayed " << completed
              << " completed answers. Both versions stopped at the node limit on " << deferred
              << " inputs. Invalid input checks passed.\n";
}
