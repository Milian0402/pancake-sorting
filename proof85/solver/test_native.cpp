#include "pancakes.h"
#include <algorithm>
#include <cassert>
#include <climits>
#include <cstdio>
#include <numeric>
#include <random>
#include <vector>

using Row = std::vector<int>;

int exercise(const Row &p) {
    const int n = int(p.size()), limit = pancake_cap(n);
    Row scratch(limit + 2, INT_MIN);
    const auto original = p;
    int previous = limit;
    for (int mode = PANCAKE_SPRINT; mode <= PANCAKE_SHORT; ++mode) {
        int *out = scratch.data() + 1;
        int source = -1;
        int count = pancake_solve(p.data(), n, mode, out, limit, &source);
        assert(0 <= count && count <= previous);
        assert(source >= ALREADY_SORTED && source <= PRIOR_WIDE);
        assert(p == original && scratch.front() == INT_MIN && scratch.back() == INT_MIN);
        assert(pancake_check(p.data(), n, out, count));
        Row q = p;
        for (int i = 0; i < count; ++i) {
            assert(out[i] >= 2 && out[i] <= n);
            std::reverse(q.begin(), q.begin() + out[i]);
        }
        for (int i = 0; i < n; ++i)
            assert(q[i] == i);
        previous = count;
    }
    return previous;
}

int main() {
    int z[8] = {};
    assert(pancake_check(nullptr, 0, nullptr, 0));
    assert(!pancake_check(nullptr, 1, nullptr, 0));
    assert(!pancake_check(nullptr, 0, z, 1));
    assert(!pancake_check(z, 2, nullptr, 0));
    assert(!pancake_check(z, 2, z, -1));
    assert(pancake_solve(nullptr, 0, 0, nullptr, 0, nullptr) == 0);
    assert(pancake_solve(z, 1, 0, nullptr, 0, nullptr) == 0);
    assert(pancake_cap(-1) == PANCAKE_RANGE && pancake_cap(200001) == PANCAKE_RANGE);
    assert(pancake_solve(z, 2, 0, z + 2, 6, nullptr) == PANCAKE_INVALID);
    assert(pancake_solve(z, 2, 0, z + 2, 0, nullptr) == PANCAKE_RANGE);
    assert(pancake_solve(nullptr, 2, 0, z, 8, nullptr) == PANCAKE_INVALID);
    assert(pancake_solve(z, 2, 0, nullptr, 8, nullptr) == PANCAKE_INVALID);
    for (int no : {-1, 3, 5, INT_MAX})
        assert(pancake_solve(z, 1, no, z + 2, 1, nullptr) == PANCAKE_INVALID);
    for (int v : {-1, INT_MIN, 0, 2, INT_MAX}) {
        z[0] = v;
        assert(pancake_solve(z, 2, 0, z + 2, 6, nullptr) == PANCAKE_INVALID);
    }
    std::mt19937 gen(150530);
    int stacks = 0;
    for (int n :
         {0,   1,   2,   3,   7,   8,   9,   10,  11,  12,  15,   20,    29,    30,    61,
          100, 127, 128, 200, 254, 255, 256, 257, 511, 512, 1000, 65535, 65536, 65537, 200000}) {
        Row p(n);
        std::iota(p.begin(), p.end(), 0);
        assert(exercise(p) == 0);
        stacks++;
        if (n < 2)
            continue;
        std::reverse(p.begin(), p.end());
        assert(exercise(p) == 1);
        stacks++;
        std::reverse(p.begin() + n / 2, p.end());
        exercise(p);
        stacks++;
        if (n > 1000)
            continue;
        for (int i = 0; i < (n < 300 ? 40 : 5); ++i) {
            std::shuffle(p.begin(), p.end(), gen);
            exercise(p);
            stacks++;
        }
        if (n > 256)
            continue;
        for (int d = 2; d + 1 < n; ++d) {
            if (std::gcd(d, n) != 1)
                continue;
            for (int b : {0, d - 1, int(gen() % n)}) {
                for (int j = 0; j < n; ++j)
                    p[j] = (d * j + b) % n;
                exercise(p);
                stacks++;
            }
        }
    }
    std::printf("Passed native boundary and replay tests on %d stacks.\n", stacks);
}
