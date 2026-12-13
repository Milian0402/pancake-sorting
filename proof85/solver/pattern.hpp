#pragma once
#include <algorithm>
#include <array>
#include <cstdint>

namespace pancake {

// For plain patterns the low digits are a permutation of 0..n-1.
// A signed pattern uses v = 3*label + orientation. Singleton labels
// have orientation 0. Forward intervals use 1 and reverse intervals 2.
struct Pattern {
    std::array<unsigned char, 10> digits{};

    template <bool Signed> int index(int n) const {
        unsigned mask = 0;
        int rank = 0;
        int signs = 0;
        for (int i = 0; i < n; ++i) {
            unsigned v = digits[i];
            unsigned label = Signed ? v / 3 : v;
            unsigned bit = 1U << label;
            rank = rank * (n - i) + int(label) - __builtin_popcount(mask & (bit - 1));
            mask |= bit;
            if (Signed)
                signs = signs * 3 + int(v % 3);
        }
        if (Signed) {
            for (int i = 0; i < n; ++i)
                rank *= 3;
        }
        return rank + signs;
    }
    template <bool Signed> void turn(int k) {
        std::reverse(digits.begin(), digits.begin() + k);
        if (Signed) {
            for (int i = 0; i < k; ++i) {
                unsigned v = digits[i] % 3;
                if (v)
                    digits[i] += 3 - 2 * int(v);
            }
        }
    }
};

inline int sizeOfTable(int n, bool signedRuns) {
    int t = 1;
    for (int i = 1; i <= n; ++i)
        t *= signedRuns ? 3 * i : i;
    return t;
}
} // namespace pancake
