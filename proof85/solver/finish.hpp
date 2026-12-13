#pragma once
#include "pattern.hpp"
#include <cstdlib>

namespace pancake {
namespace tables {
#include "tables.inc"

inline int next(const unsigned char *table, int i) {
    return (table[i >> 1] >> ((i & 1) * 4)) & 15;
}

template <class T> int exact(const T *a, int n, int *out, int cap) {
    if (n < 0 || n > 10)
        return -1;
    Pattern p;
    for (int i = 0; i < n; ++i)
        p.digits[i] = a[i];
    int d = 0;
    for (;;) {
        int k = next(plain[n], p.index<false>(n));
        if (!k)
            return d;
        if (k < 2 || k > n || d >= cap)
            return -1;
        out[d++] = k;
        p.turn<false>(k);
    }
}

// Compress a small number of monotone intervals. In particular, never
// charge a one-pancake flip to reorient a singleton. The signed tree
// minimizes flips subject to keeping each of these intervals intact.
template <class T> int finish(const T *a, int n, int *out, int cap) {
    while (n && int(a[n - 1]) == n - 1)
        --n;
    if (n <= 10)
        return exact(a, n, out, cap);
    int m = 0;
    int first[6], length[6];
    Pattern p;
    for (int i = 0; i < n;) {
        if (m >= 6)
            return -1;
        int j = i + 1;
        while (j < n && std::abs(int(a[j]) - int(a[j - 1])) == 1)
            ++j;
        length[m] = j - i;
        first[m] = a[i];
        p.digits[m] = j - i == 1 ? 0 : (a[i] < a[j - 1] ? 1 : 2);
        ++m;
        i = j;
    }
    for (int i = 0; i < m; ++i) {
        for (int j = 0; j < m; ++j) {
            if (first[j] < first[i])
                p.digits[i] += 3;
        }
    }
    int d = 0;
    for (;;) {
        int k = next(intervals[m], p.index<true>(m));
        if (!k)
            return d;
        if (k > m || d >= cap)
            return -1;
        int cut = 0;
        for (int j = 0; j < k; ++j)
            cut += length[j];
        if (cut < 2)
            return -1;
        out[d++] = cut;
        p.turn<true>(k);
        std::reverse(length, length + k);
    }
}
} // namespace tables
} // namespace pancake
