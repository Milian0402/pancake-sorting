#pragma once
#include "finish.hpp"
#include <algorithm>
#include <cstdlib>

namespace pancake::tables {
// Depth-limited search. A gap is an adjacent pair whose labels differ
// by more than one, with a final plate labelled m. A prefix reversal
// changes only the edge at the cut. When gaps == left every move must
// close one. Repeating the previous reversal would cancel it.
inline int bounded(int *p, int m, int *out, int left, int gaps, int previous) {
    if (gaps > left)
        return -1;
    // Projection onto the remaining labels turns each prefix reversal
    // into another prefix reversal or an identity. A sorted suffix is
    // therefore safe to remove even when checking shortest paths.
    while (m && p[m - 1] == m - 1)
        --m;
    if (m <= 10)
        return exact(p, m, out, left);
    unsigned moves[3]{};
    for (int k = 2; k <= m; ++k) {
        if (k == previous)
            continue;
        int y = k == m ? m : p[k];
        int delta = int(std::abs(p[0] - y) > 1) - int(std::abs(p[k - 1] - y) > 1);
        moves[delta + 1] |= 1U << k;
    }
    for (int grade = 0; grade <= std::min(2, left - gaps); ++grade) {
        for (auto mask = moves[grade]; mask; mask &= mask - 1) {
            int k = __builtin_ctz(mask);
            std::reverse(p, p + k);
            int d = bounded(p, m, out + 1, left - 1, gaps + grade - 1, k);
            std::reverse(p, p + k);
            if (d >= 0) {
                out[0] = k;
                return d + 1;
            }
        }
    }
    return -1;
}

// Exact, including the formerly uncovered eleven- and twelve-label
// cases. The maximum depths are also bounded by the independent proof.
inline int dozen(const int *p, int m, int *out, int bound) {
    if (m <= 10)
        return exact(p, m, out, bound);
    if (m > 12)
        return -1;
    int a[12], gaps = 0;
    for (int i = 0; i < m; ++i) {
        a[i] = p[i];
        gaps += std::abs(p[i] - (i + 1 == m ? m : p[i + 1])) > 1;
    }
    for (int left = gaps; left <= std::min(bound, m + 2); ++left) {
        int d = bounded(a, m, out, left, gaps, 0);
        if (d >= 0)
            return d;
    }
    return -1;
}
} // namespace pancake::tables
