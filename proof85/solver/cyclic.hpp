#pragma once
#include "beam.hpp"
#include <algorithm>
#include <cstdlib>
#include <vector>

namespace pancake {

// The exact words proved by plus_optimal and minus_optimal in Direct.Strides.
// The caller has already checked every input position against the stride.
inline int halfStride(int n, int step, int *out) {
    if (n < 8 || n % 4 != 0 || std::abs(n / 2 - step) != 1)
        return -1;
    const int h = n / 2;
    int d = 0;
    auto flip = [&](int k) { out[d++] = k; };
    if (step > h) {
        flip(h + 1);
        for (int k = n - 1; k >= 5; k -= 2)
            flip(k);
        flip(2);
        for (int k = n - 2; k > h; k -= 2) {
            flip(k);
            flip(k + 2);
        }
        flip(h - 1);
        flip(h + 2);
        flip(2);
    } else {
        flip(h - 1);
        flip(n - 1);
        flip(h - 1);
        flip(n - 2);
        for (int k = h + 1; k < n - 4; k += 2) {
            flip(k);
            flip(k - 2);
        }
        flip(n - 3);
        flip(n);
        flip(2);
        for (int k = 7; k < n; k += 2)
            flip(k);
        flip(h - 1);
    }
    return d;
}

// Try simple cyclic joins on arithmetic progressions. A long run can cross
// from n-1 back to 0. Keep it intact here and let the linear endgame deal
// with that boundary. A failed trial is harmless.
template <class T> int orbit(const int *input, int n, int cap, int *out, int policy) {
    std::vector<int> p(input, input + n), loc(n);
    for (int j = 0; j < n; ++j)
        loc[p[j]] = j;
    auto linked = [&](int x, int y) {
        const int dif = std::abs(x - y);
        return dif == 1 || dif == n - 1;
    };
    int d = 0;
    auto turn = [&](int k) {
        if (k < 2 || k > n)
            return false;
        if (d && out[d - 1] == k)
            --d;
        else if (d >= cap)
            return false;
        else
            out[d++] = k;
        std::reverse(p.begin(), p.begin() + k);
        for (int j = 0; j < k; ++j)
            loc[p[j]] = j;
        return true;
    };
    // Each successful round reduces the number of cyclic runs.
    for (int round = 0; round < n; ++round) {
        int end = 1;
        while (end < n && linked(p[end - 1], p[end]))
            ++end;
        if (end == n)
            break;
        int choice = 0, score = -1;
        for (int sign : {-1, 1}) {
            const int v = (p[0] + (policy == 1 ? -sign : sign) + n) % n;
            const int k = loc[v];
            if (k < end || linked(v, p[k - 1]))
                continue;
            const bool singleton = k + 1 == n || !linked(v, p[k + 1]);
            const int rank = policy == 2 ? k : int(singleton);
            if (rank > score) {
                score = rank;
                choice = k;
            }
        }
        if (choice) {
            if (!turn(choice))
                return -1;
            continue;
        }
        if (end == 1)
            break;
        // Look up the continuation of the top block. The two orientations
        // of a second block give two different pairs of prefix lengths.
        const int k = loc[(2 * p[end - 1] - p[end - 2] + n) % n];
        if (k < end)
            return -1;
        if (k + 1 < n && linked(p[k], p[k + 1])) {
            if (!turn(end) || !turn(k))
                return -1;
        } else if (linked(p[k], p[k - 1])) {
            if (!turn(k + 1) || !turn(k + 1 - end))
                return -1;
        } else
            break;
    }
    int t = tables::finish(p.data(), n, out + d, cap - d);
    if (t < 0)
        t = search::beam<T>(p.data(), n, cap - d, search::orbitPolicy, out + d);
    return t < 0 ? -1 : d + t;
}

} // namespace pancake
