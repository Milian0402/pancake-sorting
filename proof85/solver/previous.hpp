#pragma once
#include "checkpoint.hpp"
#include <algorithm>
#include <array>
#include <cstdint>
#include <memory>
#include <vector>

// The width-12 and width-32 candidate policies from PR 80, including the original random
// stream and tie ordering. Only the storage and the updates change.
namespace pancake {
namespace previous {
using namespace std;
using namespace search;

struct Choice {
    int rank, src, k, g, s;
    U hash;
    bool operator<(const Choice &b) const { return rank < b.rank; }
};
inline U linkhash(int a, int b) {
    U h = U(min(a, b)) * 0x9E3779B185EBCA87ULL + U(max(a, b)) * 0xD6E8FEB86659FD93ULL;
    h = (h ^ (h >> 30)) * 0xBF58476D1CE4E5B9ULL;
    return h ^ (h >> 27);
}
// cap is the earlier search limit. It must not be reduced branch by
// branch, since that could change random choices or the order of ties.
// We stop an entire level only if its gap lower bound cannot beat best.
template <class T, int width, int N, int S>
int prior(const int *input, int n, int best, int *out) {
    if (n <= 1)
        return 0;
    static_assert(width == 12 || width == 32);
    const int cap = (21 * n - 10) / 13;
    Random rnd{U(13) * 0x9E3779B185EBCA87ULL};
    struct Node : search::State<T, N, S> {
        U hash;
    };
    unique_ptr<T[]> arena(new T[size_t(4) * width * (n + 1)]);
    unique_ptr<unsigned[]> trace(new unsigned[size_t(cap + 1) * width]);
    Node curbuf[width], nextbuf[width];
    auto *cur = curbuf, *next = nextbuf;
    auto &r = cur[0];
    r.a = arena.get();
    r.b = r.a + n + 1;
    for (int j = 0; j < n; ++j) {
        r.a[j] = T(input[j]);
        r.b[input[j]] = T(j);
    }
    r.a[n] = r.b[n] = T(n);
    r.g = r.s = r.last = r.ancestor = 0;
    r.hash = 0;
    for (int j = 0; j < n; ++j)
        if (!linked(r.a[j], r.a[j + 1])) {
            ++r.g;
            r.s += (j == 0 || !linked(r.a[j], r.a[j - 1]));
        }
    if (!r.g)
        return 0;
    if (r.g > cap || r.g >= best)
        return -1;
    int count = 1;
    Choice options[width * 11];
    for (int d = 1; d <= cap; d++) {
        Layer<T, N, S> checkpoint(arena.get(), width, n, d);
        int len = 0;
        bool canBeat = false;
        for (int i = 0; i < count; i++) {
            const auto &q = cur[i];
            auto f = q.view(checkpoint.stage);
            const int x = f.a(0);
            bool direct = false;
            auto emit = [&](int k, bool hit, int views, int y, int outside) {
                int g = q.g - int(hit);
                if (g + d > cap)
                    return;
                int s = q.s;
                if (hit) {
                    s -= int(!linked(x, f.a(1)));
                    s -= int(k < n && outside != k + 1);
                }
                int rank =
                    80 * g - 7 * s - 42 * (views > 0) - 12 * (views == 2) + int(rnd.next() % 27);
                U h = q.hash ^ linkhash(f.a(k - 1), y) ^ linkhash(x, y);
                canBeat |= (d + g < best);
                options[len++] = {rank, i, k, g, s, h};
            };
            for (int y : {x - 1, x + 1})
                if (y >= 0) {
                    int k = f.b(y);
                    int outside = f.outside(x, y, n);
                    if (k >= 2 && outside != k - 1) {
                        direct = true;
                        emit(k, true, f.next(k, n, 1, 1), y, outside);
                    }
                }
            bool explore = width > 12 && q.g <= 10;
            if ((direct && !explore) || q.g + d > cap)
                continue;
            int nm = 0;
            int k = 2 + rnd.next() % (n - 1);
            for (int j = 0; j < n - 1; j++) {
                if (k != q.last && !linked(f.a(k - 1), f.a(k)) && !linked(x, f.a(k))) {
                    int views = f.next(k, n, 1, 1);
                    if (explore || views || nm < 2) {
                        emit(k, false, views, f.a(k), 0);
                        ++nm;
                    }
                    if (nm >= 9)
                        break;
                }
                if (++k > n)
                    k = 2;
            }
        }
        if (!len || !canBeat)
            return -1;
        int pool = min<int>(len, width * 2);
        if (pool < len)
            nth_element(options, options + pool, options + len);
        sort(options, options + pool);
        count = 0;
        for (int j = 0; j < pool && count < width; j++) {
            auto &o = options[j];
            bool seen = false;
            for (int h = 0; h < count; h++)
                if (next[h].hash == o.hash) {
                    seen = true;
                    break;
                }
            if (seen)
                continue;
            const auto &q = cur[o.src];
            auto &a = next[count];
            a.g = o.g;
            a.s = o.s;
            a.hash = o.hash;
            a.last = o.k;
            trace[d * width + count] = unsigned(o.src << 20) | o.k;
            if (!a.g) {
                if (d >= best)
                    return -1;
                for (int t = d, row = count; t > 0; --t) {
                    auto e = trace[t * width + row];
                    out[t - 1] = e & 0xfffff;
                    row = e >> 20;
                }
                return d;
            }
            checkpoint.extend(a, q, count, o.src, o.k);
            ++count;
        }
        swap(cur, next);
    }
    return -1;
}
template <class T, int width> int baseline(const int *input, int n, int best, int *out) {
    if (n <= 320)
        return prior<T, width, 1, 0>(input, n, best, out);
    if (n <= 1536)
        return prior<T, width, 2, 0>(input, n, best, out);
    if (n <= 2560)
        return prior<T, width, 2, 2>(input, n, best, out);
    return prior<T, width, 3, 2>(input, n, best, out);
}
} // namespace previous

} // namespace pancake
