#pragma once
#include "finish.hpp"
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstring>
#include <memory>
#include <vector>
namespace pancake {
namespace search {

using namespace std;
using U = uint64_t;
struct Random {
    U state;
    unsigned next() {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        return uint32_t(state >> 32);
    }
    int uniform(int n) { return int((U(next()) * unsigned(n)) >> 32); }
};
static inline bool linked(int x, int y) { return unsigned(x - y + 1) <= 2; }
static inline int turn(int i, int k) { return i < k ? k - 1 - i : i; }
// The inverse changes at all positions whose old index was below k.
// This loop is independent across labels and vectorizes well.
template <class T>
static inline void advance(T *__restrict f, T *__restrict r, const T *__restrict a,
                           const T *__restrict b, int n, int k) {
    for (int j = 0; j < k; j++)
        f[j] = a[k - j - 1];
    memcpy(f + k, a + k, sizeof(T) * (n + 1 - k));
    T top = T(k - 1);
    for (int j = 0; j <= n; j++)
        r[j] = b[j] <= top ? T(top - b[j]) : b[j];
}
// High bits sort by signed score. In the low word we keep the cut
// (20 bits), parent index (7 bits), a spare bit, the change in gap
// count (1 bit) and the number of singletons consumed (2 bits).
static inline U pack(int score, int i, int k, int merge, int lost) {
    return U(uint32_t(score) ^ 0x80000000u) << 32 | unsigned(k) | (i << 20) |
           unsigned(merge) << 28 | unsigned(lost) << 29;
}
template <class T, int N> struct Access {
    const T *p, *r;
    const int *cuts;
    int m;
    int a(int i) const {
        for (int j = N - 2; j >= 0; --j)
            if (j < m)
                i = turn(i, cuts[j]);
        return p[i];
    }
    int b(int i) const {
        int x = r[i];
        for (int j = 0; j < N - 1; ++j)
            if (j < m)
                x = turn(x, cuts[j]);
        return x;
    }
    // For a direct candidate, y is next to x in label order. Its only
    // other possible contact is 2*y-x. Return a rank beyond the plate
    // when the second neighbor is missing.
    int outside(int x, int y, int n) const {
        int z = 2 * y - x;
        return unsigned(z) <= unsigned(n) ? b(z) : n + 2;
    }
    // The new top is x. A neighbor y at position j >= 2 cannot be preceded
    // by x. Only the other neighbor 2*y - x could therefore block the next
    // direct move. Read both ranks from the inverse instead of chasing a
    // dependent load in the forward array.
    int next(int k, int n, int reward, int multiple) const {
        int x = a(k - 1), hits = 0;
        for (int y : {x - 1, x + 1}) {
            if (y < 0)
                continue;
            int other = 2 * y - x;
            int j = turn(b(y), k);
            hits += (j >= 2) & (unsigned(other) > unsigned(n) || turn(b(other), k) != j - 1);
        }
        return hits == 0 ? 0 : reward + (hits - 1) * multiple;
    }
};

template <class T> inline void memcpy_rev(T *__restrict dst, const T *__restrict src, int len) {
    for (int j = 0; j < len; ++j)
        dst[j] = src[len - 1 - j];
}
template <class T, int N>
inline void deliver(T *__restrict f, T *__restrict r, const T *__restrict a, const T *__restrict b,
                    const int *cuts, int n, int k) {
    if constexpr (N == 1)
        advance(f, r, a, b, n, k);
    if constexpr (N == 2) {
        int h = cuts[0];
        if (k > h) {
            memcpy_rev(f, a + h, k - h);
            memcpy(f + k - h, a, h * sizeof(T));
            memcpy(f + k, a + k, (n + 1 - k) * sizeof(T));
        } else {
            memcpy(f, a + h - k, k * sizeof(T));
            memcpy_rev(f + k, a, h - k);
            memcpy(f + h, a + h, (n + 1 - h) * sizeof(T));
        }
    }
    if constexpr (N >= 3) {
        int start = 0;
        while (start < n + 1) {
            int len = n + 1 - start, i = start, sign = 1;
            for (int j = N - 1; j >= 0; --j) {
                int pos = j == N - 1 ? k : cuts[j];
                if (i < pos) {
                    if (sign == 1)
                        len = min(len, pos - i);
                    i = pos - 1 - i;
                    sign = -sign;
                } else if (sign < 0)
                    len = min(len, i - pos + 1);
            }
            if (sign > 0)
                memcpy(f + start, a + i, len * sizeof(T));
            else
                memcpy_rev(f + start, a + i - len + 1, len);
            start += len;
        }
    }
    if constexpr (N >= 2) {
        T off[N];
        for (int i = 0; i < N - 1; ++i)
            off[i] = T(cuts[i] - 1);
        off[N - 1] = T(k - 1);
        for (int j = 0; j <= n; ++j) {
            T v = b[j];
            for (int i = 0; i < N; ++i)
                v = v <= off[i] ? T(off[i] - v) : v;
            r[j] = v;
        }
    }
}
// The forward and inverse arrays describe the same checkpoint.
// A candidate can refer to an older checkpoint with pending cuts.
// Read a position by undoing those cuts, or read a label's position
// by applying them in forward order. The two operations are inverses.
template <class T, int N, int Delay> struct State {
    T *a, *b;
    int cuts[N + Delay], ancestor;
    int g, s, last;
    Access<T, N + Delay> view(int stage) const { return {a, b, cuts, stage}; }
};

// Every N levels, materialize a new checkpoint in the other half of
// the arena. With two deferred cuts, siblings and cousins can still
// share the checkpoint of a common ancestor. A later branch can never
// overwrite a parent that is being read.
template <class T, int N, int Delay> struct Layer {
    static_assert(Delay == 0 || Delay == 2);
    static_assert(N >= 1 && N <= 3);
    int slots[64];
    T *dst;
    int n, stage;
    Layer(T *arena, int width, int size, int depth) : n(size) {
        stage = depth <= Delay ? depth - 1 : (depth - 1 - Delay) % N + Delay;
        int target = depth <= Delay ? 0 : ((depth - Delay) / N) & 1;
        dst = arena + size_t(2) * width * (n + 1) * target;
        if constexpr (Delay == 2) {
            if (stage + 1 == N + Delay)
                fill_n(slots, width, -1);
        }
    }
    void extend(State<T, N, Delay> &a, const State<T, N, Delay> &q, int j, int parent, int k) {
        // With no pending cuts we materialize every layer. Make that
        // case explicit so the compiler can discard the delayed write.
        if (N + Delay == 1 || stage + 1 == N + Delay) {
            int lane = j;
            if constexpr (Delay == 2) {
                int &slot = slots[q.ancestor];
                if (slot < 0)
                    slot = j;
                lane = slot;
            }
            a.a = dst + size_t(lane) * 2 * (n + 1);
            a.b = a.a + n + 1;
            if (lane == j)
                deliver<T, N>(a.a, a.b, q.a, q.b, q.cuts, n, Delay ? q.cuts[N - 1] : k);
            if constexpr (Delay == 2) {
                a.cuts[0] = q.cuts[N];
                a.cuts[1] = k;
            }
        } else {
            a.a = q.a;
            a.b = q.b;
            for (int t = 0; t < stage; ++t)
                a.cuts[t] = q.cuts[t];
            a.cuts[stage] = k;
        }
        a.ancestor = parent;
    }
};

} // namespace search
} // namespace pancake
