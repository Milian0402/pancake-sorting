// Exact unsigned prefix reversal on at most 32 labels. Optional fast path.
// No external tables. Only the standalone Lean search and checker are proved.
#include <algorithm>
#include <cstdint>
#if defined(__aarch64__) && !defined(SCALAR)
#include <arm_neon.h>
#endif

namespace {
constexpr int N = 32;

struct alignas(16) Perm {
    uint8_t a[N];
    int operator[](int i) const { return i == N ? N : a[i]; }
};

struct Reversals {
    Perm t[N + 1]{};
    constexpr Reversals() {
        for (int k = 0; k <= N; ++k)
            for (int i = 0; i < N; ++i)
                t[k].a[i] = static_cast<uint8_t>(i < k ? k - 1 - i : i);
    }
};
constexpr Reversals flips{};

// Composition p[q[i]]. Applying a flip to p on the right applies
// the same involution on the left of the inverse.
inline Perm compose(const Perm &p, const Perm &q) {
    Perm r;
#if defined(__aarch64__) && !defined(SCALAR)
    uint8x16x2_t v = vld1q_u8_x2(p.a);
    vst1q_u8(r.a, vqtbl2q_u8(v, vld1q_u8(q.a)));
    vst1q_u8(r.a + 16, vqtbl2q_u8(v, vld1q_u8(q.a + 16)));
#else
    for (int i = 0; i < N; ++i)
        r.a[i] = p.a[q.a[i]];
#endif
    return r;
}

inline bool linked(int a, int b) { return a + 1 == b || b + 1 == a; }

inline int join(const Perm &p, const Perm &q, int z) {
    int k = q[z];
    return k >= 2 && !linked(p[k - 1], z) ? k : 0;
}

// At a tight budget a flip has to remove exactly one gap. Its cut
// therefore precedes one of the (at most two) neighbors of the top.
struct Moves {
    int a, b;
    Moves(const Perm &p, const Perm &q) {
        const int x = p[0];
        a = x ? join(p, q, x - 1) : 0;
        b = join(p, q, x + 1);
        if (!a) {
            a = b;
            b = 0;
        }
    }
};

struct Search {
    int n;
    uint8_t answer[2 * N];
    uint64_t remaining;
    bool limited;

    // p and q are inverse permutations, padded with fixed points.
    // Each child reduces gap + s by exactly one.
    int child(const Perm &p, const Perm &q, int k, int gap, int s, int depth) {
        const Perm &r = flips.t[k];
        Perm a = compose(p, r), b = compose(r, q);
        int result = visit(a, b, gap, s, depth + 1, k);
        if (result >= 0)
            answer[depth] = static_cast<uint8_t>(k);
        return result;
    }

    int visit(const Perm &p, const Perm &q, int gap, int s, int depth, int previous) {
        if (!gap)
            return depth;
        if (limited) {
            if (!remaining)
                return -2;
            --remaining;
        }
        Moves f(p, q);
        if (!s) {
            if (!f.a)
                return -1;
            // The inverse has the same gaps and the same distance. Switch
            // directions if that forces a single cut. Reverse the resulting
            // word to sort p. See Dual.lean for the relabeling argument.
            Moves b(q, p);
            if (!b.a)
                return -1;
            if (f.b && !b.b) {
                int result = child(q, p, b.a, gap - 1, 0, depth);
                if (result >= 0)
                    std::reverse(answer + depth, answer + result);
                return result;
            }
            int result = child(p, q, f.a, gap - 1, 0, depth);
            if (result != -1 || !f.b)
                return result;
            return child(p, q, f.b, gap - 1, 0, depth);
        }
        if (f.a && f.a != previous) {
            int v = child(p, q, f.a, gap - 1, s, depth);
            if (v != -1)
                return v;
        }
        if (f.b && f.b != previous) {
            int v = child(p, q, f.b, gap - 1, s, depth);
            if (v != -1)
                return v;
        }
        // The two moves above exhaust improvements. A neutral cut spends
        // one unit of slack and a gap-creating cut spends two. Identical
        // consecutive cuts would cancel and cannot occur in a shortest word.
        for (int k = 2; k <= n; ++k) {
            if (k == previous)
                continue;
            const int z = p[k];
            const int delta = int(linked(p[k - 1], z)) - int(linked(p[0], z));
            if (delta < 0 || delta >= s)
                continue;
            int v = child(p, q, k, gap + delta, s - 1 - delta, depth);
            if (v != -1)
                return v;
        }
        return -1;
    }
};
} // namespace

// p and out point to disjoint arrays of n and 2*n bytes.
// -2 means unfinished, -3 invalid input, -4 internal error.
// A positive limit counts expanded nonterminal nodes, across all depths.
extern "C" int exact32(const unsigned char *input, int n, unsigned char *out, uint64_t limit) {
    if (n < 0 || n > N || (n && (!input || !out)))
        return -3;
    Search a;
    a.n = n;
    a.limited = limit != 0;
    a.remaining = limit;
    Perm p = flips.t[0], q = p;
    uint64_t mask = 0;
    for (int i = 0; i < n; ++i) {
        const int x = input[i];
        if (x >= n || (mask & (uint64_t(1) << x)))
            return -3;
        mask |= uint64_t(1) << x;
        q.a[x] = static_cast<uint8_t>(i);
        p.a[i] = static_cast<uint8_t>(x);
    }
    int gaps = 0;
    for (int i = 0; i < n; ++i)
        gaps += !linked(p[i], p[i + 1]);
    for (int extra = 0; extra <= 2 * n - gaps; ++extra) {
        int result = a.visit(p, q, gaps, extra, 0, 0);
        if (result == -2)
            return result;
        if (result >= 0) {
            if (result > 2 * n)
                return -4;
            if (result)
                std::copy_n(a.answer, result, out);
            return result;
        }
    }
    return -4;
}
