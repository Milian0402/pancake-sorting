#pragma once
#include "cyclic.hpp"
#include "dozen.hpp"
#include "limits.hpp"
#include "pancakes.h"
#include "quick_index.hpp"
#include "quick_layers.hpp"
#include "quick_packed.hpp"
#include "quick_replay.hpp"

namespace pancake::quick {
inline constexpr int sparseLimit = 192;

inline int countGaps(const int *x, int n) {
    int gaps = x[n - 1] != n - 1;
    for (int j = 1; j < n; ++j)
        gaps += std::abs(x[j] - x[j - 1]) != 1;
    return gaps;
}

// Retrieve a complete shortest word from the ordinary BFS, using the
// permutation's Lehmer rank. Only call this for at most nine labels.
inline int tiny(const int *x, int n, int *out, int cap) {
    unsigned used = 0, rank = 0;
    for (int j = 0; j < n; ++j) {
        unsigned a = x[j], bit = 1U << a;
        rank = rank * (n - j) + a - __builtin_popcount(used & (bit - 1));
        used |= bit;
    }
    unsigned code = tables::words[n][rank];
    int m = 0;
    while (code) {
        if (m == cap)
            return -1;
        out[m++] = 1 + code % 9;
        code /= 9;
    }
    return m;
}
// Jointly place the up to three labels above 8. The routes give the
// resulting order of the remaining nine, so we can test the budget
// without executing or undoing any flips on the input.
inline int place(const int *x, int n, int *out, int cap) {
    int pos[3] = {12, 12, 12};
    for (int j = 0; j < n; ++j)
        if (x[j] >= 9)
            pos[x[j] - 9] = j;
    int key = pos[0] + 13 * pos[1] + 169 * pos[2];
    for (uint64_t row : tables::placement[key]) {
        if (!row)
            break;
        unsigned rank = 0, used = 0;
        for (int j = 0; j < 9; ++j) {
            unsigned digit = x[(row >> (28 + 4 * j)) & 15], bit = 1U << digit;
            rank = rank * (9 - j) + digit - __builtin_popcount(used & (bit - 1));
            used |= bit;
        }
        unsigned word = unsigned(row & 0xfffffff), tail = tables::words[9][rank];
        int len = word ? (35 - __builtin_clz(word)) / 4 : 0;
        // A nonempty word with d base-nine digits is less than 9^d.
        constexpr unsigned powers[] = {1,     9,      81,      729,      6561,
                                       59049, 531441, 4782969, 43046721, 387420489};
        int left = cap - len;
        if (left < 0 || (left < 10 && tail >= powers[left]))
            continue;
        int k = 0;
        for (; word; word >>= 4)
            out[k++] = word & 15;
        for (; tail; tail /= 9)
            out[k++] = 1 + tail % 9;
        return k;
    }
    return -1;
}

inline int opposite(const int *x, int n, int *out, int cap) {
    int inv[12];
    for (int j = 0; j < n; ++j)
        inv[x[j]] = j;
    int k = place(inv, n, out, cap);
    if (k >= 0)
        std::reverse(out, out + k);
    return k;
}

// Above twelve each maximum takes at most two moves. For m<=23 those
// moves plus the certified fourteen for twelve fit the global budget.
inline int ending(const int *x, int n, int *out, int limit) {
    int a[23], used = 0;
    std::copy_n(x, n, a);
    while (n > 12) {
        int j = int(std::find(a, a + n, n - 1) - a) + 1;
        if (j != n) {
            if (used + 2 > limit)
                return -1;
            if (j > 1) {
                out[used++] = j;
                std::reverse(a, a + j);
            }
            out[used++] = n;
            std::reverse(a, a + n);
        }
        --n;
    }
    int cap = limit - used;
    int k = place(a, n, out + used, cap);
    if (k < 0)
        k = opposite(a, n, out + used, cap);
    if (k < 0 && n > 10 && cap >= 2) {
        int j = int(std::find(a, a + n, n - 1) - a) + 1;
        int d = (j != n) + (j != n && j > 1);
        int b[12];
        // Reverse the suffix, then keep the prefix before the maximum.
        // This is the order left by moving that maximum to the bottom.
        std::reverse_copy(a + j, a + n, b);
        std::copy_n(a, j - 1, b + (n - j));
        int tail = opposite(b, n - 1, out + used + d, cap - d);
        if (tail >= 0) {
            if (d)
                out[used + d - 1] = n;
            if (d == 2)
                out[used] = j;
            k = tail + d;
        }
    }
    if (k < 0) {
        int g = countGaps(a, n);
        k = tables::bounded(a, n, out + used, std::min(cap, n + 2), g, 0);
    }
    return k < 0 ? -1 : used + k;
}

// Add a fixed plate labelled n. A run is a maximal interval of consecutive
// values, including the plate in the bottom run. A left endpoint permits
// a direct merge. An exposed right endpoint can be joined in two turns,
// or in three if the other end of the top run is zero. No turn splits a
// run. Each iteration removes one gap, including the contact at the plate.
struct Target {
    int value;
    int pos;
    bool left;
};
enum Action { direct, frontPair, backPair, zeroEnd };

template <class Base> struct ArrayView : Base {
    using Base::Base;
    using Base::n;
    using Base::p;
    int first() const { return p[0]; }
    int direction() const { return p[1] - p[0]; }
    int last(int x, int dir) const {
        int i = 2;
        while (i < n && p[i] == x + i * dir)
            ++i;
        return x + (i - 1) * dir;
    }
    int rankOf(Target z) const { return z.pos; }
    Target target(int y) const {
        int k = this->pos(y);
        return {y, k, std::abs(p[k - 1] - y) != 1};
    }
    void apply(int x, int q, Target z, Action a, int *out) {
        auto turn = [&](int k) {
            *out++ = k;
            this->flip(k);
        };
        if (a == direct) {
            turn(z.pos);
            return;
        }
        int t = std::abs(x - q) + 1;
        if (a == frontPair || a == zeroEnd)
            turn(t);
        if (a == frontPair)
            turn(z.pos);
        else {
            turn(z.pos + 1);
            turn(z.pos + 1 - t);
        }
    }
};

using Dense = ArrayView<WordArray>;

// For medium stacks store the label opposite each endpoint. Updating the
// two survivors of a join suffices. For the largest stacks, locating the
// ends on demand avoids random writes to a large additional table. If
// those walks start repeating, build the table once from the current order.
template <class Seq, bool lazy = false> struct IndexedT {
    Seq seq;
    std::unique_ptr<int[]> mate;
    int allowance;
    void record(int &a, int b, int c) {
        if (std::abs(b - c) != 1) {
            mate[a] = b;
            mate[b] = a;
            a = c;
        }
    }
    IndexedT(const int *x, int n) : seq(x, n), allowance(4 * n) {
        if constexpr (!lazy) {
            mate.reset(new int[n + 1]);
            int a = x[0];
            for (int j = 1; j <= n; ++j)
                record(a, x[j - 1], j == n ? n : x[j]);
            mate[a] = n;
            mate[n] = a;
        }
    }
    int first() const { return seq.top(); }
    int direction() const {
        int x = first();
        if constexpr (lazy)
            if (!mate)
                return seq.label(1) - x;
        return (mate[x] > x) - (mate[x] < x);
    }
    int last(int x, int d) {
        if constexpr (lazy) {
            if (!mate) {
                if (allowance > 0) {
                    int q = x + d;
                    while (seq.back(q) == q + d)
                        q += d;
                    allowance -= std::abs(q - x);
                    return q;
                }
                int n = seq.n;
                mate.reset(new int[n + 1]);
                int a = x;
                for (int b = x; b != n;) {
                    int c = seq.back(b);
                    record(a, b, c);
                    b = c;
                }
                mate[a] = n;
                mate[n] = a;
            }
        }
        return mate[x];
    }
    int rankOf(Target z) const { return seq.locate(z.value); }
    Target target(int y) const { return {y, 0, std::abs(seq.front(y) - y) != 1}; }
    void apply(int x, int q, Target z, Action a, int *out) {
        if (a == frontPair || a == zeroEnd)
            *out++ = seq.through(q);
        if (a == direct || a == frontPair)
            *out = seq.prior(z.value);
        else {
            *out++ = seq.through(z.value);
            *out = seq.prior(a == zeroEnd ? x : q);
        }
        if constexpr (lazy)
            if (!mate)
                return;
        int left = mate[a == direct || a == zeroEnd ? x : q], right = mate[z.value];
        mate[left] = right;
        mate[right] = left;
    }
};

using Indexed = IndexedT<Pieces>;

// Store each run as two adjacent endpoints, even for a singleton. Reversing
// a range of these entries reverses both the run order and each orientation.
// A merge consumes two slots at the front. The final run contains the plate.
inline constexpr int packedRunLimit = 1536;
template <class T, int Limit> struct Runs {
    alignas(32) T storage[2 * (Limit + 1) + 32];
    T *p = storage;
    int count = 0;
    Runs(const int *x, int n) {
        p[0] = T(x[0]);
        for (int i = 1; i <= n; ++i) {
            int b = x[i - 1], c = i == n ? n : x[i];
            if (std::abs(b - c) != 1) {
                p[2 * count + 1] = T(b);
                p[2 * ++count] = T(c);
            }
        }
        p[2 * count + 1] = T(n);
        ++count;
        if constexpr (sizeof(T) == 2)
            std::fill_n(p + 2 * count, 32, UINT16_MAX);
    }
    int first() const { return p[0]; }
    int direction() const { return (p[1] > p[0]) - (p[1] < p[0]); }
    int last(int, int) const { return p[1]; }
    Target target(int y) const {
        int j = 2;
        if constexpr (sizeof(T) == 2) {
            // Search both ends together. Equal copies of a singleton
            // occupy an aligned pair in the same eight-lane group.
            j = lookup(p, (2 * count + 31) & ~31, y) & ~1;
        } else {
            while (p[j] != y && p[j + 1] != y)
                j += 2;
        }
        return {y, j, p[j] == y};
    }
    void apply(int x, int, Target z, Action a, int *out) {
        int j = z.pos, t = std::abs(p[1] - p[0]) + 1, k = j / 2;
        // The physical cut is the sum of the run lengths before z.
        for (int i = 0; i < j; i += 2)
            k += std::abs(p[i + 1] - p[i]);
        if (a == frontPair || a == zeroEnd)
            *out++ = t;
        if (a == direct || a == frontPair) {
            *out = k;
            if constexpr (sizeof(T) == 2)
                reverse(p + 2, j - 2);
            else
                std::reverse(p + 2, p + j);
            p[j] = a == direct ? p[1] : T(x);
        } else {
            k += std::abs(p[j + 1] - p[j]) + 1;
            *out++ = k;
            *out = k - t;
            p[j + 1] = a == zeroEnd ? p[1] : T(x);
        }
        p += 2;
        --count;
    }
};
using Sparse = Runs<int, sparseLimit>;
using PackedRuns = Runs<uint16_t, packedRunLimit>;

template <bool nearest = false, class View>
int joins(View &s, int gaps, int *out, int limit, bool plus = true) {
    int used = 0, spare = limit - gaps;
    if (spare < 0)
        return -1;
    for (; gaps; --gaps) {
        int x = s.first(), d = s.direction(), q = x;
        Target z{};
        Action a = direct;
        if (std::abs(d) != 1) {
            if constexpr (nearest) {
                // Both targets cost one flip if exposed and two otherwise.
                // For equal costs the closer target uses shorter prefixes.
                z = s.target(x + 1);
                if (x) {
                    Target lower = s.target(x - 1);
                    if (lower.left != z.left ? lower.left : s.rankOf(lower) < s.rankOf(z))
                        z = lower;
                }
            } else {
                z = s.target(x + (plus || x == 0 ? 1 : -1));
                if (!z.left && x)
                    z = s.target(2 * x - z.value);
            }
            if (!z.left)
                a = backPair;
        } else {
            if (x - d >= 0)
                z = s.target(x - d);
            if (!z.left) {
                q = s.last(x, d);
                if (q + d < 0)
                    a = zeroEnd;
                else {
                    z = s.target(q + d);
                    a = z.left ? frontPair : backPair;
                }
            }
        }
        int cost = a == direct ? 1 : (a == zeroEnd ? 3 : 2);
        spare -= cost - 1;
        if (spare < 0)
            return -1;
        s.apply(x, q, z, a, out + used);
        used += cost;
    }
    return used;
}

// Prefer the larger neighbor. If its rank exceeds one, the only
// label that can obstruct the cut from above is x+2. The analogous
// test for the smaller neighbor uses x-2. With no direct cut the same
// two- and three-turn joins as above apply.
template <class V, bool inv> int frontJoin(V &s, int gaps, int *out, int limit) {
    const auto *p = s.p;
    int m = 0, spare = limit - gaps;
    if (spare < 0)
        return -1;
    auto go = [&](int k) {
        out[m++] = k;
        s.flip(k);
    };
    for (; gaps > 0; --gaps) {
        int x = p[0], v = p[1], k = 0;
        if constexpr (inv) {
            k = s.pos(x + 1);
            if (k > 1 && s.pos(x + 2) != k - 1) {
                go(k);
                continue;
            }
            if (x) {
                int j = s.pos(x - 1);
                if (j > 1 && s.pos(x - 2) != j - 1) {
                    go(j);
                    continue;
                }
                if (k == 1 || j != 1)
                    k = j;
            }
        } else {
            if (v != x + 1) {
                k = s.pos(x + 1);
                if (p[k - 1] != x + 2) {
                    go(k);
                    continue;
                }
            }
            if (x && v != x - 1) {
                k = s.pos(x - 1);
                if (p[k - 1] != x - 2) {
                    go(k);
                    continue;
                }
            }
        }
        if (--spare < 0)
            return -1;
        int d = v - x;
        if (std::abs(d) != 1) {
            go(k + 1);
            go(k);
        } else {
            int t = 2;
            while (t < s.n && p[t] == x + t * d)
                ++t;
            int z = x + t * d;
            if (z < 0) {
                if (--spare < 0)
                    return -1;
                go(t);
                go(k + 1);
                go(k + 1 - t);
            } else {
                int u = s.pos(z);
                if (p[u - 1] != z + d) {
                    go(t);
                    go(u);
                } else {
                    go(u + 1);
                    go(u + 1 - t);
                }
            }
        }
    }
    return m;
}

template <class A> int inverseArray(const int *x, int n, int gaps, int *out, int limit) {
    A a(x, n);
    return frontJoin<A, true>(a, gaps, out, limit);
}
inline int candidate(const int *p, int n, int gaps, int *out, int limit, int &how, bool plus) {
    if (n > 256 && n < UINT16_MAX && gaps <= packedRunLimit && 5 * gaps <= 3 * n) {
        how = QUICK_RUNS;
        PackedRuns s(p, n);
        return joins(s, gaps, out, limit, plus);
    }
    if (gaps <= sparseLimit && gaps * 8 < n) {
        how = QUICK_RUNS;
        Sparse s(p, n);
        return joins(s, gaps, out, limit, plus);
    }
    if (n <= denseLimit) {
        how = QUICK_ARRAY;
        if (plus) {
            if (n <= 32)
                return inverseArray<ByteInverse<32>>(p, n, gaps, out, limit);
            if (n <= 64)
                return inverseArray<ByteInverse<64>>(p, n, gaps, out, limit);
            if (n <= 128)
                return inverseArray<ByteInverse<128>>(p, n, gaps, out, limit);
            if (n <= 255)
                return inverseArray<ByteInverse<256>>(p, n, gaps, out, limit);
            if (n <= 256)
                return inverseArray<WordInv<256>>(p, n, gaps, out, limit);
            WordArray s(p, n);
            return frontJoin<WordArray, false>(s, gaps, out, limit);
        }
        Dense s(p, n);
        return joins(s, gaps, out, limit, false);
    }
    how = QUICK_INDEX;
    if (n >= 131072) {
        IndexedT<Layers, true> s(p, n);
        return joins(s, gaps, out, limit, plus);
    }
    Indexed s(p, n);
    return joins(s, gaps, out, limit, plus);
}

// The high half-stride is a weave of two rows L,R of length h. In each
// half the source row alternates, starting with L and then with R. Cut
// both rows after an even a. If the four woven pieces are U,V,W,Z,
// the setup moves W next to U. Sort U,W recursively and turn over the
// whole stack. Reversing the other two pieces exchanges the parity of
// each position, so they form the same weave on two reversed rows.
// The last four flips splice the two solutions into L followed by R.
//
// Each leaf uses size + 1 flips, each internal node nine. All leaves
// have at least 128 labels. With L leaves the length is n + 10*L - 9.
// Each level moves O(n) labels, versus quadratic work for the exact word.
inline int splitHigh(int n, int *out) {
    const int h = n / 2;
    if (n <= 256)
        return halfStride(n, h + 1, out);
    const int a = (h / 2) & ~1, b = h - a;
    int k = 0;
    for (int cut : {a, h, h + a, 2 * a})
        out[k++] = cut;
    k += splitHigh(2 * a, out + k);
    out[k++] = n;
    k += splitHigh(2 * b, out + k);
    for (int cut : {b, n - a, h, n})
        out[k++] = cut;
    return k;
}

// Match an exact or shifted half-stride. Seven disjoint pairs guarantee
// an intact pair after any three swaps. A more damaged input can still
// use the route if a sampled pair identifies the pattern and repair fits.
inline int stride(const int *p, int n, int *out, int limit, int &how, bool array = false) {
    if (limit < n + 1)
        return -1;
    int pairs = n >= 24 ? 7 : 1;
    for (int probe = 0; probe < pairs; ++probe) {
        int j = 2 * (probe * (n / 2) / pairs);
        int d = p[j + 1] - p[j];
        if (std::abs(std::abs(d) - n / 2) != 1)
            continue;
        if (d < 0)
            d += n;
        // j is even, so j*d is congruent to either j or -j.
        int offset = (p[j] + n + (d > n / 2 ? -j : j)) % n;
        int budget = limit - n - 1 - (offset ? 3 : 0);
        if (budget < 0)
            continue;
        // Avoid spending most of the available slack on a long repair.
        // Each swap fixes at most two labels and reserves at most six cuts.
        budget = std::min(budget, std::max(18, n / 5));
        int maxBad = pairs == 1 ? 0 : 2 * (budget / 6);
        int bad = 0;
        for (int i = 0, x = offset; i < n; ++i) {
            if (p[i] != x && ++bad > maxBad)
                break;
            x += d;
            if (x >= n)
                x -= n;
        }
        if (bad > maxBad)
            continue;
        int k = 0;
        auto flip = [&](int length) {
            if (length > 1)
                out[k++] = length;
        };
        // Reverse [lo,hi) using prefix reversals. Reversing the interior
        // once more swaps just the endpoints. No changes to the input.
        auto reverseRange = [&](int lo, int hi) {
            if (hi - lo < 2)
                return;
            if (lo)
                flip(hi);
            flip(hi - lo);
            if (lo)
                flip(hi);
        };
        if (bad) {
            // d^2 = 1 (mod n) when n is a multiple of four. Each original
            // label p[a] belongs at b = (p[a] - offset) * d (mod n).
            // Following one cycle from its smallest index i, swap i with
            // each later index in turn. This fixes a new position per swap.
            std::vector<unsigned char> seen(n);
            bool fits = true;
            for (int i = 0, x = offset; i < n && fits; ++i) {
                if (p[i] != x && !seen[i]) {
                    for (int a = i;;) {
                        seen[a] = 1;
                        int b = int((int64_t(p[a]) + n - offset) * d % n);
                        if (b == i)
                            break;
                        if (budget - k < 6) {
                            fits = false;
                            break;
                        }
                        reverseRange(i, b + 1);
                        reverseRange(i + 1, b);
                        a = b;
                    }
                }
                x += d;
                if (x >= n)
                    x -= n;
            }
            if (!fits)
                continue;
        }
        if (array && n > 256 && limit - k >= n + 10 * (n / 128) + 3) {
            how = QUICK_SPLIT;
            k += splitHigh(n, out + k);
            if (d < n / 2) {
                // Low step = -high step mod n. The positive plan yields
                // offset, offset-1, ... . Omit the final full reversal to
                // get offset+1, offset+2, ... before correcting the shift.
                --k;
                offset = (offset + 1) % n;
            }
        } else {
            how = bad ? QUICK_REPAIR : offset ? QUICK_RUNS : EXACT_STRIDE;
            k += halfStride(n, d, out + k);
        }
        if (offset) {
            flip(n - offset);
            flip(n);
            flip(offset);
        }
        return k;
    }
    return -1;
}

inline int propose(const int *p, int n, int *out, int limit, int &how, int m = -1,
                   bool array = false) {
    if (m < 0)
        m = activePrefix(p, n);
    if (!m) {
        how = ALREADY_SORTED;
        return 0;
    }
    if (m <= 9) {
        how = EXACT_PREFIX;
        return tiny(p, m, out, limit);
    }
    // Probe nearby prefix sizes. With up to six errors a trailing stretch
    // of at most thirteen half-stride labels can look sorted.
    for (int size = (m + 3) / 4 * 4; size <= n && size <= m + 13; size += 4) {
        int k = stride(p, size, out, limit, how, array);
        if (k >= 0)
            return k;
    }
    int gaps = countGaps(p, m);
    if (gaps == 1) {
        how = QUICK_RUNS;
        out[0] = m;
        return 1;
    }
    // Two runs whose outer ends meet are a rotation or a reflected
    // rotation. The following cuts omit reversals of length one.
    if (gaps == 2 && std::abs(p[0] - p[m - 1]) == 1) {
        how = QUICK_RUNS;
        int k = 0;
        if (p[0] < p[m - 1])
            out[k++] = m;
        int split = std::max(p[0], p[m - 1]);
        if (m - split > 1)
            out[k++] = m - split;
        out[k++] = m;
        if (split > 1)
            out[k++] = split;
        return k;
    }
    if (m <= 13 && gaps > m / 2) {
        how = QUICK_PEEL;
        return ending(p, m, out, limit);
    }
    // If more than three quarters of contacts are gaps, at least
    // half of the runs are singletons. Above the dense threshold the
    // shorter reversals can repay the extra rank queries on arrays.
    if (array && m > denseLimit && 4 * gaps > 3 * m) {
        how = QUICK_NEAR;
        int local;
        if (m < 131072) {
            Indexed s(p, m);
            local = joins<true>(s, gaps, out, limit);
        } else {
            IndexedT<Layers, true> s(p, m);
            local = joins<true>(s, gaps, out, limit);
        }
        if (local >= 0)
            return local;
    }
    int k = candidate(p, m, gaps, out, limit, how, true);
    if (k >= 0)
        return k;
    k = candidate(p, m, gaps, out, limit, how, false);
    how = QUICK_RETRY;
    if (k >= 0)
        return k;
    if (m <= 23)
        return ending(p, m, out, limit);
    // A solution of the inverse is a solution of p in reverse order.
    std::vector<int> inv(m);
    for (int i = 0; i < m; ++i)
        inv[p[i]] = i;
    int invGaps = countGaps(inv.data(), m);
    k = candidate(inv.data(), m, invGaps, out, limit, how, true);
    if (k < 0)
        k = candidate(inv.data(), m, invGaps, out, limit, how, false);
    how = QUICK_RETRY;
    if (k >= 0)
        std::reverse(out, out + k);
    return k;
}

} // namespace pancake::quick
