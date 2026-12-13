#pragma once
#include <algorithm>
#include <memory>
#include <cstdlib>
namespace pancake::quick {
// Replay very long words by composing interval permutations. Each prefix
// reversal introduces at most one new breakpoint. To compose the first
// and second halves, merge the two partitions of the intermediate stack.
// This takes linear time per level and avoids replaying a large prefix
// one pancake at a time.
// List of input intervals and a second list of output intervals. Signed
// length records orientation, index points into the opposite list.
class Composer {
    struct Item {
        int len, idx;
    };
    struct Mapping {
        Item *in, *out;
        int count;
    };
    int n;
    std::unique_ptr<Item[]> mem;
    Item *middle;
    // In a consumed child, idx becomes the first refining interval and
    // len the exclusive stop. Record a descending range for a reversal.
    static void mark(Item &t, int a, int b, bool rev) {
        t.idx = rev ? b - 1 : a;
        t.len = rev ? a - 1 : b;
    }
    static int merge(Mapping a, Mapping b, Item *X, Item *Z, Item *M) {
        int i = 0, j = 0, m = 0;
        int sa = 0, sb = 0;
        Item p = a.out[0], q = b.in[0];
        int u = std::abs(p.len), v = std::abs(q.len);
        for (;;) {
            int d = std::min(u, v);
            M[m++].len = (p.len ^ q.len) < 0 ? -d : d;
            u -= d;
            v -= d;
            if (!u) {
                mark(a.in[p.idx], sa, m, p.len < 0);
                sa = m;
                if (++i != a.count) {
                    p = a.out[i];
                    u = std::abs(p.len);
                }
            }
            if (!v) {
                mark(b.out[q.idx], sb, m, q.len < 0);
                sb = m;
                if (++j == b.count)
                    break;
                q = b.in[j];
                v = std::abs(q.len);
            }
        }
        // Give every intersection its position in original order, then
        // enumerate in final order to fill both halves of the inverse map.
        int xc = 0, zc = 0;
        for (int t = 0; t < a.count; ++t) {
            auto e = a.in[t];
            int dir = e.idx < e.len ? 1 : -1;
            for (int z = e.idx; z != e.len; z += dir)
                M[z].idx = xc++;
        }
        for (int t = 0; t < b.count; ++t) {
            auto e = b.out[t];
            int dir = e.idx < e.len ? 1 : -1;
            for (int z = e.idx; z != e.len; z += dir) {
                auto r = M[z];
                X[r.idx] = {r.len, zc};
                Z[zc++] = r;
            }
        }
        return m;
    }
    Mapping join(const int *w, int k, Item *x, Item *z, Item *a, Item *b) {
        if (k == 1) {
            x[0] = z[0] = {-w[0], 0};
            x[1] = z[1] = {n - w[0], 1};
            return {x, z, 1 + (n != w[0])};
        }
        int h = k / 2;
        auto left = join(w, h, a, b, x, z);
        auto right = join(w + h, k - h, a + h + 1, b + h + 1, x + h + 1, z + h + 1);
        return {x, z, merge(left, right, x, z, middle)};
    }

  public:
    bool replay(const int *p, int size, const int *word, int k) {
        n = size;
        // Limit the scratch space to 1/16 of a full composition. At a
        // right child, one extra slot separates its siblings. A positive
        // int-sized word has at most 31 levels. k is bounded by cap(n).
        int batch = (std::max(k, n) + 15) / 16;
        int h = std::min(batch, k) + 32;
        mem.reset(new Item[5 * h]);
        auto x = mem.get();
        middle = x + 4 * h;
        std::unique_ptr<int[]> temp(new int[2 * n]);
        int *dest = temp.get();
        int pos = 0;
        while (k > 0) {
            int m = std::min(batch, k);
            auto r = join(word, m, x, x + h, x + 2 * h, x + 3 * h);
            int start = 0;
            for (int j = 0; j < r.count; ++j) {
                auto t = r.in[j];
                r.out[t.idx].idx = start;
                start += std::abs(t.len);
            }
            pos = 0;
            for (int j = 0; j < r.count; ++j) {
                auto t = r.out[j];
                if (t.len < 0)
                    std::reverse_copy(p + t.idx, p + t.idx - t.len, dest + pos);
                else
                    std::copy_n(p + t.idx, t.len, dest + pos);
                pos += std::abs(t.len);
            }
            k -= m;
            word += m;
            p = dest;
            dest = temp.get() + (p == temp.get() ? n : 0);
        }
        for (int i = 0; i < n; ++i)
            if (p[i] != i)
                return false;
        return pos == n;
    }
};
} // namespace pancake::quick
