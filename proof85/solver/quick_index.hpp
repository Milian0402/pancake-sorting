#pragma once
#include <algorithm>
#include <memory>
#include <cmath>
#include <cstdint>
#include <stdexcept>
namespace pancake::quick {
// A permutation of signed nonempty contiguous slices of p. All calls to
// prior() and through() take a label, so the physical slot and slice are known.
// rank[id] encodes the logical position of slice.lo, complemented when
// the slice currently runs backwards. rank[id]+i-lo unfolds slot i.
// Only three exterior links change per flip. Split only the cut slice.
class Pieces {
    struct Info {
        int lo, hi, left, right;
    };
    int bound, count, head;
    std::unique_ptr<int[]> mem;
    int *p, *tmp, *inv, *owner, *rank;
    std::unique_ptr<Info[]> chunk;

    static int decode(int v) { return v < 0 ? ~v : v; }
    void reset() {
        for (int i = 0; i <= n; ++i)
            inv[p[i]] = i;
        // Bound each split's owner updates by starting with O(sqrt(n))
        // equal-sized slices. Keep most of the slots available for cuts.
        int pieces = std::max(1, bound / 16);
        int width = (n + pieces) / pieces;
        count = head = 0;
        for (int i = 0; i <= n; i += width) {
            int end = std::min(n + 1, i + width);
            chunk[count] = {i, end, i - 1, end <= n ? end : -1};
            rank[count] = i;
            std::fill(owner + i, owner + end, count++);
        }
    }
    void rebuild() {
        for (int i = 0; i < count; ++i) {
            auto t = chunk[i];
            int v = rank[i];
            if (v < 0)
                std::reverse_copy(p + t.lo, p + t.hi, tmp + (~v - (t.hi - t.lo - 1)));
            else
                std::copy(p + t.lo, p + t.hi, tmp + v);
        }
        std::swap(p, tmp);
        reset();
    }
    int before(int v, int i) const {
        auto &c = chunk[i];
        if (rank[i] >= 0)
            return v == c.lo ? c.left : v - 1;
        return v + 1 == c.hi ? c.right : v + 1;
    }
    int after(int v, int i) const {
        auto &c = chunk[i];
        if (rank[i] >= 0)
            return v + 1 == c.hi ? c.right : v + 1;
        return v == c.lo ? c.left : v - 1;
    }
    void divide(int i, int mid) {
        auto t = chunk[i];
        int j = count++;
        int a = i, b = j;
        int len = mid - t.lo;
        if (len < t.hi - mid) {
            a = j;
            b = i;
            std::fill_n(owner + t.lo, len, j);
        } else
            std::fill(owner + mid, owner + t.hi, j);
        int v = rank[i];
        chunk[a] = {t.lo, mid, t.left, mid};
        chunk[b] = {mid, t.hi, mid - 1, t.right};
        rank[a] = v;
        rank[b] = v + len;
    }
    static void update(int *p, int m, int k) {
        for (int i = 0; i < m; ++i) {
            int x = p[i];
            int y = x < 0 ? x + k : x - k;
            p[i] = unsigned(x + k) < unsigned(2 * k) ? y : x;
        }
    }
    void turn(int v, int k) {
        int i = owner[v];
        auto t = chunk[i];
        bool f = rank[i] >= 0;
        int u = before(v, i);
        if (f ? v != t.lo : v + 1 != t.hi)
            divide(i, v + !f);
        int a = owner[head], b = owner[v], c = owner[u];
        (rank[a] < 0 ? chunk[a].right : chunk[a].left) = v;
        (rank[b] < 0 ? chunk[b].right : chunk[b].left) = head;
        (rank[c] < 0 ? chunk[c].left : chunk[c].right) = -1;
        head = u;
        update(rank, count, k);
        if (count == bound)
            rebuild();
    }

  public:
    int n;
    explicit Pieces(const int *x, int size, int limit = 0)
        : bound(limit ? limit : std::max(32, int(3 * std::sqrt(size)))),
          mem(new int[4 * (size + 1) + bound]), p(mem.get()), tmp(p + size + 1),
          inv(tmp + size + 1), owner(inv + size + 1), rank(owner + size + 1),
          chunk(new Info[bound]), n(size) {
        std::copy_n(x, n, p);
        p[n] = n;
        reset();
    }
    int top() const { return p[head]; }
    // General rank access scans slice headers. Most operations already know
    // the label they need and use the inverse index directly.
    int label(int k) const {
        if (!k)
            return top();
        if (k == 1)
            return p[after(head, owner[head])];
        for (int i = 0; i < count; ++i) {
            int v = rank[i], off = (v < 0 ? ~k : k) - v;
            if (unsigned(off) < unsigned(chunk[i].hi - chunk[i].lo))
                return p[chunk[i].lo + off];
        }
        throw std::logic_error("Unknown rank");
    }
    void flip(int k) {
        if (k > 1)
            prior(label(k));
    }
    int front(int x) const {
        int v = inv[x];
        return p[before(v, owner[v])];
    }
    int back(int x) const {
        int v = inv[x];
        return p[after(v, owner[v])];
    }
    int locate(int x) const {
        int v = inv[x], i = owner[v];
        return decode(rank[i] + v - chunk[i].lo);
    }
    int prior(int x) {
        int v = inv[x], i = owner[v];
        int k = decode(rank[i] + v - chunk[i].lo);
        turn(v, k);
        return k;
    }
    int through(int x) {
        int u = inv[x], i = owner[u];
        int k = decode(rank[i] + u - chunk[i].lo) + 1;
        turn(after(u, i), k);
        return k;
    }
};
} // namespace pancake::quick
