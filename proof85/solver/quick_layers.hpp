#pragma once
#include <algorithm>
#include <memory>
#include <cmath>
#include <stdexcept>
#include <cstdint>
namespace pancake::quick {
// A two-level version of Pieces. Leaf intervals refer to physical slots,
// group intervals to the order at the start of the current group batch.
// off maps a leaf's low slot into that order. rank maps the first position
// of a group into current order. Both use a complemented index on reversal.
// Only group ranks need a vector pass after each flip. Rebuilding groups
// scans contiguous leaf records without changing the label-to-slot table.
class Layers {
    struct Leaf {
        int lo, hi, left, right, g, off;
    };
    struct Group {
        int lo, hi, first;
    };
    std::unique_ptr<int[]> mem;
    int *p, *tmp, *inv, *rank;
    std::unique_ptr<uint16_t[]> owner;
    std::unique_ptr<Leaf[]> L;
    std::unique_ptr<Group[]> G;
    int nLeaf, nGroup, head;
    int decode(int v) const { return v < 0 ? ~v : v; }
    int base(int i) const {
        auto &a = L[i];
        int u = rank[a.g] - G[a.g].lo;
        return a.off >= 0 ? u + a.off : a.off - u;
    }
    // Nonnegative endpoints refer to the low end of a leaf, ~i to the high end.
    static constexpr int stop = 0x7fffffff;
    int slot(int e) const { return e < 0 ? L[~e].hi - 1 : L[e].lo; }
    int &link(int e) { return e < 0 ? L[~e].right : L[e].left; }
    void reset() {
        for (int i = 0; i <= n; ++i)
            inv[p[i]] = i;
        nLeaf = nGroup = 0;
        head = 0;
        int slice = std::max(1, (n + 1 + leafBound / 12 - 1) / (leafBound / 12));
        for (int i = 0; i <= n; i += slice) {
            int end = std::min(n + 1, i + slice);
            L[nLeaf] = {i, end, i ? ~(nLeaf - 1) : stop, end <= n ? nLeaf + 1 : stop, 0, 0};
            std::fill(owner.get() + i, owner.get() + end, nLeaf++);
        }
        regroup();
    }
    void regroup() {
        // Freeze the current rank of every low physical slot. On the first
        // pass ranks already coincide with slots and the group table is empty.
        if (nGroup) {
            for (int i = 0; i < nLeaf; ++i)
                L[i].off = base(i);
        } else {
            for (int i = 0; i < nLeaf; ++i)
                L[i].off = L[i].lo;
        }
        // Bucket by the first rank of each leaf. A bucket is at least as
        // wide as every leaf, so only the last bucket can have no start.
        int width = std::max((n + groupBound / 12) / (groupBound / 12),
                             (n + leafBound / 12) / (leafBound / 12));
        int bits = width <= 1 ? 0 : 32 - __builtin_clz(unsigned(width - 1));
        nGroup = (n >> bits) + 1;
        for (int j = 0; j < nGroup; ++j)
            G[j].lo = n + 1;
        for (int i = 0; i < nLeaf; ++i) {
            auto &a = L[i];
            int pos = a.off < 0 ? ~a.off - (a.hi - a.lo - 1) : a.off;
            a.g = pos >> bits;
            auto &g = G[a.g];
            if (pos < g.lo) {
                g.lo = pos;
                g.first = a.off < 0 ? a.hi - 1 : a.lo;
            }
        }
        if (G[nGroup - 1].lo == n + 1)
            --nGroup;
        for (int j = 0; j < nGroup; ++j) {
            rank[j] = G[j].lo;
            G[j].hi = j + 1 < nGroup ? G[j + 1].lo : n + 1;
        }
    }
    void rebuild() {
        for (int i = 0; i < nLeaf; ++i) {
            auto a = L[i];
            int v = base(i);
            if (v < 0)
                std::reverse_copy(p + a.lo, p + a.hi, tmp + (~v - (a.hi - a.lo - 1)));
            else
                std::copy(p + a.lo, p + a.hi, tmp + v);
        }
        std::swap(p, tmp);
        reset();
    }
    int before(int v, int i) const {
        auto &a = L[i];
        if (base(i) >= 0)
            return v == a.lo ? slot(a.left) : v - 1;
        return v + 1 == a.hi ? slot(a.right) : v + 1;
    }
    int after(int v, int i) const {
        auto &a = L[i];
        if (base(i) >= 0)
            return v + 1 == a.hi ? slot(a.right) : v + 1;
        return v == a.lo ? slot(a.left) : v - 1;
    }
    // Split at the newly exposed cut and keep both pieces in the old
    // coordinates. The shorter side gets a new group number, so a leaf
    // relabelled here belongs to a group at most half the former size.
    void splitGroup(int e, int g, int k) {
        auto [lo, hi, first] = G[g];
        int r = rank[g];
        bool f = r >= 0;
        int mid = lo + (f ? k - r : (~r) + 1 - k);
        if (mid <= lo || mid >= hi)
            return;
        int h = nGroup++;
        bool left = mid - lo < hi - mid;
        int a = left ? h : g, b = left ? g : h;
        G[a] = {lo, mid, first};
        G[b] = {mid, hi, slot(f ? e : link(e))};
        rank[a] = r;
        rank[b] = r + mid - lo;
        int u = left == f ? link(e) : e;
        while (u != stop) {
            auto &t = L[decode(u)];
            if (t.g != g)
                break;
            t.g = h;
            u = u < 0 ? t.left : t.right;
        }
    }
    int divide(int i, int mid, bool f) {
        auto t = L[i];
        int j = nLeaf++;
        int len = mid - t.lo;
        int a = i, b = j;
        if (len < t.hi - mid) {
            a = j;
            b = i;
            std::fill_n(owner.get() + t.lo, len, j);
        } else
            std::fill(owner.get() + mid, owner.get() + t.hi, j);
        L[a] = {t.lo, mid, t.left, b, t.g, t.off};
        L[b] = {mid, t.hi, ~a, t.right, t.g, t.off + len};
        if (a != i) {
            if (t.left != stop)
                link(t.left) = a;
            else if (head == i)
                head = a;
        } else {
            if (t.right != stop)
                link(t.right) = ~b;
            else if (head == ~i)
                head = ~b;
        }
        return f ? b : ~a;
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
        auto t = L[i];
        int r = base(i);
        bool f = r >= 0;
        int e = f ? i : ~i;
        if (f ? v != t.lo : v + 1 != t.hi)
            e = divide(i, v + !f, f);
        splitGroup(e, t.g, k);
        int prev = link(e);
        link(head) = e;
        link(e) = head;
        link(prev) = stop;
        head = prev;
        update(rank, nGroup, k);
        if (nLeaf == leafBound)
            rebuild();
        else if (nGroup >= groupBound)
            regroup();
    }

  public:
    int n, leafBound, groupBound;
    explicit Layers(const int *x, int size, int limit = 0, int bound = 0) : n(size) {
        const double root = std::cbrt(double(size));
        const int leaves = std::max(48, int(root * root));
        // At the high end of the native range, allow more splits before
        // rewriting the inverse array. Leaf numbers always fit in 16 bits.
        const int target = std::clamp((size + 63) / 64, leaves, 2 * leaves);
        leafBound = std::clamp(limit ? limit : target, 16, int(UINT16_MAX));
        groupBound = bound ? std::max(16, bound) : std::max(48, int(8 * root));
        mem.reset(new int[3 * (size + 1) + groupBound]);
        owner.reset(new uint16_t[size + 1]);
        L.reset(new Leaf[leafBound]);
        G.reset(new Group[groupBound]);
        p = mem.get();
        tmp = p + size + 1;
        inv = tmp + size + 1;
        rank = inv + size + 1;
        std::copy_n(x, n, p);
        p[n] = n;
        reset();
    }
    int top() const { return p[slot(head)]; }
    int label(int k) const {
        if (k == 0)
            return top();
        if (k == 1) {
            // The head already tells us the leaf and its orientation.
            // Avoid two dependent lookups through the inverse array.
            auto &a = L[decode(head)];
            if (a.hi - a.lo == 1)
                return p[slot(head < 0 ? a.left : a.right)];
            return p[head < 0 ? a.hi - 2 : a.lo + 1];
        }
        for (int g = 0; g < nGroup; ++g) {
            int r = rank[g];
            int off = (r < 0 ? ~k : k) - r;
            if (unsigned(off) >= unsigned(G[g].hi - G[g].lo))
                continue;
            int id = owner[G[g].first];
            for (;;) {
                auto &a = L[id];
                int m = a.hi - a.lo;
                if (off < m)
                    return p[a.off >= 0 ? a.lo + off : a.hi - off - 1];
                off -= m;
                id = decode(a.off >= 0 ? a.right : a.left);
            }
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
        return decode(base(i) + v - L[i].lo);
    }
    int prior(int x) {
        int v = inv[x], i = owner[v];
        int k = decode(base(i) + v - L[i].lo);
        turn(v, k);
        return k;
    }
    int through(int x) {
        int u = inv[x], i = owner[u];
        int k = decode(base(i) + u - L[i].lo) + 1;
        turn(after(u, i), k);
        return k;
    }
};
} // namespace pancake::quick
