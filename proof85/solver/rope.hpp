#pragma once
#include <algorithm>
#include <stdexcept>
#include <utility>
#include <vector>

// Implicit splay tree. Labels are stable node identifiers, one plus the
// input label to leave index zero for the empty subtree. Descending to a
// rank or a label and splaying it costs amortized logarithmic time.
namespace pancake::scale {
inline void ensure(bool b) {
    if (!b)
        throw std::logic_error("inconsistent pancake view");
}

struct Piece {
    // first < 0 is an opaque interval. It may have length zero.
    int first, len, dir;
    bool hole() const { return first < 0; }
    int last(int n) const { return hole() ? -1 : (first + dir * (len - 1) + n) % n; }
    void invert(int n) {
        if (!hole()) {
            first = last(n);
            dir = -dir;
        }
    }
};

struct Summary {
    int length = 0;
    int first = -1, last = -1;
    int prefix = 0, suffix = 0;
    int runs = 0, singles = 0;
};
struct Node {
    int child[2] = {0, 0}, parent = 0;
    bool reversed = false;
    Summary s;
};

class Stack {
    int n, root = 0;
    std::vector<Node> nodes;
    std::vector<int> path;

    Summary combine(const Summary &a, const Summary &b) const {
        if (!a.length)
            return b;
        if (!b.length)
            return a;
        const bool merge = near(a.last, b.first);
        return {a.length + b.length,
                a.first,
                b.last,
                a.prefix + (merge && a.prefix == a.length ? b.prefix : 0),
                b.suffix + (merge && b.suffix == b.length ? a.suffix : 0),
                a.runs + b.runs - int(merge),
                a.singles + b.singles - (merge ? int(a.suffix == 1) + int(b.prefix == 1) : 0)};
    }

    void pull(int v) {
        auto &q = nodes[v];
        const Summary one{1, v - 1, v - 1, 1, 1, 1, 1};
        q.s = combine(combine(nodes[q.child[0]].s, one), nodes[q.child[1]].s);
    }
    void reverse(int v) {
        if (!v)
            return;
        auto &q = nodes[v];
        std::swap(q.child[0], q.child[1]);
        std::swap(q.s.first, q.s.last);
        std::swap(q.s.prefix, q.s.suffix);
        q.reversed = !q.reversed;
    }
    void push(int v) {
        auto &q = nodes[v];
        if (q.reversed) {
            reverse(q.child[0]);
            reverse(q.child[1]);
            q.reversed = false;
        }
    }
    void rotate(int v) {
        auto &q = nodes[v];
        int p = q.parent;
        auto &u = nodes[p];
        int g = u.parent;
        int side = u.child[1] == v;
        int m = q.child[side ^ 1];
        if (g)
            nodes[g].child[nodes[g].child[1] == p] = v;
        u.child[side] = m;
        if (m)
            nodes[m].parent = p;
        q.parent = g;
        q.child[side ^ 1] = p;
        u.parent = v;
        q.s = u.s;
        pull(p);
    }
    // Lazy flags on the root-to-v path must already be propagated.
    void promote(int v) {
        while (int p = nodes[v].parent) {
            if (int g = nodes[p].parent) {
                bool same = (nodes[p].child[1] == v) == (nodes[g].child[1] == p);
                rotate(same ? p : v);
            }
            rotate(v);
        }
        root = v;
    }
    int make(const int *p, int lo, int hi, int parent) {
        if (lo == hi)
            return 0;
        int mid = (lo + hi) / 2, x = p[mid];
        ensure(0 <= x && x < n);
        int v = x + 1;
        auto &q = nodes[v];
        ensure(!q.s.length);
        q.s.length = 1;
        q.parent = parent;
        q.child[0] = make(p, lo, mid, v);
        q.child[1] = make(p, mid + 1, hi, v);
        pull(v);
        return v;
    }
    int byPosition(int k) {
        ensure(0 <= k && k < n);
        int v = root;
        for (;;) {
            auto &q = nodes[v];
            push(v);
            int before = nodes[q.child[0]].s.length;
            if (k == before)
                break;
            bool side = k > before;
            if (side)
                k -= before + 1;
            v = q.child[side];
        }
        promote(v);
        return v - 1;
    }
    std::pair<int, Piece> current() const {
        auto &q = nodes[root];
        auto &a = nodes[q.child[0]].s;
        auto &b = nodes[q.child[1]].s;
        int x = root - 1;
        int l = a.length && near(a.last, x) ? a.suffix : 0;
        int r = b.length && near(x, b.first) ? b.prefix : 0;
        int d = l ? direction(a.last, x) : (r ? direction(x, b.first) : 0);
        return {a.length - l, {(x + n - d * l) % n, 1 + l + r, d}};
    }

  public:
    explicit Stack(const int *p, int size) : n(size), nodes(n + 1) {
        root = make(p, 0, n, 0);
        path.reserve(64);
    }
    bool near(int x, int y) const {
        int d = std::abs(x - y);
        return d == 1 || d == n - 1;
    }
    int direction(int x, int y) const { return y - x == 1 || y - x == 1 - n ? 1 : -1; }
    Summary state() const { return nodes[root].s; }
    bool sorted() const {
        auto a = state();
        return !n || (a.prefix == n && a.first == 0 && a.last == n - 1);
    }
    std::pair<int, Piece> locate(int x) {
        ensure(0 <= x && x < n);
        path.clear();
        for (int v = x + 1; v; v = nodes[v].parent)
            path.push_back(v);
        for (auto i = path.rbegin(); i != path.rend(); ++i)
            push(*i);
        promote(x + 1);
        return current();
    }
    std::pair<int, Piece> at(int k) {
        byPosition(k);
        return current();
    }
    int label(int k) { return byPosition(k); }
    void turn(int k) {
        ensure(0 <= k && k <= n);
        if (k < 2)
            return;
        if (k == n) {
            reverse(root);
            return;
        }
        byPosition(k);
        reverse(nodes[root].child[0]);
        pull(root);
    }
};
} // namespace pancake::scale
