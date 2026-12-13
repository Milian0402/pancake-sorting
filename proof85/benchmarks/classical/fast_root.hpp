// Includes the same preferred neighbors as classify. These two back ends
// use the identical representation and prefix primitives as the new solver.
template <class Base, bool indexed, bool track = indexed> struct Quick : Base {
    using Base::Base;
    // A long block can be inspected many times during one table lookup.
    // Once cumulative walking exceeds a linear budget, pay for the index.
    int walks = 0;
    std::unique_ptr<CyclicGaps> gaps;
    void account(int steps) {
        if constexpr (track) {
            walks += steps;
            if (walks > 12 * this->n) {
                gaps.reset(new CyclicGaps(this->n));
                int x = first();
                for (int i = 0; i + 1 < this->n; ++i) {
                    int y = after(x, i);
                    gaps->edge(x, y, false);
                    x = y;
                }
            }
        }
    }
    void change(int left, int right) {
        gaps->edge(left, right, true);
        gaps->edge(first(), right, false);
    }
    int position(int x) {
        if constexpr (indexed)
            return this->locate(x);
        else
            return this->pos(x);
    }
    int first() {
        if constexpr (indexed)
            return this->top();
        else
            return this->label(0);
    }
    int before(int x, int k) {
        if constexpr (indexed)
            return this->front(x);
        else
            return this->label(k - 1);
    }
    int after(int x, int k) {
        if constexpr (indexed)
            return this->back(x);
        else
            return this->label(k + 1);
    }
    int cut(int x, int length) {
        if constexpr (track)
            if (gaps && length > 1 && length < this->n)
                change(before(x, length), x);
        if constexpr (indexed)
            return this->prior(x);
        else {
            this->flip(length);
            return length;
        }
    }
    int throughLabel(int x, int length) {
        if constexpr (track)
            if (gaps && length > 1 && length < this->n)
                change(x, after(x, length - 1));
        if constexpr (indexed)
            return this->through(x);
        else {
            this->flip(length);
            return length;
        }
    }
    void turn(int k) {
        if constexpr (track) {
            if (gaps && k > 1 && k < this->n) {
                cut(this->label(k), k);
                return;
            }
        }
        this->flip(k);
    }
    int topEnd(int &q, int d) {
        if constexpr (track)
            if (gaps) {
                auto r = gaps->run(*this, 0, first());
                q = r.last;
                return r.hi;
            }
        int t = 2;
        while (t < this->n && after(q, t - 1) == next(q, d, this->n)) {
            q = next(q, d, this->n);
            ++t;
        }
        account(t);
        return t;
    }
    Run atKnown(int i, int a) {
        if constexpr (track)
            if (gaps)
                return gaps->run(*this, i, a);
        int l = i, r = i + 1, b = a;
        while (l) {
            int t = before(a, l);
            if (!near(t, a, this->n))
                break;
            a = t;
            --l;
        }
        while (r < this->n) {
            int t = after(b, r - 1);
            if (!near(b, t, this->n))
                break;
            b = t;
            ++r;
        }
        account(r - l);
        return {l, r, a, b};
    }
    Run at(int i) { return atKnown(i, this->label(i)); }
    Run find(int x) { return atKnown(position(x), x); }
};

template <bool chitturi, bool early, class Seq> inline int fast_step(Seq &s, int *w) {
    int x = s.first(), n = s.n;
    int second = s.label(1);
    if (!near(x, second, n)) {
        int y = next(x, early ? 1 : -1, n);
        int k = s.position(y);
        bool front = !near(y, s.before(y, k), n);
        if (front && (early || k + 1 == n || !near(y, s.after(y, k), n))) {
            w[0] = s.cut(y, k);
            return 1;
        }
        int z = next(x, early ? -1 : 1, n), u = s.position(z);
        bool other = !near(z, s.before(z, u), n);
        if (other && (!front || u + 1 == n || !near(z, s.after(z, u), n))) {
            w[0] = s.cut(z, u);
            return 1;
        }
        if (front) {
            w[0] = s.cut(y, k);
            return 1;
        }
        if constexpr (chitturi)
            return -1;
        if (k > u) {
            std::swap(y, z);
            std::swap(k, u);
        }
        w[0] = s.throughLabel(y, k + 1);
        w[1] = s.cut(x, k);
        w[2] = s.throughLabel(z, u + 1);
        w[3] = s.cut(x, u - k);
        return 4;
    }
    int d = direction(x, second, n), y = next(x, -d, n);
    int k = s.position(y);
    if (!near(y, s.before(y, k), n)) {
        w[0] = s.cut(y, k);
        return 1;
    }
    int q = second, t = s.topEnd(q, d);
    if (t == n)
        return 0;
    int z = next(q, d, n);
    int u = s.position(z);
    if (near(z, s.before(z, u), n)) {
        w[0] = s.throughLabel(z, u + 1);
        w[1] = s.cut(q, u + 1 - t);
        return 2;
    }
    if (u + 1 < n && near(z, s.after(z, u), n)) {
        w[0] = s.throughLabel(q, t);
        w[1] = s.cut(z, u);
        return 2;
    }
    if constexpr (chitturi)
        return -1;
    if (k < u) {
        w[0] = s.throughLabel(z, u + 1);
        w[1] = s.cut(q, u + 1 - t);
        w[2] = s.throughLabel(x, u + 1);
        w[3] = s.cut(y, t + u - k);
    } else {
        w[0] = s.throughLabel(z, u + 1);
        w[1] = s.cut(q, u + 1 - t);
        w[2] = s.throughLabel(y, k + 1);
        w[3] = s.cut(x, k - u);
    }
    return 4;
}
