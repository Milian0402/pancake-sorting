#pragma once
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <memory>
#include <cstdio>
#include <stdexcept>
#include <vector>
#include "rope.hpp"

namespace historical {
inline bool near(int x, int y, int n) {
    int d = std::abs(y - x);
    return d == 1 || d == n - 1;
}
inline int next(int x, int d, int n) {
    int v = x + d;
    return v < 0 ? n - 1 : (v == n ? 0 : v);
}
inline int direction(int x, int y, int n) {
    return y == next(x, 1, n) ? 1 : -1;
}

struct Run {
    int lo, hi, first, last; // [lo, hi)
    int length() const { return hi - lo; }
    bool single() const { return length() == 1; }
    int endpoint(int i) const { return (i & 1) ? last : first; }
    int rank(int i) const { return (i & 1) ? hi : lo; }
};

template <class T = int> struct Flat {
    int n;
    std::vector<T> p;
    Flat(const int *x, int size) : n(size), p(x, x + size) {}
    int label(int i) { return p[i]; }
    Run at(int i) {
        int l = i, r = i + 1;
        while (l && near(p[l - 1], p[l], n))
            --l;
        while (r < n && near(p[r - 1], p[r], n))
            ++r;
        return {l, r, p[l], p[r - 1]};
    }
    Run find(int x) { return at(int(std::find(p.begin(), p.end(), T(x)) - p.begin())); }
    void turn(int k) { std::reverse(p.begin(), p.begin() + k); }
};

class Tree {
    pancake::scale::Stack s;
    Run run(std::pair<int, pancake::scale::Piece> r) {
        return {r.first, r.first + r.second.len, r.second.first, r.second.last(n)};
    }

  public:
    int n;
    Tree(const int *p, int size) : s(p, size), n(size) {}
    int label(int i) { return s.label(i); }
    Run at(int i) { return run(s.at(i)); }
    Run find(int x) { return run(s.locate(x)); }
    void turn(int k) { s.turn(k); }
};

struct Root {
    int which;
    Run top, a, b;
    bool hard() const { return which == 3 || which >= 8; }
    // Figs. 2(a,b,d,e,h,k,c,f,g), in the numbering of Table 1 (2009).
    int moves(int *w) const {
        int t = top.hi;
        if (which == 6) {
            w[0] = t;
            w[1] = b.lo;
            return 2;
        }
        if (which == 7) {
            w[0] = b.hi;
            w[1] = b.hi - t;
            return 2;
        }
        if (!hard()) {
            w[0] = a.lo;
            return 1;
        }
        int e = a.hi, f = b.hi;
        w[0] = which == 8 ? f : e;
        w[1] = w[0] - t;
        w[2] = f;
        w[3] = which == 8 ? t + f - e : f - e;
        return 4;
    }
};

template <bool early = false, typename Seq> Root classify(Seq &s) {
    Run top = s.at(0);
    int n = s.n;
    if (top.hi == n)
        return {0, top, {}, {}};
    if (top.single()) {
        auto x = next(top.first, early ? 1 : -1, n);
        auto a = s.find(x);
        if (a.single())
            return {1, top, a, {}};
        if (early && a.first == x)
            return {2, top, a, {}};
        auto y = next(top.first, early ? -1 : 1, n);
        auto b = s.find(y);
        if (b.single())
            return {1, top, b, {}};
        if (a.first == x)
            return {2, top, a, {}};
        if (b.first == y)
            return {2, top, b, {}};
        if (a.lo > b.lo)
            std::swap(a, b);
        return {3, top, a, b};
    }
    int d = direction(top.first, s.label(1), n);
    int x = next(top.first, -d, n);
    auto a = s.find(x);
    if (a.single())
        return {4, top, a, {}};
    if (a.first == x)
        return {5, top, a, {}};
    int y = next(top.last, d, n);
    auto b = s.find(y);
    if (b.single())
        return a.lo < b.lo ? Root{8, top, a, b} : Root{9, top, b, a};
    return {b.first == y ? 6 : 7, top, a, b};
}

// Return lengths even for the common cyclic finishing step of Fig. 1.
inline int finish(int n, int first, int second, int *out) {
    if (n <= 1)
        return 0;
    if (n == 2) {
        out[0] = 2;
        return first;
    }
    int i = 0;
    if (direction(first, second, n) < 0) {
        out[i++] = n;
        first = next(first, 1, n);
    }
    if (first) {
        if (n - first > 1)
            out[i++] = n - first;
        out[i++] = n;
        if (first > 1)
            out[i++] = first;
    }
    return i;
}

namespace archive {
using u16 = uint16_t;
using u8 = uint8_t;
struct Node {
    u16 step, size, rule, count;
};
struct Step {
    u8 op, source, lo, hi, block;
    u16 target;
};
struct Rule {
    u16 check, tests, cut, count;
};
struct Test {
    u8 target, a, b;
};
struct Mask {
    uint32_t plus, minus;
};
#include "cases.inc"
#include "completion.hpp"

template <class Seq> struct Matcher {
    Seq &s;
    Run r[12];
    int *out;
    int which = -1;
    int sum(unsigned mask) const {
        int result = 0;
        while (mask) {
            int k = __builtin_ctz(mask);
            result += k == 24 ? s.n : r[k / 2].rank(k);
            mask &= mask - 1;
        }
        return result;
    }
    template <bool extra> bool test(const Rule &rule) const {
        for (int i = rule.check; i < rule.check + rule.tests; i++) {
            Test t = (extra ? refinement::checks : checks)[i];
            auto &a = r[t.a / 2], &b = r[t.b / 2];
            if (t.target ? !near(a.endpoint(t.a), b.endpoint(t.b), s.n) : a.hi != b.lo)
                return false;
        }
        return true;
    }
    template <bool extra> int match(int index, int depth) {
        auto node = (extra ? refinement::nodes : nodes)[index];
        for (int i = node.rule; i < node.rule + node.count; ++i) {
            auto rule = (extra ? refinement::rules : rules)[i];
            if (!test<extra>(rule))
                continue;
            for (int j = 0; j < rule.count; ++j) {
                auto k = (extra ? refinement::cuts : cuts)[rule.cut + j];
                out[j] = sum(k.plus) - sum(k.minus);
            }
            which = i;
            return rule.count;
        }
        for (int i = node.step; i < node.step + node.size; ++i) {
            Step e = (extra ? refinement::steps : steps)[i];
            int lo = r[e.lo].hi, hi = e.hi == 255 ? s.n : r[e.hi].lo;
            if (hi - lo < 1 + e.block)
                continue;
            if (e.op < 2) {
                int k = e.op ? r[e.source].lo - 1 : r[e.source].hi;
                if (k < lo || k >= hi)
                    continue;
                Run v = s.at(k);
                if (v.single() == e.block)
                    continue;
                r[depth] = v;
                if (int m = match<extra>(e.target, depth + 1))
                    return m;
            } else {
                int x = r[e.source / 2].endpoint(e.source);
                for (int sign : {-1, 1}) {
                    int y = next(x, sign, s.n);
                    Run v = s.find(y);
                    if (v.lo < lo || v.hi > hi || v.single() == e.block || v.endpoint(e.op) != y)
                        continue;
                    r[depth] = v;
                    if (int m = match<extra>(e.target, depth + 1))
                        return m;
                }
            }
        }
        return 0;
    }
    template <bool extra = false> int lookup(int group) {
        int start = (extra ? refinement::groups : groups)[group];
        return start < 0 ? 0 : match<extra>(start, 3);
    }
};
} // namespace archive

// Positive if the potential decreases. Only the edge at the cut can change.
template <class Seq> int payment(Seq &s, int k) {
    if (k <= 1 || k == s.n)
        return 0;
    int y = s.label(k);
    bool join = near(s.label(0), y, s.n), split = near(s.label(k - 1), y, s.n);
    if (!join && !split)
        return 0;
    int base = 24 - 6 * (k + 1 == s.n || !near(y, s.label(k + 1), s.n));
    return (join ? base - 6 * !near(s.label(0), s.label(1), s.n) : 0) -
           (split ? base - 6 * !near(s.label(k - 1), s.label(k - 2), s.n) : 0);
}

#include "cyclic_gaps.hpp"
#include "fast_root.hpp"

struct Audit {
    int64_t roots[10]{}, pairs[100]{}, via[7]{}, ids[2289]{};
    int64_t failures = 0;
    int shown = 0;
};

template <bool chitturi, bool trace, bool quick = false, bool early = false, class Seq>
int solve(Seq &s, int *out, Audit *audit = nullptr) {
    int n = s.n;
    if (n < 2)
        return 0;
    int count = 0;
    auto append = [&](const int *w, int m) {
        for (int j = 0; j < m; ++j) {
            int k = w[j];
            if (k < 0 || k > n)
                throw std::logic_error("physical cut out of range");
            if (k <= 1)
                continue;
            if (count && out[count - 1] == k)
                --count;
            else
                out[count++] = k;
        }
    };
    int w[16];
    for (int loop = 0; loop < n; ++loop) {
        if constexpr (quick) {
            if (n >= 3) {
                int handled = fast_step<chitturi, early>(s, w);
                if (handled == 0) {
                    int len = finish(n, s.first(), s.label(1), w);
                    append(w, len);
                    return count;
                }
                if (handled > 0) {
                    append(w, handled);
                    continue;
                }
            }
        }
        auto root = classify<early>(s);
        if (!root.which) {
            int size = finish(n, root.top.first, s.label(1), w);
            append(w, size);
            return count;
        }
        if constexpr (trace)
            audit->roots[root.which]++;
        int m = root.moves(w);
        int delta = 0;
        if constexpr (quick && chitturi && !trace) {
            if (root.hard() && root.b.hi < n && near(s.label(root.top.hi), s.label(root.b.hi), n))
                delta = 54;
        }
        for (int j = 0; j < m; ++j) {
            if constexpr (trace || (chitturi && !quick))
                if (trace || root.hard())
                    delta += payment(s, w[j]);
            s.turn(w[j]);
        }
        if constexpr (chitturi) {
            if (root.hard() && delta < 11 * m) {
                auto after = classify(s);
                int y = after.which;
                if constexpr (trace)
                    audit->pairs[10 * root.which + y]++;
                if (!y) {
                    if constexpr (trace)
                        audit->via[0]++;
                } else if (y != 1 && !after.hard()) {
                    int extra = after.moves(w + m);
                    for (int j = m; j < m + extra; ++j) {
                        if constexpr (trace)
                            delta += payment(s, w[j]);
                        s.turn(w[j]);
                    }
                    m += extra;
                    if constexpr (trace)
                        audit->via[1]++;
                } else {
                    for (int j = m - 1; j >= 0; --j)
                        s.turn(w[j]);
                    archive::Matcher<Seq> matcher{s, {root.top, root.a, root.b}, w};
                    m = matcher.lookup(10 * root.which + y);
                    int route = 2;
                    if (!m) {
                        for (int alt : {1, 3, 8, 9}) {
                            if (alt == y)
                                continue;
                            m = matcher.lookup(10 * root.which + alt);
                            if (m) {
                                route = 3;
                                break;
                            }
                        }
                    }
                    if (!m) {
                        m = matcher.template lookup<true>(10 * root.which + y);
                        route = 6;
                    }
                    if (!m) {
                        if constexpr (trace) {
                            audit->failures++;
                            if (audit->shown++ < 10) {
                                std::fprintf(stderr, "miss %d-%d Y=%d n=%d :", root.which, y,
                                             root.b.lo - root.a.hi, n);
                                for (int i = 0; i < n && i < 35; ++i)
                                    std::fprintf(stderr, " %d", s.label(i));
                                std::fprintf(stderr, "\n");
                            }
                        }
                        return -1;
                    }
                    if constexpr (trace) {
                        audit->via[route]++;
                        if (route < 6)
                            audit->ids[matcher.which]++;
                    }
                    delta = 0;
                    for (int j = 0; j < m; ++j) {
                        if constexpr (trace)
                            delta += payment(s, w[j]);
                        s.turn(w[j]);
                    }
                }
            } else if constexpr (trace) {
                audit->via[root.hard() ? 4 : 5]++;
            }
            if constexpr (trace) {
                int need = 0;
                for (int j = 0; j < m; ++j)
                    need += 11 * (w[j] > 1);
                if (delta < need && s.at(0).hi != n)
                    throw std::logic_error("nonpaying compound case");
            }
        } else if constexpr (trace) {
            if (delta <= 0)
                throw std::logic_error("no progress");
        }
        append(w, m);
        if (count > 2 * n + 4)
            throw std::logic_error("too many moves");
    }
    throw std::logic_error("no progress");
}
} // namespace historical
