"""Prefix sorter with a 21/13 episode budget and signed finish."""

import sys
from functools import lru_cache
from collections import Counter
import finish
from finish import apply, shorten, maximal_runs, canonicalize_single_run
from pinned.pancake_13_8_sorter import StandaloneSorter, execute_symbolic_cuts
from verify21 import load


def bound(n):
    return 0 if n < 2 else (21 * n - 6) // 13


def numbers(p):
    runs = maximal_runs(p)
    b = sum(len(t) > 1 for t in runs)
    s = len(runs) - b
    return s, b, 21 * s + 28 * b


def leaves(cert):
    # Match the checked, sorted, zero-based order without modifying the PR file.
    def walk(v):
        k = v["kind"]
        if k == "leaf":
            yield v
        elif k == "gap_peek":
            for field in ("empty", "singleton", "block"):
                yield from walk(v[field])
        elif k == "observe":
            for _, u in sorted(v["children"].items()):
                yield from walk(u)

    for k in ("3", "8", "9"):
        yield from walk(cert["empty_Y"][k])
    families = {
        k: v
        for sec in ["section_1", "section_3_8_9", "section_6_7"]
        for k, v in cert[sec].items()
    }
    for _, group in sorted(families.items()):
        for _, v in sorted(group.items()):
            yield from walk(v.get("tree", v))


def connect(meta, edges, src, dst):
    j = dst[0]
    out = []
    for t in meta:
        if t[0] == "g" and t[1] <= j < t[2]:
            out.extend([("g", t[1], j), ("t", j), ("g", j + 1, t[2])])
        else:
            out.append(t)
    return out, edges + [(src, dst)]


def union(a, b):
    # A boundary is certain if either view certifies it.
    (aa, ea), (bb, eb) = a, b
    locked = set()
    named = set()
    for seq in (aa, bb):
        for i, t in enumerate(seq):
            if t[0] == "t":
                named.add(t[1])
                if i + 1 == len(seq) or seq[i + 1][0] == "t":
                    locked.add(t[1])
    out = []
    for i in sorted(named):
        out.append(("t", i))
        if i not in locked:
            # At the end take the full limit from either input.
            end = min(
                (j for j in named if j > i),
                default=max(z[-1] + int(z[0] == "t") for z in [aa[-1], bb[-1]]),
            )
            out.append(("g", i + 1, end))
    return out, list({tuple(sorted(link)) for link in ea + eb})


class TryOtherH(Exception):
    pass


class Engine(StandaloneSorter):
    def __init__(self):
        super().__init__()
        self.first, self.second, self.third = load()
        self.index = {id(v): str(i) for i, v in enumerate(leaves(self.cert))}
        assert len(self.index) == 3453
        self.hits = Counter()

    def run_decision_tree(self, node, runs, n, meta, edges_phys):
        loc = {}
        for i, r in enumerate(runs):
            if len(r) == 1:
                loc[r[0]] = (i, "S")
            else:
                loc[r[0]] = (i, "L")
                loc[r[-1]] = (i, "R")

        def choices(src, edges):
            i, side = src
            v = runs[i][-1 if side == "R" else 0]
            for w in ((v - 1) % n, (v + 1) % n):
                if w not in loc or loc[w][0] == i:
                    continue
                dst = loc[w]
                if (src, dst) not in edges and (dst, src) not in edges:
                    yield dst

        def visit(v, view):
            m, e = view
            ts, es, cyc, ep, slices, k, m = self.build_meta_and_key(runs, m, e)
            if isinstance(v, dict) and v.get("kind") == "leaf":
                i = self.index[id(v)]
                if i in self.first:
                    self.hits["replaced"] += 1
                    self.last_replaced = i
                    v = self.first[i]
                else:
                    v = v["cuts"]
            if isinstance(v, dict) and v.get("kind") == "terminal_3run_n5":
                return "TERMINAL_3RUN_N5", None
            if v is None:
                return None, (m, e)
            if isinstance(v, list):
                return execute_symbolic_cuts(runs, ts, es, slices, v), None
            assert isinstance(v, dict)
            if v.get("kind") == "gap_peek" or "gap" in v:
                g = v["gap"] if "gap" in v else v["gap_index"]
                pos = [j for j, t in enumerate(m) if t[0] == "g"][g]
                _, lo, hi = m[pos]
                if lo == hi:
                    field, rep = "empty", []
                else:
                    if v["side"] == "top":
                        j = lo
                        rep = [("t", j), ("g", j + 1, hi)]
                    else:
                        j = hi - 1
                        rep = [("g", lo, j), ("t", j)]
                    field = "singleton" if len(runs[j]) == 1 else "block"
                return visit(v[field], (m[:pos] + rep + m[pos + 1 :], e))
            src = ep[v["observe"] if "observe" in v else v["endpoint"]]
            fail = None
            for dst in choices(src, e):
                q = connect(m, e, src, dst)
                child = self.build_meta_and_key(runs, *q)[5]
                word, hole = visit(v["children"][child], q)
                if word is not None:
                    return word, None
                fail = hole if fail is None else union(fail, hole)
            assert fail is not None
            return None, fail

        word, both = visit(node, (meta, edges_phys))
        if word is not None:
            return word
        self.hits["joint"] += 1
        k = self.build_meta_and_key(runs, *both)[5]
        self.last_joint = k
        v = self.second[k]
        if v is not None:
            word, hole = visit(v, both)
            assert hole is None
            return word
        # The last edge of the 3-1 or 9-1 dispatch is Y -> H.
        src, dest = edges_phys[-1]
        assert src[1] == dest[1] == "S"
        (other,) = choices(src, both[1])
        if other[1] == "S":
            raise TryOtherH(both)
        self.hits["Y-block"] += 1
        q = connect(*both, src, other)
        k = self.build_meta_and_key(runs, *q)[5]
        self.last_third = k
        word, hole = visit(self.third[k], q)
        assert hole is None
        return word

    def episode(self, p):
        n = len(p)
        try:
            q, flips, tag = self.one_episode(p)
        except TryOtherH as first:
            # Negating labels reverses the order in which the PR tries Y's
            # two singleton neighbors. All physical positions stay unchanged.
            try:
                _, flips, tag = self.one_episode([(-x) % n for x in p])
            except TryOtherH as second:
                m, e = union(first.args[0], second.args[0])
                runs = maximal_runs(p)
                k = self.build_meta_and_key(runs, m, e)[5]
                self.last_third = k
                self.hits["Y-pair"] += 1
                # A fully covered final plan cannot ask for another fallback.
                flips = self.run_decision_tree(self.third[k], runs, n, m, e)
            q = apply(p, flips)
        s, b, w = numbers(p)
        a, c, v = numbers(q)
        if a + c == 1 and q == list(range(n)) and s + b == 3:
            assert 13 * len(flips) <= w + 24
        else:
            assert w - v >= 13 * len(flips) and a + c < s + b
        assert apply(p, flips) == q
        return q, flips


@lru_cache(maxsize=1)
def engine():
    return Engine()


def core(perm):
    """Use just the replacement plans, with bound floor((21n+24)/13)."""
    original = list(perm)
    n = len(original)
    if sorted(original) != list(range(n)):
        raise ValueError("Use each label 0 through n-1 once")
    if n < 2:
        return []
    seq = []
    p = original
    while len(maximal_runs(p)) > 1:
        p, f = engine().episode(p)
        seq.extend(f)
    seq = shorten(seq + canonicalize_single_run(p))
    assert 13 * len(seq) <= numbers(original)[2] + 24
    assert apply(original, seq) == list(range(n))
    return seq


def certified(perm):
    p = list(perm)
    n = len(p)
    if sorted(p) != list(range(n)):
        raise ValueError("Use each label 0 through n-1 once")
    if n <= 8:
        return finish.certified(p)
    seq = []
    s, b, w = numbers(p)
    if b == 0:
        for _ in range(3):
            p, f, t = finish.sorter.one_episode(p)
            assert len(f) == 1 and t in ("root:1", "root:2", "root:4", "root:5")
            seq.extend(f)
        s, b, w = numbers(p)
        assert s + b == n - 3 and 21 * n - w - 39 >= 3
    assert b >= 1
    while s + b >= 6 and s - 3 * b >= 10:
        p, f = engine().episode(p)
        seq.extend(f)
        s, b, w = numbers(p)
        assert b >= 1
    tail = finish.certified(p)
    assert 13 * len(tail) - w <= (-3 if s + b >= 6 else 24)
    seq = shorten(seq + tail)
    assert len(seq) <= bound(n)
    return seq


def sort(perm):
    p = list(perm)
    seq = certified(p)
    assert len(seq) <= bound(len(p)) and apply(p, seq) == list(range(len(p)))
    ref = shorten(finish.sorter.sort(p))
    if len(ref) < len(seq):
        assert apply(p, ref) == list(range(len(p)))
        return ref
    return seq


if __name__ == "__main__":
    p = [int(x) for x in sys.argv[1:]]
    print(sort(p))
