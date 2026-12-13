"""Optional bounded search on one original or alternative case.

All successes are rechecked by the separate pure Python verifier.
Use a fresh process for each search. Search limits are heuristics.
"""

import argparse, sys, time, json, csv
from pathlib import Path
from collections import Counter
from ctypes import CDLL, POINTER, c_int, c_longlong
from functools import lru_cache

HOME = Path(__file__).resolve().parent
sys.path.insert(0, str(HOME.parent))
from check import chk, state, W, V, checkplan


def solver(name):
    f = CDLL(str(HOME / "compiled" / (name + ".so"))).solve
    f.argtypes = (
        [POINTER(c_int), c_int, POINTER(c_int)]
        + [c_int] * 6
        + [c_longlong, POINTER(c_int)]
    )
    return f


def configure(weights):
    global w, lay, better, pair, alt, bm, hints
    w = weights
    lay, better, pair = map(solver, ["layer", "better", "pairs"])
    code = "h8" if w == W else "hh"
    alt = solver(code)
    bm = solver("beam8" if w == W else "beam16")
    hints = CDLL(str(HOME / "compiled" / (code + ".so"))).gethint
    hints.argtypes = [POINTER(c_int), c_int, POINTER(c_int), c_int, POINTER(c_int)]


def features(s):
    return chk.degree_info(*chk.unpack(s))[0]


def rank(s):
    return sorted(features(s), key=lambda x: (-sum(x in e for e in s[1]), x))


def safe(s):
    # ID 63 represents an opaque gap. Only fixed-size scratch arrays are used.
    t, e, c = s
    return (
        len(t) <= 56
        and len(e) <= 22
        and t.count(None) <= 35
        and max(x for u in t if u for x in u) < 63
        and not c
    )


def check8(s, v):
    checkplan(s, v, w, Counter(), False)


def hint(s):
    t, e, c = s
    data = (c_int * (2 * len(t)))(*(v for tok in t for v in (tok or (63, 63))))
    links = (c_int * (2 * len(e)))(*(v for edge in e for v in edge))
    out = (c_int * 144)()
    hints(data, len(t), links, len(e), out)
    return sorted(
        [
            (v, str(j) if j < 64 else f"{(j - 64) // 2}{'B' if j % 2 else 'T'}")
            for j, v in enumerate(out)
            if v > -100
        ],
        reverse=True,
    )


INF = 10**8


@lru_cache(maxsize=1000)
def fastobs(s, x):
    ts, es, c = s
    n = max(t[1] for t in ts if t) + 1
    free = set(features(s))
    parent = list(range(n))

    def root(a):
        while parent[a] != a:
            a = parent[a]
        return a

    for a, b in es:
        parent[root(a)] = root(b)
    for t in ts:
        if t and t[0] != t[1]:
            parent[root(t[0])] = root(t[1])
    out = []
    for y in sorted(free - {x}):
        e = min(x, y), max(x, y)
        if e in es or e in ts:
            continue
        cyc = root(x) == root(y)
        if cyc and (len(free) > 2 or len(set(root(a) for a in range(n))) != 1):
            continue
        out.append(
            (tuple(t for t in ts if t) if cyc else ts, tuple(sorted(es + (e,))), cyc)
        )
    j = 0
    for i, t in enumerate(ts):
        if t:
            j = t[1] + 1
            continue
        for cnt in (1, 2):
            v = (
                ts[:i]
                + (None, (j, j + cnt - 1), None)
                + tuple((t[0] + cnt, t[1] + cnt) if t else None for t in ts[i + 1 :])
            )
            b = tuple((a + cnt * (a >= j), b + cnt * (b >= j)) for a, b in es)
            a = x + cnt * (x >= j)
            for y in range(j, j + cnt):
                z = (v, tuple(sorted((*b, (min(a, y), max(a, y))))), False)
                out.append(z)
    return list(dict.fromkeys(out))


@lru_cache(maxsize=30000)
def cheap(s):
    if not safe(s):
        return
    if any(a and b and (a[1], b[0]) in s[1] for a, b in zip(s[0], s[0][1:])):
        return "impossible"
    if s[2]:
        return
    t, e, c = s
    data = (c_int * (2 * len(t)))(*(v for tok in t for v in (tok or (63, 63))))
    links = (c_int * (2 * len(e)))(*(v for edge in e for v in edge))
    out = (c_int * 72)()
    n = lay(data, len(t), links, len(e), *w, 301, -1, 1600, out)
    if n <= 0:
        n = lay(data, len(t), links, len(e), *w, 510, -1, 2900, out)
    if n <= 0 and len(e) <= 8:
        n = better(data, len(t), links, len(e), *w, 2, -1, 3200, out)
    if n <= 0:
        return None
    return list(out[:n])


def deep(s):
    if not safe(s):
        return
    t, e, c = s
    data = (c_int * (2 * len(t)))(*(v for tok in t for v in (tok or (63, 63))))
    links = (c_int * (2 * len(e)))(*(v for edge in e for v in edge))
    out = (c_int * 72)()
    n = pair(data, len(t), links, len(e), *w, 3, -1, 80000, out)
    if n == -1:
        n = pair(data, len(t), links, len(e), *w, 2, -1, 55000, out)
    if n <= 0 and len(e) >= 9:
        n = bm(data, len(t), links, len(e), *w, 3, 7, 90, out)
    if n <= 0:
        n = alt(data, len(t), links, len(e), *w, 2, -1, 52000, out)
    if n <= 0:
        n = better(data, len(t), links, len(e), *w, 2, -1, 23000, out)
    if n <= 0:
        return None
    return list(out[:n])


# An observation is usable when all its answers have plans. Estimate the work
# at a node by the lowest weighted sum of open children among its actions.
# A zero score always carries a complete certificate.
class Node:
    def __init__(self, s):
        self.st = s
        self.plans = None
        self.p = 1
        self.sol = None
        self.tries = 0

    def update(self):
        priority = INF
        for x, children in self.plans:
            if all(y.sol for y in children):
                if type(x) == tuple:
                    self.sol = {
                        "gap": x[0],
                        "side": x[1],
                        **dict(
                            zip(
                                ["empty", "singleton", "block"],
                                [y.sol for y in children],
                            )
                        ),
                    }
                else:
                    self.sol = {
                        "observe": x,
                        "children": {chk.key(y.st): y.sol for y in children},
                    }
                self.p = 0
                return
            score = sum(y.p for y in children)
            # Favor progress along a previously successful action
            count = sum(y.tries > 0 and bool(y.sol) for y in children)
            score /= 1 + min(0.9, count * 0.15)
            if type(x) == tuple:
                score *= 1.38
            if score < priority:
                priority = score
                self.best = (x, children)
        self.p = min(priority + 0.05, INF)

    def expand(self):
        global cnt
        s = self.st
        cnt += 1
        self.sol = deep(s)
        if self.sol:
            self.p = 0
            return
        if not safe(s) or len(s[0]) > 52 or len(s[1]) > 20:
            self.p = INF
            return
        self.plans = []
        limit = 12
        for x in rank(s):
            ch = []
            left = 0
            for z in fastobs(s, x):
                q = node(z)
                if not q.sol:
                    left += 1
                    if left > limit or q.p >= INF:
                        break
                ch.append(q)
            else:
                if not ch:
                    continue
                self.plans.append((x, ch))
                limit = min(limit, left + 5)
                if not left:
                    break
        else:
            if allowgap and len(s[1]) < 11:
                for score, code in hint(s):
                    if code.isdigit() or score < -allowgap:
                        continue
                    g, sd = int(code[:-1]), "top" if code[-1] == "T" else "bot"
                    self.plans.append(
                        ((g, sd), [node(z) for _, z in chk.peek(s, g, sd)])
                    )
        self.update()

    def descend(self):
        if self.sol or self.p >= INF:
            return
        self.tries += 1
        if self.plans is None:
            self.expand()
            return
        x, ch = self.best
        live = [q for q in ch if not q.sol]
        if live:
            v = min(live, key=lambda q: (q.p + q.tries * 0.018, len(q.st[0])))
            v.descend()
        self.update()


def node(s):
    if s not in nodes:
        v = Node(s)
        a = cheap(s)
        if a:
            v.sol = a
            v.p = 0
        nodes[s] = v
    return nodes[s]


def trial(s, limit, gap=0, report=False):
    global nodes, cnt, allowgap
    allowgap = gap
    cnt = 0
    nodes = {}
    v = node(s)
    tt = time.time()
    for j in range(limit + 20):
        if v.sol or v.p >= INF or cnt >= limit:
            break
        v.descend()
        if report and cnt in (1, 2, 5, 10, 20, 50, 100, 200, 500, 1000):
            print(
                cnt,
                len(nodes),
                round(v.p, 2),
                v.best[0] if hasattr(v, "best") else "",
                round(time.time() - tt, 3),
                flush=True,
            )
    if v.sol:
        check8(s, v.sol)
    elif report:
        show(v, 0)
    return v.sol, cnt, v.p


def show(v, depth):
    if not hasattr(v, "best") or depth >= 5:
        return
    x, ch = v.best
    left = [y for y in ch if not y.sol]
    print(
        " " * depth, x, round(v.p, 1), v.tries, [(round(y.p, 1), y.tries) for y in left]
    )
    for y in left[:3]:
        show(y, depth + 1)


def input_state(kind, i):
    if kind == "restart":
        from finish import sorter

        chk.check(sorter.cert)
        assert 0 <= i < len(chk.paths)
        return chk.paths[i][1]
    with (HOME.parent / "original-3218.csv").open() as f:
        row = next(row for row in csv.DictReader(f) if int(row["index"]) == i)
    return state(row["key"])


if __name__ == "__main__":
    a = argparse.ArgumentParser(description=__doc__)
    a.add_argument("kind", choices=["original", "restart", "transfer"])
    a.add_argument("index", type=int)
    a.add_argument("--nodes", type=int, default=200)
    a.add_argument("--gap", type=int, default=4)
    a.add_argument("--save", type=Path, help="write a verified JSON file to a new path")
    args = a.parse_args()
    s = input_state(args.kind, args.index)
    configure(W if args.kind == "original" else V)
    plan, count, estimate = trial(s, args.nodes, args.gap, True)
    if plan:
        print("Verified", args.kind, args.index, "expanded nodes", count)
        if args.save:
            with args.save.open("x") as f:
                json.dump(
                    {
                        "kind": args.kind,
                        "index": args.index,
                        "key": chk.key(s),
                        "plan": plan,
                    },
                    f,
                )
    else:
        print("Still open after", count, "nodes. No conclusion about existence.")
