"""Audit the 21/13 episode certificate with a separate symbolic interpreter.
Reads only the JSON files. No imports from the sorter, search or its verifier.
On a deferred branch, rerun the query on the refined input with the first
answer forbidden. This avoids computing any pairwise view intersections.
"""

from collections import Counter, defaultdict
from pathlib import Path
from itertools import chain
import gzip, json, sys

if not __debug__:
    sys.exit("Verification needs assertions")
home = Path(__file__).resolve().parent.parent / "base"
pr = json.loads((home / "certificates/standalone_13_8_certificate.json").read_text())
with gzip.open(home / "repairs.json.gz", "rt") as f:
    main, joint, last = json.load(f)
stats = Counter()
minimum = 10**6


def pair(x, y):
    assert x != y
    return (x, y) if x < y else (y, x)


def rev(t):
    return [u[::-1] for u in t[::-1]]


def contact(t, e):
    return any(u and v and pair(u[-1], v[0]) in e for u, v in zip(t, t[1:]))


def ids(t):
    return list(chain.from_iterable(t))


def classify(t, e):
    # A component which is not a path must be the whole target cycle.
    who = ids(t)
    parent = {x: x for x in who}
    degree = dict.fromkeys(who, 0)

    def root(x):
        while parent[x] != x:
            x = parent[x]
        return x

    for a, b in chain((u for u in t if len(u) == 2), e):
        degree[a] += 1
        degree[b] += 1
        if degree[a] > 2 or degree[b] > 2:
            return -1
        r, s = root(a), root(b)
        if r == s:
            if (
                all(x == 2 for x in degree.values())
                and len({root(x) for x in who}) == 1
            ):
                return 1
            return -1
        parent[r] = s
    return 0


class Model:
    def __init__(self, t, e, cycle=0):
        self.t = [u for u in t if u or not cycle]
        self.e = frozenset(e)
        self.closed = bool(cycle)
        self.names = ids(self.t)

    def encode(self):
        names = {x: i for i, x in enumerate(self.names)}
        tokens = [(names[u[0]], names[u[-1]]) if u else None for u in self.t]
        edges = sorted(pair(names[x], names[y]) for x, y in self.e)
        return json.dumps((tokens, edges, self.closed))

    def neighbors(self, x):
        return {u + v - x for u, v in self.e if u == x or v == x}

    def at(self, x):
        return next(t for t in self.t if x in t)

    def extend(self, x):
        assert not self.closed
        taken = self.neighbors(x)
        assert len(taken) < 3 - len(self.at(x))
        # Try all old runs and both possible ends of any new block.
        for u in self.t:
            if x in u:
                continue
            for y in u:
                if y in taken:
                    continue
                e = self.e | {pair(x, y)}
                c = classify(self.t, e)
                if c >= 0:
                    yield y, Model(self.t, e, c)
        a = max(self.names) + 1
        for i, u in enumerate(self.t):
            if u:
                continue
            for w in [(a,), (a, a + 1)]:
                t = self.t[:i] + [(), w, ()] + self.t[i + 1 :]
                for y in w:
                    yield y, Model(t, self.e | {pair(x, y)})

    def peek(self, i, side):
        assert not self.t[i] and not self.closed and side in ("top", "bot")
        a = max(self.names) + 1
        yield "empty", Model(self.t[:i] + self.t[i + 1 :], self.e)
        for tag, u in [("singleton", (a,)), ("block", (a, a + 1))]:
            piece = [(), u] if side == "bot" else [u, ()]
            yield tag, Model(self.t[:i] + piece + self.t[i + 1 :], self.e)


def decode(k):
    t, e, c = json.loads(k)
    runs = [() if u is None else (u[0],) if u[0] == u[-1] else tuple(u) for u in t]
    model = Model(runs, {tuple(u) for u in e}, int(c))
    assert model.encode() == k and classify(model.t, model.e) == int(c)
    return model


def step(t, e, k):
    assert type(k) == int and 0 < k <= len(t)
    # Each gap is one inert, reversible object with negative end labels.
    assert any(q[0] >= 0 for q in t[:k])
    q = rev(t[:k]) + t[k:]
    # A cut changes only the boundary at k. Check also for any input
    # adjacency on the first step, which would make the view impossible.
    ret = []
    for z in q:
        if ret and pair(ret[-1][-1], z[0]) in e:
            ret[-1] += z
        else:
            ret.append(z)
    return ret


def weight(t, A, B):
    return sum(A if len(z) == 1 else B for z in t if z and z[0] >= 0)


def word(M, w, base=False):
    global minimum
    assert len(w) > 0
    start = [u or (-2 * j - 1, -2 * j - 2) for j, u in enumerate(M.t)]
    t = start
    for k in w:
        t = step(t, M.e, k)
    delta = len(start) - len(t)
    assert delta > 0
    cost = weight(start, 21, 28) - weight(t, 21, 28) - 13 * len(w)
    if base:
        slack = weight(start, 13, 17) - weight(t, 13, 17) - 8 * len(w)
        assert slack >= 0
        return cost, slack
    assert cost >= 0
    b = sum(len(t) == 2 for t in M.t)
    # Also test the handoff for each possible smaller landing count.
    lower = max(sum(bool(t) for t in M.t), 10 + 4 * max(1, b))
    safety = cost + 14 * max(0, lower - delta - 5)
    assert safety >= 27
    minimum = min(minimum, safety)
    stats["words"] += 1
    stats["forced input adjacency"] += int(contact(M.t, M.e))
    stats["max flips"] = max(stats["max flips"], len(w))
    stats["max merges"] = max(stats["max merges"], delta)


def root(case, kind):
    if case == 3:
        a, d, e, edges = (0,), (1, 2), (3, 4), {(0, 2), (0, 4)}
    elif case == 8:
        a, d, e, edges = (0, 1), (2, 3), (4,), {(0, 3), (1, 4)}
    else:
        a, d, e, edges = (0, 1), (2,), (3, 4), {(0, 4), (1, 2)}
    t = [a, (), d]
    if kind:
        t.extend([(5,) if kind == 1 else (5, 6), ()])
    return Model(t + [e, ()], edges)


def probe(case, U):
    # Apply the prescribed four cuts using their undeclared gaps as units.
    base = root(case, 1 if len(U.at(5)) == 1 else 2)
    a, _, d, y, _, e, _ = base.t
    t = U.t
    i, j = t.index(d), t.index(e)
    X = t[1:i]
    W = t[i + 2 : j]
    Z = t[j + 1 :]
    # Substitute arbitrary runs inside X,W,Z, never cutting inside a region.
    m = [u or (-2 * r - 1, -2 * r - 2) for r, u in enumerate(t)]
    X = m[1:i]
    W = m[i + 2 : j]
    Z = m[j + 1 :]
    for k in [j + 1, j, j, j - i] if case == 8 else [i + 1, i, j, j - i]:
        m = step(m, base.e, k)
    expected = e + (a[::-1] if case == 8 else a) + d[::-1]
    assert m == [y] + W + [expected] + rev(X) + Z
    return m


def targets(case, U):
    m = probe(case, U)

    def role(x):
        i = next(i for i, t in enumerate(m) if x in t)
        t = m[i]
        assert i > 0 and x in [t[0], t[-1]]
        return ("S" if len(t) == 1 else "L" if t[0] == x else "R"), i

    return role


def roots():
    # Instead of placing a prescribed type in a post-probe region,
    # expose possible target labels on the *original* stack. Classify
    # their roles only after lifting the probe over the refined gaps.
    R = defaultdict(set)
    for case in (3, 8, 9):
        for size in (1, 2):
            B = root(case, size)
            probe(case, B)
            for x, S in B.extend(5):
                if contact(S.t, S.e):
                    continue
                side, _ = targets(case, S)(x)
                if size == 1 and side == "S":
                    R[f"{case}-1"].add(S.encode())
                if side != "R":
                    continue
                for y, T in S.extend(5 if size == 1 else 6):
                    if contact(T.t, T.e):
                        continue
                    f = targets(case, T)
                    _, i = f(x)
                    s, j = f(y)
                    if size == 1:
                        if s != "R":
                            continue
                        code = 3
                    elif s == "S":
                        code = 8 if i < j else 9
                    else:
                        code = 6 if s == "L" else 7
                    R[f"{case}-{code}"].add(T.encode())
    return R


trees = {
    fam: group
    for section in ["section_1", "section_3_8_9", "section_6_7"]
    for fam, group in pr[section].items()
}


def check_roots():
    R = roots()
    assert R.keys() == trees.keys()
    for fam, group in trees.items():
        assert R[fam] == group.keys(), (
            fam,
            len(R[fam]),
            len(group),
            R[fam] - group.keys(),
            group.keys() - R[fam],
        )
    print(
        "Independent pre-probe construction matched",
        3 + sum(map(len, R.values())),
        "roots",
        flush=True,
    )


leaves = []
deferred = set()


def slot(M, i):
    return [j for j, t in enumerate(M.t) if not t][i]


def fields(v):
    if "observe" in v:
        return "query", v["observe"]
    if "gap" in v:
        return "peek", v["gap"]
    k = v["kind"]
    if k == "observe":
        return "query", v["endpoint"]
    if k == "gap_peek":
        return "peek", v["gap_index"]
    assert k == "impossible_adjacent" or k == "terminal_3run_n5"
    return k, 0


def check(M, v):
    if v is None:
        stats["null"] += 1
        return True
    if isinstance(v, list):
        word(M, v)
        return False
    if v == "impossible":
        assert contact(M.t, M.e)
        return False
    if v.get("kind") == "leaf":
        i = str(len(leaves))
        leaves.append(v)
        cost, slack = word(M, v["cuts"], True)
        assert slack == v["slack"]
        assert (i in main) == (cost < 0)
        if cost < 0:
            assert cost == -1
            stats["deficient"] += 1
            fail = check(M, main[i])
            if fail:
                deferred.add(id(v))
                stats["partial"] += 1
            return fail
        word(M, v["cuts"])
        return False
    tag, target = fields(v)
    fail = False
    if tag == "query":
        x = M.names[target]
        children = {q.encode(): q for _, q in M.extend(x)}
        assert children and children.keys() == v["children"].keys()
        for k in sorted(children):
            fail |= check(children[k], v["children"][k])
    elif tag == "peek":
        for k, L in M.peek(slot(M, target), v["side"]):
            fail |= check(L, v[k])
    elif tag == "impossible_adjacent":
        assert contact(M.t, M.e)
    else:
        assert (
            M.closed
            and M.encode()
            == Model([(0,), (1, 2), (3, 4)], {(0, 2), (0, 4), (1, 3)}, 1).encode()
        )
    if fail:
        deferred.add(id(v))
    return fail


def verify_plans():
    for k in ["3", "8", "9"]:
        assert not check(root(int(k), 0), pr["empty_Y"][k])
    for f, G in sorted(trees.items()):
        for k, v in sorted(G.items()):
            if check(decode(k), v.get("tree", v)):
                assert f in ("3-1", "9-1")
    assert len(main) == stats["deficient"] == 386
    deferred.add(id(None))
    print("Original leaves", len(leaves), dict(stats), flush=True)
    for table in [joint, last]:
        for k, v in table.items():
            if v is not None:
                assert not check(decode(k), v)
            else:
                assert table is joint
    print(
        "All word checks",
        dict(stats),
        "minimum saving if skipping handoff",
        minimum,
        flush=True,
    )


if __name__ == "__main__":
    check_roots()
    verify_plans()


# Global models remember all observations, local models remember only the
# facts available in the branch being read. Labels persist across both.
def project(L, U, x, y):
    t = L.t[:]
    if y not in L.names:
        run = U.at(y)
        seen = set(ids(U.t[: U.t.index(run)]))
        i = max(i for i, u in enumerate(t) if u and u[0] in seen) + 1
        assert not t[i]
        t[i : i + 1] = [(), run, ()]
    e = L.e | {pair(x, y)}
    shape = classify(t, e)
    assert shape >= 0
    return Model(t, e, shape)


def reveals(L, U, x, avoid=None):
    # When retrying we must take the other external neighbor. If we
    # already know an eligible choice we can take it immediately.
    known = U.neighbors(x) - L.neighbors(x) - {avoid}
    if known:
        y = min(known)
        yield y, U
    elif len(U.neighbors(x)) + len(U.at(x)) < 3:
        yield from U.extend(x)


def visible_end(L, U, g, side):
    # Locate a local gap in the more specific full picture, peel off
    # any unknown leading or trailing portion and return the first run.
    pos = slot(L, g)
    a = U.t.index(L.t[pos - 1]) + 1
    b = U.t.index(L.t[pos + 1]) if pos + 1 < len(L.t) else len(U.t)
    assert a <= b
    if a == b:
        yield "empty", Model(L.t[:pos] + L.t[pos + 1 :], L.e), U
        return
    i = a if side == "top" else b - 1
    if U.t[i]:
        poss = [(U.t[i], U)]
    else:
        poss = []
        for kind, V in U.peek(i, side):
            if kind == "empty":
                yield from visible_end(L, V, g, side)
            else:
                poss.append((V.t[i if side == "top" else i + 1], V))
    for u, V in poss:
        piece = [u, ()] if side == "top" else [(), u]
        yield (
            ("singleton" if len(u) == 1 else "block"),
            Model(L.t[:pos] + piece + L.t[pos + 1 :], L.e),
            V,
        )


leafindex = {id(v): str(i) for i, v in enumerate(leaves)}


def record_peek(L, G, V, g, side, kind):
    # Reconstruct only the facts deduced by the current H trial. There
    # may be additional facts in V from the first, failed H trial.
    i = slot(L, g)
    a = G.t.index(L.t[i - 1]) + 1
    b = G.t.index(L.t[i + 1]) if i + 1 < len(L.t) else len(G.t)
    t = G.t[:]
    if kind == "empty":
        assert not any(t[a:b])
        t[a:b] = []
    else:
        start = V.t.index(L.t[i - 1]) + 1
        end = V.t.index(L.t[i + 1]) if i + 1 < len(L.t) else len(V.t)
        item = V.t[start if side == "top" else end - 1]
        assert item
        # A leading/trailing optional gap shrinks as soon as the
        # boundary token is known to be there.
        if item in t:
            if side == "top":
                assert not any(t[a : t.index(item)])
                t[a : t.index(item)] = []
            else:
                assert not any(t[t.index(item) + 1 : b])
                t[t.index(item) + 1 : b] = []
        else:
            assert not t[a if side == "top" else b - 1]
            t.insert(a if side == "top" else b, item)
    return Model(t, G.e, G.closed)


index = {}


def relevant(v, L, U, x, avoid=None):
    if allowed is None:
        yield from reveals(L, U, x, avoid)
        return
    if id(v) not in index:
        options = set()
        # A failed continuation is possible only at these local addresses.
        for y, Q in L.extend(x):
            if id(v["children"][Q.encode()]) not in allowed:
                continue
            assert y not in L.names
            run = Q.at(y)
            options.add((Q.t.index(run) - 1, len(run), run.index(y)))
        index[id(v)] = options
    # In a globally known slot, the destination may be an existing
    # run invisibly located in that local gap, or a newly revealed run.
    existing = U.neighbors(x) - L.neighbors(x) - {avoid}
    if existing:
        yield min(existing), U
        return
    if len(U.neighbors(x)) + len(U.at(x)) >= 3:
        return
    top = max(U.names) + 1
    for i, w, side in index[id(v)]:
        assert not L.t[i]
        start = U.t.index(L.t[i - 1]) + 1
        end = U.t.index(L.t[i + 1]) if i + 1 < len(L.t) else len(U.t)
        for k in range(start, end):
            if len(U.t[k]) == w:
                y = U.t[k][side]
                if y in U.neighbors(x):
                    continue
                e = U.e | {pair(x, y)}
                c = classify(U.t, e)
                if c >= 0:
                    yield y, Model(U.t, e, c)
            elif not U.t[k]:
                t = U.t[:k] + [(), tuple(range(top, top + w)), ()] + U.t[k + 1 :]
                yield top + side, Model(t, U.e | {pair(x, top + side)})


def failures(v, L, U, G, trace=()):
    if allowed is not None and id(v) not in allowed:
        return
    trace = trace + (id(v),)
    if id(v) not in deferred or contact(U.t, U.e):
        return
    if v is None:
        yield U, G, trace
        return
    if v.get("kind") == "leaf":
        yield from failures(main[leafindex[id(v)]], L, U, G, trace)
        return
    tag, target = fields(v)
    if tag == "peek":
        for k, M, V in visible_end(L, U, target, v["side"]):
            J = record_peek(L, G, V, target, v["side"], k)
            yield from failures(v[k], M, V, J, trace)
        return
    assert tag == "query"
    x = L.names[target]
    twice = len(L.at(x)) == 1 and not L.neighbors(x)

    def follow(V, y, J, history):
        M = project(L, V, x, y)
        return failures(v["children"][M.encode()], M, V, project(J, V, x, y), history)

    for y, V in relevant(v, L, U, x):
        for W, K, T in follow(V, y, G, trace):
            if not twice:
                yield W, K, T
                continue
            for z, Q in relevant(v, L, W, x, y):
                assert z != y
                yield from follow(Q, z, K, T)


allowed = None


def verify_deferrals():
    global allowed
    first_keys = set()
    last_keys = set()

    def missed(B, U, h, case):
        L = project(B, U, 5, h)
        n = trees[f"{case}-1"][L.encode()]["tree"]
        for M, G, trace in failures(n, L, U, L):
            key = G.encode()
            first_keys.add(key)
            if joint[key] is None:
                yield M, trace

    counts = Counter()
    # Enumerate failed H trials BEFORE adding any knowledge about
    # a second H. Every genuinely deferred trial must follow one of
    # these traces. This removes paths that can only hit paid plans.
    replayed = {}
    on_trace = set()
    for case in [3, 8, 9]:
        B = root(case, 1)
        for h, U in B.extend(5):
            if contact(U.t, U.e) or targets(case, U)(h)[0] != "S":
                continue
            for M, trace in missed(B, U, h, case):
                on_trace.update(trace)
                signature = (
                    case,
                    M.encode(),
                    tuple(M.names.index(x) for x in range(6)),
                    M.names.index(h),
                )
                replayed[signature] = (case, B, M, h)
    assert first_keys == joint.keys()
    print(
        "Single H trials",
        len(first_keys),
        "distinct marked failures",
        len(replayed),
        flush=True,
    )
    allowed = on_trace
    for case, B, M, h in replayed.values():
        for z, V in reveals(B, M, 5, h):
            assert z != h
            if len(V.at(z)) == 2:
                last_keys.add(V.encode())
                counts["block"] += 1
            elif not contact(V.t, V.e):
                assert targets(case, V)(z)[0] == "S"
                for W, trace in missed(B, V, z, case):
                    last_keys.add(W.encode())
                    counts["singleton"] += 1
        print(
            "Replaying the neighbor choice for case",
            case,
            "cumulative keys",
            len(last_keys),
            flush=True,
        )
    print(
        "Deferred views reconstructed by trying the other neighbor",
        len(first_keys),
        len(last_keys),
        dict(counts),
    )
    for keys, plans in ((first_keys, joint), (last_keys, last)):
        print(
            "Missing keys", len(keys - plans.keys()), "unused", len(plans.keys() - keys)
        )
        assert not keys - plans.keys()
        assert all(contact(decode(k).t, decode(k).e) for k in plans.keys() - keys)
    print("All reachable deferrals covered")


if __name__ == "__main__":
    verify_deferrals()
