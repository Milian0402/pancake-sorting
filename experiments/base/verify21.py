"""Finite verifier for the 21/13 replacements. Python 3.11+, no search code."""

from collections import Counter, defaultdict
from itertools import product
from math import factorial
import gzip, json, hashlib
import check_pancake as chk
from check_pancake import canonical, key, unpack, bond, counts, degree_info, adjacent
from finish import HOME, sorter, tiny

stats = Counter()


def state(k):
    ts, es, c = json.loads(k)
    return tuple(tuple(t) if t else None for t in ts), tuple(tuple(e) for e in es), c


def load():
    with gzip.open(HOME / "repairs.json.gz", "rt") as f:
        return json.load(f)


def measure(s, cuts):
    parts, e = unpack(s)
    groups = chk.replay(parts, e, cuts)
    a, b = counts(parts)
    u, v = counts(groups)
    return a - u, b - v, len(cuts)


def pay(s, cuts):
    ds, db, d = measure(s, cuts)
    c = ds + db
    r = 21 * ds + 28 * db - 13 * d
    assert d > 0 and c >= 1 and r >= 0
    a, b = counts(unpack(s)[0])
    # New episodes start only with S - 3B >= 10, B >= 1.
    minimum = max(a + b, 10 + 4 * max(1, b))
    # If we land below the handoff range, enough extra joins must occur.
    safe = r + 14 * max(0, minimum - c - 5)
    assert safe >= 27, (s, c, safe)
    stats["words"] += 1
    if adjacent(*unpack(s)):
        stats["words ruled out by adjacency"] += 1
    stats["tight"] += int(r == 0)
    stats["max cuts"] = max(stats["max cuts"], d)
    stats["max joins"] = max(stats["max joins"], c)
    stats["least skip margin"] = min(stats.get("least skip margin", 10**6), safe)


def check_plan(s, v, openings=None):
    if v is None:
        assert openings is not None
        openings.append(s)
    elif v == "impossible":
        assert adjacent(*unpack(s))
        stats["excluded"] += 1
    elif isinstance(v, list):
        pay(s, v)
    elif "gap" in v:
        assert set(v) == {"gap", "side", "empty", "singleton", "block"}
        stats["peeks"] += 1
        for k, q in chk.peek(s, v["gap"], v["side"]):
            check_plan(q, v[k], openings)
    else:
        assert set(v) == {"observe", "children"}
        stats["observations"] += 1
        qs = chk.observe(s, v["observe"])
        assert set(v["children"]) == {key(q) for q in qs}
        for q in qs:
            check_plan(q, v["children"][key(q)], openings)


def flat(p):
    return [x for t in p if t for x in t]


def formal(p, e):
    shape = degree_info(p, e)[1]
    assert shape != "proper"
    return canonical(p, e, shape == "closed")


def insert(p, i, seq):
    return p[:i] + seq + p[i + 1 :]


def see(p, e, x, fresh):
    """Keep provenance on each possible destination, checking against the base enumerator."""
    assert fresh > max(flat(p))
    answers = []
    for t in p:
        if not t or x in t:
            continue
        for y in t:
            if y not in degree_info(p, e)[0] or bond(x, y) in e:
                continue
            u = e | {bond(x, y)}
            if degree_info(p, u)[1] != "proper":
                answers.append((p, u, t, y))
    for j, t in enumerate(p):
        if t:
            continue
        for new in [(fresh,), (fresh, fresh + 1), (fresh + 1, fresh)]:
            answers.append(
                (insert(p, j, [None, new, None]), e | {bond(x, fresh)}, new, fresh)
            )
    actual = chk.observe(formal(p, e), flat(p).index(x))
    assert {formal(q, f) for q, f, _, _ in answers} == actual
    return answers


def inspect(p, e, g, side, fresh):
    j = [i for i, t in enumerate(p) if not t][g]
    for k, s in chk.peek(formal(p, e), g, side):
        t = {"empty": None, "singleton": (fresh,), "block": (fresh, fresh + 1)}[k]
        q = insert(p, j, [] if not t else [t, None] if side == "top" else [None, t])
        assert formal(q, e) == s
        yield k, q, t


def overlap(left, right, shared, choice):
    """All compatible ordered interleavings. Only labels below shared are fixed.
    The two selected destinations must be different. Both orders are tested by callers.
    """
    a, ea = left
    b, eb = right
    assert [t for t in a if t and min(t) < shared] == [
        t for t in b if t and min(t) < shared
    ]
    assert all(max(t) < shared or min(t) >= shared for t in a + b if t)
    offset = 1 + max(flat(a) + flat(b))

    def walk(i, j, p, m):
        ga = i < len(a) and a[i] is None
        gb = j < len(b) and b[j] is None
        if ga and gb:
            p = p + [None]
        u, v = i + ga, j + gb
        if u == len(a) and v == len(b):
            if m[choice] == choice:
                return
            if choice in (6, 70) and p.index((choice,)) > p.index((m[choice],)):
                return
            edges = ea | {bond(m[x], m[y]) for x, y in eb}
            links = edges | {bond(*t) for t in p if t and len(t) == 2}
            assert len(links) == len(edges) + sum(bool(t and len(t) == 2) for t in p)
            deg = Counter(x for l in links for x in l)
            if max(deg.values()) > 2:
                return
            shape = degree_info(p, edges)[1]
            if shape == "proper":
                return
            if shape == "closed":
                p = [t for t in p if t]
            if adjacent(p, edges):
                return
            yield p, edges
            return
        if u < len(a) and v < len(b):
            t, w = a[u], b[v]
            if len(t) == len(w) and (t == w or min(t) >= shared and min(w) >= shared):
                yield from walk(u + 1, v + 1, p + [t], m | dict(zip(w, t)))
        if ga and v < len(b) and min(b[v]) >= shared:
            t = tuple(offset + x for x in b[v])
            yield from walk(i, v + 1, p + [t], m | dict(zip(b[v], t)))
        if gb and u < len(a) and min(a[u]) >= shared:
            yield from walk(u + 1, j, p + [a[u]], m)

    yield from walk(0, 0, [], {})


def views(p, e, plan):
    # The first choice X -> T has already named T=70. Peek at Z.
    failures = []
    assert "gap" in plan
    for k, q, t in inspect(p, e, plan["gap"], plan["side"], 71):
        child = plan[k]
        holes = []
        check_plan(formal(q, e), child, holes)
        if not holes:
            continue
        if not t:
            assert child is None
            failures.append((q, e))
            continue
        assert "observe" in child
        z = flat(q)[child["observe"]]
        assert z in t
        candidates = []
        for r, f, w, y in see(q, e, z, 73):
            sub = child["children"][key(formal(r, f))]
            if sub is None:
                # The destination of every failed Z choice is a fresh run.
                assert y == 73
                candidates.append((r, f))
        assert {formal(*c) for c in candidates} == set(holes)
        assert len(holes) == sum(v is None for v in child["children"].values())
        if len(t) == 2:
            failures.extend(candidates)
        else:
            for a, b in product(candidates, repeat=2):
                failures.extend(overlap(a, b, 73, 73))
    return failures


def label_root(s, case):
    # Named in physical order except that H has the permanent label 6.
    a, b, _, _, _ = chk.hard(case)
    core = [a, None, b, (3,), None, (4, 5), None]
    assert case in (3, 9)
    E = {(0, 2), (0, 5)} if case == 3 else {(0, 5), (1, 2)}
    opts = []
    for j, t in enumerate(core):
        if t is None:
            p = insert(core, j, [None, (6,), None])
            if canonical(p, E | {(3, 6)}) == s:
                opts.append((p, E | {(3, 6)}))
    assert len(opts) == 1
    return opts[0]


def leaf_ids(n):
    if n["kind"] == "leaf":
        yield id(n)
    elif n["kind"] == "observe":
        for v in n["children"].values():
            yield from leaf_ids(v)
    elif n["kind"] == "gap_peek":
        for k in ("empty", "singleton", "block"):
            yield from leaf_ids(n[k])


def level_one(cert, partial):
    visited = set()
    for fam, group in cert["section_1"].items():
        for k, item in group.items():
            root = item["tree"]
            if not set(leaf_ids(root)) & partial.keys():
                continue
            case = int(fam[0])
            p, e = label_root(state(k), case)
            assert root["kind"] == "gap_peek"
            for label, q, X in inspect(p, e, root["gap_index"], root["side"], 10):
                n = root[label]
                if not set(leaf_ids(n)) & partial.keys():
                    continue
                assert (
                    X == (10,)
                    and n["kind"] == "observe"
                    and flat(q)[n["endpoint"]] == 10
                )
                failed = []
                for r, f, t, y in see(q, e, 10, 70):
                    leaf = n["children"][key(formal(r, f))]
                    if id(leaf) not in partial:
                        continue
                    assert t == (70,) and y == 70 and leaf["kind"] == "leaf"
                    visited.add(id(leaf))
                    failed.extend(views(r, f, partial[id(leaf)]))
                for a, b in product(failed, repeat=2):
                    for z in overlap(a, b, 70, 70):
                        yield case, z
    assert visited == partial.keys()


def last_level(holes):
    for case, zs in holes.items():
        for p, e in zs:
            assert (3, 6) in e and (3,) in p
            assert sum(3 in link for link in e) == 1
            for q, f, t, y in see(p, e, 3, max(flat(p)) + 1):
                if len(t) == 2:
                    yield "block", formal(q, f)
                elif y < 6:
                    assert adjacent(q, f)
                else:
                    assert y != 6
        for a, b in product(zs, repeat=2):
            for p, e in overlap(a, b, 6, 6):
                yield "singleton", formal(p, e)


def check():
    assert (
        hashlib.sha256(
            (HOME / "certificates" / "standalone_13_8_certificate.json").read_bytes()
        ).hexdigest()
        == "27863ede028ab09af0557aa063189b7ef305992ccc911ffbf3711a96251fe32e"
    )
    chk.check(sorter.cert)
    first, second, third = load()
    deficient = set()
    partial = {}
    for i, (fam, s, n) in enumerate(chk.paths):
        a, b, d = measure(s, n["cuts"])
        if 21 * a + 28 * b >= 13 * d:
            pay(s, n["cuts"])
            continue
        assert (a, b, d) == (5, -1, 6)
        deficient.add(str(i))
        holes = []
        v = first[str(i)]
        check_plan(s, v, holes)
        if holes:
            partial[id(n)] = v
            stats["deferred child positions"] += len(holes)
    assert deficient == first.keys()
    print(
        "Deficient PR leaves",
        len(deficient),
        "requiring both choices",
        len(partial),
        flush=True,
    )
    seen = set()
    holes = defaultdict(list)
    # The next traversal rechecks parts of the nine partial trees to mark names.
    original_counts = stats.copy()
    for case, z in level_one(sorter.cert, partial):
        s = formal(*z)
        k = key(s)
        if second[k] is None:
            # Retain ALL marked versions, even for an identical unmarked key.
            holes[case].append(z)

        seen.add(k)
    assert seen == second.keys(), (len(seen), len(second))
    stats.clear()
    stats.update(original_counts)
    for k, v in second.items():
        if v is not None:
            check_plan(state(k), v)
    print(
        "Joint states",
        len(seen),
        "deferred keys",
        sum(v is None for v in second.values()),
        "deferred marked views",
        {k: len(v) for k, v in holes.items()},
        flush=True,
    )
    seen = set()
    kinds = Counter()
    for kind, s in last_level(holes):
        k = key(s)
        if k not in seen:
            check_plan(s, third[k])
            seen.add(k)
            kinds[kind] += 1
    assert seen == third.keys(), (len(seen), len(third))
    print("Final joint states", len(seen), dict(kinds))
    print("Checked plans in the three tables and unchanged leaves", dict(stats))
    for n in range(1, 9):
        table = tiny(n)
        assert len(table) == factorial(n)
        for t in table:
            u = t
            for _ in range((21 * n - 6) // 13):
                k = table[u]
                if not k:
                    break
                assert 2 <= k <= n
                u = u[:k][::-1] + u[k:]
            assert u == tuple(range(n))
    print("Tiny inputs passed. All finite replacement checks passed.")


if __name__ == "__main__":
    check()
