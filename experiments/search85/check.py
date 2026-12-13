"""Recompute the original open set, check full plans, and verify the alternative.
Standard Python 3.11+. Run from any directory. Search libraries are unnecessary.
"""

from pathlib import Path
import sys, csv, gzip, json, argparse
from collections import Counter, defaultdict

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "base"))
import check_pancake as chk
from verify21 import state, measure, key, unpack
from replay21 import records
from frontier import verify8

if not __debug__:
    raise SystemExit("Enable assertions")
W = (8, 11, 5)
V = (16, 21, 10)


def margin(m, w):
    a, b, d = m
    return w[0] * a + w[1] * b - w[2] * d


def blocked(s):
    t, e, c = s
    # Test every first cut, and then direct joins along disjoint known matching edges.
    stack = tuple(z if z else (-1, -1) for z in t)

    def flip(p, k):
        return tuple(v[::-1] for v in reversed(p[:k])) + p[k:]

    def rec(p, used):
        x = p[0][0]
        if x < 0 or x in used:
            return False
        for i, v in enumerate(p[1:], 1):
            y = v[0]
            if y < 0 or y in used or chk.bond(x, y) not in e:
                continue
            if x == 0 or y == 0:
                return True
            if v[0] == v[1] and p[0][0] == p[0][1] and rec(flip(p, i), used | {x, y}):
                return True
        return False

    return not any(rec(flip(stack, k), set()) for k in range(1, len(stack) + 1))


def tree_class(s):
    # A vertex for each named run. Physical edge endpoints retain their facing.
    t, e, closed = s
    vertices = [u for u in t if u]
    blocks = [u for u in vertices if u[0] != u[1]]
    if closed or len(blocks) != 2 or t[-1] is not None:
        return ""
    owner = {x: v for v in vertices for x in v}
    edges = list(e) + [(x[1], y[0]) for x, y in zip(t, t[1:]) if x and y]

    def reach(omit):
        seen = {t[0]}
        while True:
            count = len(seen)
            for x, y in edges:
                if x in omit or y in omit:
                    continue
                if owner[x] in seen or owner[y] in seen:
                    seen.update([owner[x], owner[y]])
            if count == len(seen):
                return seen

    if len(edges) != len(vertices) - 1 or len(reach(set())) != len(vertices):
        return ""
    a, b = blocks
    if t[0] == (0, 0) and (0, a[1]) in e and (0, b[1]) in e:
        return "top singleton"
    if t[0] == a and (0, b[1]) in e:
        if all(v == a or v[0] >= b[0] for v in reach({a[1], b[0]})):
            assert blocked(s)
            return "top block, interval"
        if blocked(s):
            return "top block, matching"
    return ""


def physical(s, cuts, w):
    from test21 import stack
    from finish import maximal_runs, apply
    from pinned.pancake_13_8_sorter import execute_symbolic_cuts

    t, e, _ = s
    p = stack(key(s), tries=500)
    assert p is not None
    r = maximal_runs(p)
    slices = []
    i = 0
    for v in t:
        size = 1 if v else 3
        slices.append(list(range(i, i + size)))
        i += size
    assert len(r) == i
    vals = [x for v, j in zip(t, slices) if v for x in r[j[0]]]
    assert all((vals[x] - vals[y]) % len(p) in (1, len(p) - 1) for x, y in e)

    def score(runs):
        return sum(w[0] if len(a) == 1 else w[1] for a in runs)

    moves = execute_symbolic_cuts(r, t, set(e), slices, cuts)
    assert len(moves) == len(cuts) and all(1 <= k <= len(p) for k in moves)
    q = maximal_runs(apply(p, moves))
    assert len(q) < len(r) and score(r) - score(q) >= w[2] * len(moves)


def checkplan(s, v, w, stats, phys, depth=0):
    if v == "impossible":
        assert chk.adjacent(*unpack(s))
        stats["excluded"] += 1
    elif isinstance(v, list):
        m = measure(s, v)
        assert m[0] + m[1] > 0 and m[2] > 0 and margin(m, w) >= 0
        stats["words"] += 1
        stats["longest"] = max(stats["longest"], m[2])
        stats["deepest"] = max(stats["deepest"], depth)
        if phys and not chk.adjacent(*unpack(s)):
            physical(s, v, w)
            stats["physical"] += 1
    elif "gap" in v:
        assert set(v) == {"gap", "side", "empty", "singleton", "block"}
        for k, q in chk.peek(s, v["gap"], v["side"]):
            checkplan(q, v[k], w, stats, phys, depth + 1)
    else:
        assert set(v) == {"observe", "children"}
        cs = chk.observe(s, v["observe"])
        assert cs and {key(q) for q in cs} == v["children"].keys()
        for q in cs:
            checkplan(q, v["children"][key(q)], w, stats, phys, depth + 1)


def read(name):
    return json.load(gzip.open(HERE / name, "rt"))


def output(name, rows, write):
    if write:
        with (HERE / name).open("w", newline="") as f:
            csv.writer(f, lineterminator="\n").writerows(rows)
    with (HERE / name).open(newline="") as f:
        assert list(csv.reader(f)) == [[str(x) for x in row] for row in rows]


def run(write=False, phys=False):
    bad = defaultdict(list)
    n = 0
    for s, cuts in records():
        if chk.adjacent(*unpack(s)):
            continue
        n += 1
        m = measure(s, cuts)
        if margin(m, W) < 0:
            bad[key(s)].append((m, cuts))
    base = read("../base/next8.json.gz")
    assert set(bad) == set(base)
    keys = sorted(k for k, v in base.items() if v is None)
    assert (n, len(bad), sum(map(len, bad.values())), len(keys)) == (
        99270,
        11679,
        12025,
        3218,
    )
    for k, v in base.items():
        if v is not None:
            verify8(state(k), v)
    obj = read("plans.json.gz")
    assert set(obj) == {"hunt", "half8", "transfers"}

    def plan(name):
        d = obj[name]
        assert all(str(int(i)) == i for i in d)
        return {int(i): v for i, v in d.items()}

    new, alt, extras = map(plan, ["hunt", "half8", "transfers"])
    assert set(new) | set(extras) <= set(range(len(keys)))
    print(
        "Baseline",
        n,
        "word occurrences,",
        len(bad),
        "distinct deficits,",
        len(keys),
        "original open inputs.",
        flush=True,
    )
    stats = Counter()
    other = Counter()
    classes = Counter()
    unresolved = Counter()
    rows = [
        [
            "index",
            "links",
            "original_8_11_5",
            "tree_obstruction",
            "alternative_16_21_10",
            "key",
        ]
    ]
    auto = 0
    for i, k in enumerate(keys):
        s = state(k)
        label = tree_class(s)
        if label:
            classes[label] += 1
            assert i not in new
        if i in new:
            checkplan(s, new[i], W, stats, phys)
        else:
            unresolved[len(s[1])] += 1
        if all(margin(m, V) >= 0 for m, cuts in bad[k]):
            auto += 1
            assert i not in extras
            alt_label = "old word"
        elif i in extras:
            checkplan(s, extras[i], V, other, phys)
            alt_label = "replacement"
        else:
            alt_label = "open"
        if label:
            assert alt_label == "old word"
        rows.append(
            [i, len(s[1]), "verified" if i in new else "open", label, alt_label, k]
        )
    output("original-3218.csv", rows, write)
    print(
        "Original budget. New repairs",
        len(new),
        "total repaired",
        len(bad) - sum(unresolved.values()),
        "remaining",
        sum(unresolved.values()),
        sorted(unresolved.items()),
    )
    print("New plans", dict(stats), "obstruction", dict(classes))
    print(
        "Alternative on original 3218 only.",
        auto,
        "old words,",
        len(extras),
        "new repairs,",
        len(keys) - auto - len(extras),
        "open.",
        dict(other),
        flush=True,
    )
    # This is a separate restart at the original 3453 PR leaves.
    required = {}
    stats = Counter()
    left = Counter()
    for i, (fam, s, v) in enumerate(chk.paths):
        if chk.adjacent(*unpack(s)):
            continue
        m = measure(s, v["cuts"])
        if margin(m, V) < 0:
            required[i] = (fam, s, m)
    assert (
        len(chk.paths) == 3453 and len(required) == 1313 and set(alt) <= set(required)
    )
    rows = [["leaf", "family", "delta_S", "delta_B", "flips", "key"]]
    for i, (fam, s, m) in required.items():
        if i in alt:
            checkplan(s, alt[i], V, stats, phys)
        else:
            rows.append([i, fam, *m, key(s)])
            left[fam] += 1
    output("alternative-open.csv", rows, write)
    print(
        "Restart at 3453 ordinary leaves.",
        len(required),
        "deficits,",
        len(alt),
        "verified repairs,",
        sum(left.values()),
        "remaining.",
    )
    print("Remaining by family", sorted(left.items()))
    print("Alternative plans", dict(stats))


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("--write", action="store_true", help="regenerate the CSV indexes")
    p.add_argument(
        "--physical",
        action="store_true",
        help="also try every new word on a constructed stack",
    )
    args = p.parse_args()
    run(args.write, args.physical)
