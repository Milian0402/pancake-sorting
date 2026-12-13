"""Exploratory coefficient. No code in the sorter depends on this file."""

from pathlib import Path
import csv, gzip, json, sys
from collections import Counter

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE / "base"))
import check_pancake as chk
from verify21 import measure
from finish import sorter
from replay21 import stack, numbers, apply, execute_symbolic_cuts, maximal_runs

weight = (71, 94, 44)


def margin(m):
    a, b, d = m
    return 71 * a + 94 * b - 44 * d


def replay(s, word):
    key = chk.key(s)
    t, e, _ = s
    p = stack(key, tries=500)
    assert p is not None
    r = maximal_runs(p)
    slices = []
    j = 0
    for v in t:
        size = 1 if v else 3
        slices.append(list(range(j, j + size)))
        j += size
    assert j == len(r)
    vals = [x for u, ids in zip(t, slices) if u for x in r[ids[0]]]
    assert all((vals[x] - vals[y]) % len(p) in (1, len(p) - 1) for x, y in e)
    moves = execute_symbolic_cuts(r, t, set(e), slices, word)
    assert len(moves) == len(word)
    a, b, _ = numbers(p)
    x, y, _ = numbers(apply(p, moves))
    assert a + b > x + y and margin((a - x, b - y, len(moves))) >= 0


def check(s, v, stats):
    if v == "impossible":
        assert chk.adjacent(*chk.unpack(s))
        stats["excluded"] += 1
    elif isinstance(v, list):
        m = measure(s, v)
        assert v and m[0] + m[1] > 0 and margin(m) >= 0
        stats["words"] += 1
        if not chk.adjacent(*chk.unpack(s)):
            replay(s, v)
            stats["replays"] += 1
    elif "gap" in v:
        assert set(v) == {"gap", "side", "empty", "singleton", "block"}
        for name, q in chk.peek(s, v["gap"], v["side"]):
            check(q, v[name], stats)
    else:
        assert set(v) == {"observe", "children"}
        cs = chk.observe(s, v["observe"])
        assert cs and {chk.key(q) for q in cs} == v["children"].keys()
        for q in cs:
            check(q, v["children"][chk.key(q)], stats)


if __name__ == "__main__":
    chk.check(sorter.cert)
    stats = Counter()
    left = [["leaf", "family", "delta_S", "delta_B", "flips", "shortfall", "key"]]
    plans = json.load(gzip.open(HERE / "plans71.json.gz"))
    oldset = set(plans)
    counts = Counter()
    for i, (fam, s, v) in enumerate(chk.paths):
        if str(i) in plans:
            check(s, plans.pop(str(i)), stats)
        else:
            m = measure(s, v["cuts"])
            if margin(m) < 0:
                counts[fam] += 1
                left.append([i, fam, *m, -margin(m), chk.key(s)])
            else:
                check(s, v["cuts"], stats)
    assert not plans and len(left) == 44 and len(chk.paths) == 3453
    if "--write" in sys.argv:
        with (HERE / "open71.csv").open("w", newline="") as f:
            csv.writer(f, lineterminator="\n").writerows(left)
    assert list(csv.reader((HERE / "open71.csv").open())) == [
        [str(x) for x in row] for row in left
    ]
    print("Replacements", len(oldset), "open", len(left) - 1, counts)
    print("Remaining by deficit", Counter(row[5] for row in left[1:]))
    print("Checked word totals", dict(stats))
