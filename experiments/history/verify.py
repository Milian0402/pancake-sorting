"""Replay the finish table independently on the smallest realization of each
block, then check the lifting code with longer runs and every possible split.
Also verify the partial, separate search for a smaller leading coefficient.
"""

import sys
from pathlib import Path

sys.path.append(str(Path(__file__).resolve().parents[1] / "base"))

from collections import Counter
import json
import random
from itertools import permutations
import check_pancake as chk
from shorter import HOME, plans, sort, sorter, key_and_lengths, apply
from pinned.pancake_13_8_sorter import maximal_runs

if not __debug__:
    sys.exit("Assertions required")
chk.check(sorter.cert)


def drops(st, cuts):
    parts, e = chk.unpack(st)
    assert cuts
    final = chk.replay(parts, e, cuts)
    s, b = chk.counts(parts)
    a, c = chk.counts(final)
    assert a + c < s + b
    return s - a, b - c, len(cuts)


def validate_finishes():
    seen = set()
    num = Counter()
    for i, (fam, st, node) in enumerate(chk.paths):
        if node["slack"] >= 6:
            continue
        parts, e = chk.unpack(st)
        out = [w for w in chk.replay(parts, e, node["cuts"]) if w[0] >= 0]
        if len(out) != 1:
            continue
        cycle = out[0]
        pos = {x: j for j, x in enumerate(cycle)}
        m = len(cycle)
        assert all((pos[u] - pos[v]) % m in (1, m - 1) for u, v in e)
        tracked = [t for t in parts if t]
        flat = [x for t in tracked for x in t]
        assert len(flat) == m and set(flat) == set(pos)
        raw = [pos[x] for x in flat]
        if len(maximal_runs(raw)) != len(tracked):
            continue
        num["input leaves"] += 1
        s, b = chk.counts(tracked)
        phi = 13 * s + 17 * b
        # Both endpoints of each long run are retained. The rotation that
        # cuts the pair represents every possible split of that long run.
        for sign in (-1, 1):
            for rot in range(m):
                raw = [(sign * pos[x] + rot) % m for x in flat]
                runs = maximal_runs(raw)
                assert [len(r) for r in runs] == [len(t) for t in tracked]
                k, sizes = key_and_lengths(runs)
                seen.add(k)
                num["orientation and cut choices"] += 1
                word, free = json.loads(k)
                assert len(word) == len(sizes)
                assert sorted(map(abs, word)) == list(range(1, len(word) + 1))
                assert len(free) == s
                moves = plans[k]
                assert 8 * len(moves) <= phi + 9
                for cut in moves:
                    assert 1 <= cut <= len(word)
                    word[:cut] = [v if v in free else -v for v in reversed(word[:cut])]
                assert word == list(range(1, len(word) + 1))
                # Test substitution by expanding the two ends of each block
                # independently. Singletons get exactly one value.
                singles = {t[0] for t in tracked if len(t) == 1}
                for scale in (0, 1, 2):
                    lengths = [0] * m
                    for x in flat:
                        label = (sign * pos[x] + rot) % m
                        lengths[label] = (
                            1
                            if x in singles or not scale
                            else 2 + (x + scale * label) % 7
                        )
                    intervals = []
                    v = 0
                    for length in lengths:
                        intervals.append(list(range(v, v + length)))
                        v += length
                    expanded = []
                    for run in runs:
                        forward = len(run) == 1 or (run[1] - run[0]) % m == 1
                        for z in run:
                            expanded.extend(intervals[z][:: 1 if forward else -1])
                    rr = maximal_runs(expanded)
                    key, sz = key_and_lengths(rr)
                    assert key == k
                    direct = []
                    for cut in moves:
                        direct.append(sum(sz[:cut]))
                        sz[:cut] = reversed(sz[:cut])
                    assert apply(expanded, direct) == list(range(v))
                    assert len(sort(expanded)) <= len(sorter.sort(expanded))
                    num["concrete replays"] += 1
    assert seen == set(plans)
    print("Checked finishes", dict(num), "unique signed plans", len(seen))


def check_partial():
    fixes = json.loads((HOME / "partial_21_13.json").read_text())
    bad = set()

    def verify(st, sub):
        if isinstance(sub, list):
            ds, db, d = drops(st, sub)
            assert 21 * ds + 28 * db >= 13 * d
            return 0
        if sub == "impossible":
            assert chk.adjacent(*chk.unpack(st))
            return 0
        outcomes = chk.observe(st, sub["observe"])
        assert set(map(chk.key, outcomes)) == sub["children"].keys()
        return 1 + max(verify(o, sub["children"][chk.key(o)]) for o in outcomes)

    for i, (_, st, node) in enumerate(chk.paths):
        ds, db, d = drops(st, node["cuts"])
        if 21 * ds + 28 * db < 13 * d:
            assert (ds, db, d) == (5, -1, 6)
            bad.add(i)
    assert set(map(int, fixes)) <= bad
    depth = Counter(verify(chk.paths[int(i)][1], v) for i, v in fixes.items())
    print(
        "Partial 21/13 search. Deficient leaves",
        len(bad),
        "repaired by observations used",
        dict(depth),
    )
    left = sorted(bad - set(map(int, fixes)))
    assert len(bad) == 386 and len(left) == 105
    print("Still open", len(left), Counter(chk.paths[i][0] for i in left))
    assert json.loads((HOME / "open.json").read_text()) == [
        dict(
            index=i,
            family=chk.paths[i][0],
            state=json.loads(chk.key(chk.paths[i][1])),
            cuts=chk.paths[i][2]["cuts"],
        )
        for i in left
    ]


def test():
    for n in range(1, int(sys.argv[1]) + 1 if len(sys.argv) > 1 else 9):
        hist = Counter()
        for pi in permutations(range(n)):
            before = sorter.sort(list(pi))
            after = sort(pi)
            assert len(after) <= len(before)
            hist[len(before), len(after)] += 1
        print(
            n,
            sum(hist.values()),
            max(a for a, b in hist),
            max(b for a, b in hist),
            sum(c for (a, b), c in hist.items() if b < a),
        )
    rng = random.Random(6021)
    for n in [10, 16, 30, 50, 100, 200]:
        for _ in range(100):
            pi = rng.sample(range(n), n)
            assert len(sort(pi)) <= len(sorter.sort(pi))
    print("600 additional stacks passed")


validate_finishes()
check_partial()
test()
