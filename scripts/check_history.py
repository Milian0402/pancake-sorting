"""Replay the numerical examples in the history and the proof outline.

These finite checks require only Python 3.11+. They do not prove the all-size
bound. Pass --trust-log to compare data/axioms.csv with a fresh Lean audit.
"""

import argparse
from collections import Counter
import csv
import json
import math
from pathlib import Path
import re


ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / "data"
DIRECT = ROOT / "proof85"
DIAMETERS = [0, 0, 1, 3, 4, 5, 7, 8, 9, 10, 11, 13, 14]


def rows(path):
    with path.open(newline="") as stream:
        return list(csv.DictReader(stream))


def flip(stack, k):
    assert 2 <= k <= len(stack)
    return stack[:k][::-1] + stack[k:]


def apply(stack, word):
    for k in word:
        stack = flip(stack, k)
    return stack


def ball(starts, radius):
    reached = frontier = set(starts)
    for _ in range(radius):
        frontier = {
            flip(p, k) for p in frontier for k in range(2, len(p) + 1)
        } - reached
        reached.update(frontier)
    return reached


def cyclic_example():
    """A path of length at most eight would meet in the two radius-four balls."""
    start = bytes([0, 1, 11, 12, 13, 8, 9, 10, 6, 7, 3, 2, 4, 5])
    goals = {
        bytes((i + step * j) % 14 for j in range(14))
        for i in range(14)
        for step in (-1, 1)
    }
    assert len(goals) == 28
    assert apply(start, [2, 8, 14, 4, 2, 6, 2, 11, 3]) in goals
    source, target = ball([start], 4), ball(goals, 4)
    assert (len(source), len(target)) == (22744, 412104)
    assert source.isdisjoint(target)
    print("August example  9 flips to a cyclic goal")


def exact_example():
    """Check all six nodes of the ten-flip attempt in docs/EXACT.md."""
    start = (5, 9, 8, 2, 11, 3, 12, 4, 10, 1, 0, 7, 6)
    word = [12, 9, 2, 5, 11, 5, 7, 9, 10, 13, 7]
    doc = (ROOT / "docs/EXACT.md").read_text()
    stack = start
    for k in word:
        stack = flip(stack, k)
        assert f"| {k} | `{' '.join(map(str, stack))}` |" in doc
    assert stack == tuple(range(13))

    def gaps(p):
        return sum(abs(a - b) != 1 for a, b in zip(p, p[1:] + (len(p),)))

    branches = {}

    def visit(p, cuts=()):
        count = gaps(p)
        assert count > 0
        choices = [k for k in range(2, len(p) + 1) if gaps(flip(p, k)) < count]
        branches[cuts] = (p[0], count, choices)
        for k in choices:
            visit(flip(p, k), cuts + (k,))

    visit(start)
    assert branches == {
        (): (5, 10, [7]),
        (7,): (12, 9, [2, 13]),
        (7, 13): (6, 8, []),
        (7, 2): (3, 8, [3]),
        (7, 2, 3): (11, 7, [8]),
        (7, 2, 3, 8): (4, 6, []),
    }
    print("Exact example  11 flips, both ten-flip branches exhausted")


def pattern_examples():
    """Check the inputs and upper witnesses. check_patterns.cpp proves minimality."""
    patterns = {"S": [0, 2, 4, 1, 3], "T": [0, 3, 6, 1, 4, 7, 2, 5]}
    records = rows(DATA / "patterns.csv")
    seen = set()
    for r in records:
        name, copies = r["family"], int(r["copies"])
        pattern = patterns[name]
        stack = [int(x) for x in r["stack"].split()]
        assert stack == [len(pattern) * i + x for i in range(copies) for x in pattern]
        n = len(stack)
        word = [int(x) for x in r["flips"].split()]
        assert int(r["n"]) == n and apply(stack, word) == list(range(n))
        expected = n + (copies // 2 if name == "S" else min(copies, 4))
        assert len(word) == int(r["distance"]) == expected
        seen.add((name, copies))
    assert len(records) == 13
    assert seen == {
        (f, k) for f, end in [("S", 8), ("T", 5)] for k in range(1, end + 1)
    }
    print("November patterns  all 13 sorting words replayed")


def counts(tiles):
    singles = sum(piece is not None and piece[0] == piece[1] for piece in tiles)
    return singles, sum(piece is not None for piece in tiles) - singles


def case_history():
    """Reverse symbolic pieces, then join adjacent ends with a known bond."""
    states = rows(DIRECT / "history/closure.csv")
    records = (DIRECT / "history/history.jsonl").read_text().splitlines()
    reported = rows(DATA / "cases.csv")
    assert len(states) == len(records) == 3218
    margins, minima = Counter(), Counter()
    j = 0
    for i, line in enumerate(records):
        key, status, reason, alt, (pieces, edges, closed), words = json.loads(line)
        check = states[i]
        assert key == int(check["index"]) == i and not closed and words
        assert (status, reason, alt) == (
            check["old_status"],
            check["old_obstruction"],
            check["alternative_status"],
        )
        bonds = {frozenset(edge) for edge in edges}
        s0, b0 = counts(pieces)
        local = []
        for number, word in enumerate(words):
            tiles = list(pieces)
            for k in word:
                assert 0 < k <= len(tiles)
                tiles[:k] = [p[::-1] if p else None for p in reversed(tiles[:k])]
                for z in range(len(tiles) - 1, 0, -1):
                    a, b = tiles[z - 1 : z + 1]
                    if a and b and frozenset((a[1], b[0])) in bonds:
                        tiles[z - 1 : z + 1] = [[a[0], b[1]]]
            s1, b1 = counts(tiles)
            used, added = s0 - s1, b1 - b0
            old = 8 * used - 11 * added - 5 * len(word)
            new = old + added
            assert old == -1 and new >= 0
            assert {k: int(v) for k, v in reported[j].items()} == dict(
                state=i,
                word=number,
                prior_repair=int(status == "verified"),
                prior_obstruction=int(bool(reason)),
                steps=len(word),
                singles_used=used,
                bars_added=added,
                old_margin=old,
                new_margin=new,
            )
            j += 1
            margins[new] += 1
            local.append(new)
        assert min(local) == int(check["min_new_margin"])
        assert len(local) == int(check["words"])
        minima[min(local)] += 1
    assert j == len(reported) == 3292
    assert margins == {0: 985, 1: 2305, 2: 2}
    assert minima == {0: 952, 1: 2264, 2: 2}
    assert sum(r["old_status"] == "verified" for r in states) == 658
    assert sum(bool(r["old_obstruction"]) for r in states) == 318
    print("December cases  3,218 states, 3,292 words, no negative margins")


def tables():
    distances = rows(DATA / "distances.csv")
    assert distances == rows(DIRECT / "benchmarks/distances.csv")
    for n, r in enumerate(distances):
        counts = [int(r[f"d{d}"]) for d in range(15)]
        assert int(r["n"]) == n and all(c >= 0 for c in counts)
        assert sum(counts) == math.factorial(n) == int(r["stacks"])
        assert int(r["undirected_edges"]) == max(n - 1, 0) * sum(counts) // 2
        assert (
            int(r["diameter"])
            == max(i for i, v in enumerate(counts) if v)
            == DIAMETERS[n]
        )
        assert int(r["total_flips"]) == sum(i * v for i, v in enumerate(counts))
    assert len(distances) == 13
    assert sum(int(r["stacks"]) for r in distances) == 522956314
    for n, r in zip(range(6, 17, 2), rows(DATA / "pairs.csv"), strict=True):
        counts = [int(r[f"d{d}"]) for d in range(11)]
        assert int(r["n"]) == n and all(c >= 0 for c in counts)
        assert sum(counts) == math.prod(range(1, n, 2)) == int(r["matchings"])
        assert (
            int(r["maximum"])
            == max(i for i, v in enumerate(counts) if v)
            == n // 2 + n // 6
        )
    proof = (ROOT / "PROOF.md").read_text()
    for n in [12, 86, 100, 1000, 2888, 2889, 10000, 1000000]:
        t = max(0, n - 724) // 2166
        cap = DIAMETERS[n] if n <= 12 else min(2 * n - 10, (8 * n - 4 - t) // 5)
        cells = (
            n,
            (13 * n + 6) // 8,
            (21 * n + 22) // 13,
            8 * n // 5,
            (17327 * n - 5775) // 10830,
        )
        assert "| " + " | ".join(f"{a:,}" for a in cells) + f" | **{cap:,}** |" in proof
    print("Tables  matching totals, distance histograms and integer bounds agree")


def axioms(log):
    recorded = rows(DATA / "axioms.csv")
    include = (DIRECT / "lean/Trust.lean").read_text()
    names = re.findall(r"`(Pancakes\.[\w.]+)", include)
    assert names == [row["theorem"] for row in recorded] and len(names) == 25
    if log is None:
        print(
            "Axioms  statement list matches Trust.lean (use --trust-log for dependencies)"
        )
        return
    matches = re.findall(
        r"^Verified (Pancakes\.[\w.]+) with \[(.*)\]$", log.read_text(), re.M
    )
    assert len(matches) == len(recorded)
    for (name, deps), row in zip(matches, recorded, strict=True):
        allowed = {"propext", "Classical.choice", "Quot.sound"}
        actual = set(deps.split(", ")) if deps else set()
        assert name == row["theorem"] and actual <= allowed
        assert actual == {k for k in allowed if int(row[k]) == 1}
    print("Axioms  dependencies match all 25 statements")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so the consistency checks stay enabled.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--trust-log", type=Path)
    args = parser.parse_args()
    cyclic_example()
    exact_example()
    pattern_examples()
    case_history()
    tables()
    axioms(args.trust_log)
