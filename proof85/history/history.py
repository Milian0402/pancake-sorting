"""Audit every old deficit in isolation. No previous solver is required."""

import argparse
import csv
import itertools
import json
import random
from collections import Counter
from pathlib import Path

HERE = Path(__file__).parent


def count(tiles):
    s = sum(t is not None and t[0] == t[1] for t in tiles)
    return s, sum(t is not None for t in tiles) - s


def replay(tiles, bonds, word, lengths):
    """Emit the joins explicitly and track actual prefix lengths at the same time."""
    row = list(zip(tiles, lengths, strict=True))
    commands, moves = [], []
    for cut in word:
        assert 1 <= cut <= len(row)
        moves.append(sum(size for t, size in row[:cut]))
        commands.append(2 * cut)
        row[:cut] = [(t[::-1] if t else None, size) for t, size in reversed(row[:cut])]
        next_row = []
        for t, size in row:
            if t and next_row and next_row[-1][0]:
                u, width = next_row[-1]
                if (u[1], t[0]) in bonds:
                    commands.append(2 * len(next_row) - 1)
                    next_row[-1] = ([u[0], t[1]], width + size)
                    continue
            next_row.append((t, size))
        row = next_row
    s0, b0 = count(tiles)
    s1, b1 = count([t for t, size in row])
    return s0 - s1, b0 - b1, commands, moves


def physical(tiles, edges, rng, variant):
    """Choose one target cycle extending the named contacts and all internal runs."""
    adj = {}

    def connect(x, y):
        adj.setdefault(x, []).append(y)
        adj.setdefault(y, []).append(x)

    for x, y in edges:
        connect(x, y)
    next_id = max(v for tile in tiles if tile for v in tile) + 1
    lengths = []
    runs = []

    def fresh(n):
        nonlocal next_id
        a = list(range(next_id, next_id + n))
        next_id += n
        return a

    for t in tiles:
        if t:
            x, y = t
            middle = fresh(rng.randrange(1, 6)) if x != y and variant else []
            pieces = [[x] if x == y else [x, *middle, y]]
        else:
            pieces = [
                fresh(1 + (rng.randrange(4) if variant else 0))
                for _ in range(3 + (rng.randrange(4) if variant else 0))
            ]
        for r in pieces:
            for x in r:
                adj.setdefault(x, [])
            for x, y in itertools.pairwise(r):
                connect(x, y)
        lengths.append(sum(map(len, pieces)))
        runs.extend(pieces)
    assert all(len(q) <= 2 for q in adj.values())
    paths, seen = [], set()
    for x in range(next_id):
        if len(adj[x]) >= 2 or x in seen:
            continue
        path = []
        while x is not None:
            seen.add(x)
            path.append(x)
            x = next((y for y in adj[x] if y not in seen), None)
        paths.append(path)
    assert len(seen) == next_id
    for _ in range(1000):
        rng.shuffle(paths)
        order = [x for path in paths for x in (path if rng.randrange(2) else path[::-1])]
        pos = [0] * next_id
        for i, x in enumerate(order):
            pos[x] = i

        def near(x, y, positions=pos):
            return abs(positions[x] - positions[y]) in (1, next_id - 1)

        if any(near(a[-1], b[0]) for a, b in itertools.pairwise(runs)):
            continue
        assert all(near(x, y) for x, y in edges)
        assert all(near(x, y) for r in runs for x, y in itertools.pairwise(r))
        return [pos[x] for r in runs for x in r], lengths
    raise AssertionError("Could not realize a historical key")


def weight(p):
    sizes = [1]
    for x, y in itertools.pairwise(p):
        if abs(x - y) in (1, len(p) - 1):
            sizes[-1] += 1
        else:
            sizes.append(1)
    return sum(8 if k == 1 else 10 for k in sizes)


def audit(emit=False):
    if not __debug__:
        raise RuntimeError("Run with Python assertions enabled.")
    tested = 0
    margins = Counter()
    keys = Counter()
    status = Counter()
    groups, packed = [], []
    rows = (HERE / "history.jsonl").read_text().splitlines()
    for i, line in enumerate(rows):
        index, old, reason, alt, (tiles, edges, closed), words = json.loads(line)
        assert index == i and not closed and words
        status[old] += 1
        status["obstructions"] += int(bool(reason))
        bonds = {(x, y) for u, v in edges for x, y in ((u, v), (v, u))}
        assert not any(a and b and (a[1], b[0]) in bonds for a, b in itertools.pairwise(tiles))
        scores = []
        for variant in range(3):
            p, lengths = physical(tiles, edges, random.Random(i * 17 + variant), variant)
            assert sorted(p) == list(range(len(p)))
            for word in words:
                ds, db, cmd, moves = replay(tiles, bonds, word, lengths)
                assert ds + db > 0 and len(moves) == len(word) > 0
                assert 8 * ds + 11 * db == 5 * len(word) - 1
                gain = 8 * ds + 10 * db - 5 * len(word)
                assert gain >= 0
                if not variant:
                    scores.append(gain)
                    margins[gain] += 1
                    packed.append((tiles, edges, cmd))
                q = p[:]
                for k in moves:
                    assert 1 <= k <= len(q)
                    q[:k] = reversed(q[:k])
                assert weight(p) >= weight(q) + 5 * len(word) + gain
                tested += 1
        keys[min(scores)] += 1
        groups.append([i, old, reason, alt, len(edges), len(words), -1, min(scores)])
    assert len(rows) == 3218 and status == {"open": 2560, "verified": 658, "obstructions": 318}
    assert margins == {0: 985, 1: 2305, 2: 2} and keys == {0: 952, 1: 2264, 2: 2}
    assert tested == 3 * 3292
    print(len(groups), "keys, including", status["obstructions"], "former obstructions")
    print(len(packed), "original words pass, including", margins[0], "tight words")
    print(tested, "concrete episode replays with no failures")
    if emit:
        with (HERE / "closure.csv").open("w", newline="") as f:
            writer = csv.writer(f, lineterminator="\n")
            writer.writerow(
                [
                    "index",
                    "old_status",
                    "old_obstruction",
                    "alternative_status",
                    "links",
                    "words",
                    "old_margin",
                    "min_new_margin",
                ]
            )
            writer.writerows(groups)
    return packed


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="refresh the case index")
    audit(parser.parse_args().write)
