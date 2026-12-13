"""Validate the 44 symbolic test fixtures and replay the compiled sorter on each."""

import csv
import json
from pathlib import Path
import subprocess


def check(p, key):
    n = len(p)
    assert sorted(p) == list(range(n))
    parts, edges, _ = json.loads(key)
    labels = []
    cursor = 0
    sizes = []
    for t in parts:
        if not t:
            sizes.extend([1, 1, 1])
            cursor += 3
        else:
            assert len(t) == 2 and t[0] == len(labels)
            k = 1 + (t[1] != t[0])
            assert t[1] == t[0] + k - 1
            sizes.append(k)
            labels.extend(p[cursor : cursor + k])
            cursor += k

    def near(x, y):
        return (x - y) % n in (1, n - 1)

    assert cursor == n and all(near(labels[x], labels[y]) for x, y in edges)
    boundaries = set()
    i = 0
    for s in sizes:
        i += s
        boundaries.add(i)
    for i in range(1, n):
        assert near(p[i - 1], p[i]) == (i not in boundaries)


def main():
    if not __debug__:
        raise RuntimeError("Enable Python assertions")
    cases = list(csv.DictReader(Path("proof21/challenge-source.csv").open()))
    examples = Path("proof21/challenge.txt").read_text().splitlines()
    assert len(cases) == len(examples) == 44
    results = []
    for row, line in zip(cases, examples):
        p = list(map(int, line.split()))
        n = len(p)
        check(p, row["key"])
        run = subprocess.run(
            [".lake/build/bin/pancake", *line.split()],
            check=True,
            text=True,
            capture_output=True,
        )
        assert not run.stderr
        cs = json.loads(run.stdout)
        for k in cs:
            assert 2 <= k <= n
            p[:k] = reversed(p[:k])
        cap = (21 * n + 22) // 13
        assert p == list(range(n)) and len(cs) <= cap
        results.append([row["leaf"], n, line, len(cs), cap, " ".join(map(str, cs))])
    with open("proof21/examples.csv", newline="") as stream:
        rows = csv.reader(stream)
        assert next(rows) == [
            "old_leaf",
            "n",
            "top_first",
            "flips",
            "cap",
            "prefix_lengths",
        ]
        assert list(rows) == [list(map(str, row)) for row in results]
    print("Validated the contacts, prefix flips and results for all 44 inputs")


if __name__ == "__main__":
    main()
