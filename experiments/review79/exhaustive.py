"""Reproduce the two additional exhaustive checks, including independent flip replay."""

import itertools
from collections import Counter
import sys
from pathlib import Path

if not __debug__:
    sys.exit("Python assertions must be enabled.")
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "base"))
from pinned.pancake_13_8_sorter import StandaloneSorter

sorter = StandaloneSorter()
for n in (9, 10):
    counts = Counter()
    trivial = 0
    worst = None
    for p in itertools.permutations(range(n)):
        flips = sorter.sort(list(p))
        out = list(p)
        for k in flips:
            assert 1 <= k <= n
            trivial += k == 1
            out[:k] = reversed(out[:k])
        assert out == list(range(n)) and 8 * len(flips) <= 13 * n + 15
        if not counts or len(flips) > max(counts):
            worst = p, flips
        counts[len(flips)] += 1
    print(n, sum(counts.values()), counts, worst, trivial)
