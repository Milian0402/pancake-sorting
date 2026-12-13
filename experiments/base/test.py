"""Concrete check of the prefix sorter. The small range 1 through 8 is part of the proof."""

import sys
import random
from itertools import permutations
from finish import certified, shorten, sort, sorter, bound, apply


def main():
    maximum = int(sys.argv[1]) if len(sys.argv) > 1 else 8
    print(
        "n, permutations, PR maximum, new maximum, improved, largest saving with example"
    )
    for n in range(1, maximum + 1):
        count = oldmax = newmax = improved = 0
        best = (0, None)
        for t in permutations(range(n)):
            before = sorter.sort(list(t))
            after = certified(t)
            assert apply(t, after) == list(range(n))
            assert len(after) <= bound(n)
            candidate = min(after, shorten(before), key=len)
            assert len(candidate) <= bound(n), (t, candidate, bound(n))
            assert apply(t, candidate) == list(range(n))
            count += 1
            oldmax = max(oldmax, len(before))
            newmax = max(newmax, len(candidate))
            improved += len(candidate) < len(before)
            diff = len(before) - len(candidate)
            if diff > best[0]:
                best = (diff, t)
        print(n, count, oldmax, newmax, improved, best, flush=True)
    rng = random.Random(243)
    for n in [10, 11, 12, 16, 19, 24, 32, 50, 100, 200]:
        for _ in range(100):
            pi = rng.sample(range(n), n)
            seq = sort(pi)
            assert len(seq) <= bound(n) and apply(pi, seq) == list(range(n))
    print("1000 larger stacks passed")


if __name__ == "__main__":
    main()
