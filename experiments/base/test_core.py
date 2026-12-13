"""Exhaustive end-to-end replay, including the small-stack terminal paths."""

from itertools import permutations
from sort21 import core, certified, apply, bound
import sys


def run(maximum):
    for n in range(1, maximum + 1):
        m = k = total = 0
        for p in permutations(range(n)):
            total += 1
            q = core(p)
            t = certified(p)
            assert len(q) <= (21 * n + 24) // 13 and len(t) <= bound(n)
            assert apply(p, q) == apply(p, t) == list(range(n))
            m = max(m, len(q))
            k = max(k, len(t))
        print("size", n, "count", total, "core max", m, "signed max", k, flush=True)


if __name__ == "__main__":
    run(int(sys.argv[1]) if len(sys.argv) > 1 else 8)
