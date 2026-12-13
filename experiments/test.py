"""Finite behavior tests, separate from the symbolic proof."""

from pancake import (
    fast,
    fallback,
    replay,
    bound,
    fewer,
    opening,
    reference,
    lib,
)
from collections import Counter
import random, math


def exact_run():
    lib()
    r = reference()
    stats = Counter()
    for n in range(1, 10):
        total = opt = 0
        high = debt = 0
        table = r.finish.tiny(n)
        dist = {tuple(range(n)): 0}
        for p in table:
            k = table[p]
            if k:
                dist[p] = 1 + dist[p[:k][::-1] + p[k:]]
            q = fast(p, stats=stats)
            t = p
            for j in q:
                t = t[:j][::-1] + t[j:]
            assert t == tuple(range(n))
            assert dist[p] <= len(q) <= bound(n)
            opt += len(q) == dist[p]
            high = max(high, len(q))
            debt = max(debt, len(q) - dist[p])
            total += 1
        assert total == math.factorial(n)
        print(
            "n",
            n,
            "all",
            total,
            "exact",
            opt,
            "max flips",
            high,
            "largest excess",
            debt,
            "cumulative fallback",
            stats["fallback"],
            flush=True,
        )


def cases():
    r = reference()
    rng = random.Random(384927)
    for n in (10, 11, 22, 35, 48, 100, 230, 500):
        t = 0
        for j in range(35 if n <= 100 else 8):
            while True:
                p = rng.sample(range(n), n)
                if r.numbers(p)[1] == 0:
                    break
            if n > 10:
                m = opening(p)
                z = r.apply(p, m)
                s, b, w = r.numbers(z)
                assert b >= 1 and s + b >= 6 and 21 * n - w - 13 * len(m) >= 5
            seq = fallback(p)
            assert len(seq) <= bound(n) and r.apply(p, seq) == list(range(n))
            if j < 3:
                u = fewer(p)
                assert len(u) <= len(seq) and r.apply(p, u) == list(range(n))
            t += 1
        print("Opening and fallback n", n, "cases", t, flush=True)
    for x in ([0, 0], [1], [2, 1, 1], [1.0, 0], [True, 0], [-1]):
        try:
            fast(x)
        except ValueError:
            continue
        raise AssertionError(x)
    for p in [[], [0], [1, 0], [0, 1, 2]]:
        replay(p, fast(p))
        replay(p, fewer(p))
    print("Input checks passed.")


if __name__ == "__main__":
    exact_run()
    cases()
