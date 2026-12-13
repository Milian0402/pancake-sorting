"""Fresh input sets. Timings include validation and replay by the new method."""

from pancake import fast, bound, benchmark_pr
from random import Random
from time import perf_counter
from statistics import median, mean
from collections import Counter
import platform, sys, json
from math import gcd


def compare(name, inputs, repeats):
    ns = len(inputs)
    pr = benchmark_pr()
    stats = Counter()

    def one(p):
        return fast(p, stats=stats)

    funcs = [pr.sort, one]
    lengths = [[], []]
    for j, f in enumerate(funcs):
        for p in inputs:
            v = f(p)
            a = list(p)
            for k in v:
                assert 1 <= k <= len(a)
                a[:k] = reversed(a[:k])
            assert a == list(range(len(p)))
            assert len(v) <= (bound(len(p)) if j else (13 * len(p) + 6) // 8)
            lengths[j].append(len(v))
    times = [[], []]
    missing = stats["fallback"]
    for i in range(repeats):
        for j in [0, 1] if i % 2 == 0 else [1, 0]:
            f = funcs[j]
            t = perf_counter()
            got = [len(f(p)) for p in inputs]
            elapsed = 1000 * (perf_counter() - t) / ns
            assert got == lengths[j]
            times[j].append(round(elapsed, 6))
    prlen, fastlen = lengths
    wins = sum(x > y for x, y in zip(prlen, fastlen))
    ties = sum(x == y for x, y in zip(prlen, fastlen))
    t = [median(v) for v in times] if repeats else None
    result = dict(
        group=name,
        stacks=ns,
        wins=wins,
        ties=ties,
        losses=ns - wins - ties,
        fallback=missing,
        means=[round(mean(a), 4) for a in lengths],
        maxima=list(map(max, lengths)),
        ms=t,
        raw_ms=times,
    )
    print(json.dumps(result), flush=True)


def structured(r):
    for n in (33, 60, 101, 135):
        for k in range(2, n - 1):
            if gcd(k, n) == 1:
                for a in (0, n // 3):
                    yield [(a + i * k) % n for i in range(n)]
    for n in (35, 70, 105, 154):
        for _ in range(50):
            parts = [[i + j for j in (0, 2, 1, 4, 3, 6, 5)] for i in range(0, n, 7)]
            r.shuffle(parts)
            yield sum(parts, [])
    for _ in range(250):
        k = r.randint(2, 27)
        sizes = r.choices([1, 1, 1, 2, 3, 6, 13, 35, 81], k=k)
        start = r.randrange(sum(sizes))
        parts = []
        for w in sizes:
            run = [(start + i) % sum(sizes) for i in range(w)]
            start += w
            if r.randrange(2):
                run.reverse()
            parts.append(run)
        r.shuffle(parts)
        yield sum(parts, [])


if __name__ == "__main__":
    print(platform.machine(), sys.version.split()[0], flush=True)
    rng = Random(692761)
    from pancake import lib

    lib()
    for n, r, k in [(20, 240, 6), (100, 80, 6), (300, 24, 4), (1000, 10, 4)]:
        compare(str(n), [rng.sample(range(n), n) for _ in range(r)], k)
    compare("structured", list(structured(rng)), 0)
