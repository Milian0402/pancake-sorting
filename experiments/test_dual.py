"""Recheck the original structured corpus, then evaluate on fresh input sets."""

from pancake import fast, dual, bound, benchmark_pr, lib
from bench import structured
import json
from random import Random
from math import gcd
from collections import Counter
from statistics import median, mean
from time import perf_counter


def more(r):
    for n in (43, 73, 91, 119, 151, 179, 211):
        for k in range(2, n - 1):
            if gcd(k, n) == 1:
                a = r.randrange(n)
                yield [(a + i * k) % n for i in range(n)]
    for _ in range(500):
        n = r.randrange(30, 261)
        cuts = sorted(r.sample(range(1, n), r.randrange(3, 30)))
        chunks = [list(range(a, b)) for a, b in zip([0] + cuts, cuts + [n])]
        r.shuffle(chunks)
        for t in chunks:
            if r.getrandbits(1):
                t.reverse()
        yield sum(chunks, [])


def run(label, inputs, repeats=0):
    stats = Counter()
    funcs = [benchmark_pr().sort, fast, lambda p: dual(p, stats=stats)]
    counts = []
    times = [[] for f in funcs]
    for f in funcs:
        row = []
        for p in inputs:
            w = f(p)
            a = p[:]
            for k in w:
                assert 1 <= k <= len(p)
                a[:k] = reversed(a[:k])
            assert a == list(range(len(a)))
            assert len(w) <= ((13 * len(p) + 6) // 8 if not counts else bound(len(p)))
            row.append(len(w))
        counts.append(row)
    for t in range(repeats):
        for i in range(3):
            j = (t + i) % 3
            f = funcs[j]
            start = perf_counter()
            got = [len(f(p)) for p in inputs]
            times[j].append(round(1000 * (perf_counter() - start) / len(inputs), 6))
            assert got == counts[j]

    def results(v):
        return [
            sum((a > b) - (a < b) == x for a, b in zip(counts[0], v))
            for x in (1, 0, -1)
        ]

    print(
        json.dumps(
            dict(
                group=label,
                n=len(inputs),
                means=[round(mean(x), 4) for x in counts],
                fast=results(counts[1]),
                dual=results(counts[2]),
                dual_fallback=stats["fallback"],
                ms=[median(v) for v in times] if repeats else None,
                raw_ms=times,
            )
        ),
        flush=True,
    )


if __name__ == "__main__":
    lib()
    r = Random(692761)
    for n, m in [(20, 240), (100, 80), (300, 24), (1000, 10)]:
        for i in range(m):
            r.sample(range(n), n)
    run("prior structured", list(structured(r)))
    r = Random(2371441)
    run("new structured", list(more(r)))
    run("new uniform 1000", [r.sample(range(1000), 1000) for i in range(12)], 3)
