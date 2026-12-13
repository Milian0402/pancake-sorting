"""Measure both compiled modes against breadth-first exact distances."""

from pancake import fast, dual, bound, reference, lib
from math import factorial
from collections import Counter

if __name__ == "__main__":
    lib()
    r = reference()
    stats = Counter()
    for n in range(1, 10):
        total = opt = improved = worst = 0
        table = r.finish.tiny(n)
        dist = {tuple(range(n)): 0}
        for p, k in table.items():
            if k:
                dist[p] = 1 + dist[p[:k][::-1] + p[k:]]
            v = dual(p, stats=stats)
            t = p
            for j in v:
                assert 2 <= j <= n
                t = t[:j][::-1] + t[j:]
            assert t == tuple(range(n))
            q = fast(p)
            assert dist[p] <= len(v) <= len(q) <= bound(n)
            opt += len(v) == dist[p]
            improved += len(v) < len(q)
            worst = max(worst, len(v) - dist[p])
            total += 1
        assert total == factorial(n)
        stats["exact"] += opt
        stats["improved"] += improved
        stats["total"] += total
        stats["max_gap"] = max(stats["max_gap"], worst)
        print(n, total, opt, improved, worst, flush=True)
    print(dict(stats), "fallback", stats["fallback"])
