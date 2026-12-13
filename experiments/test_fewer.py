"""Re-use the structured benchmark to test the slower comparison mode."""

from pancake import benchmark_pr, fast, fewer, replay
from bench import structured
from random import Random
from collections import Counter

if __name__ == "__main__":
    r = Random(692761)
    for n, m in [(20, 240), (100, 80), (300, 24), (1000, 10)]:
        for i in range(m):
            r.sample(range(n), n)
    stats = Counter()
    for p in structured(r):
        old = benchmark_pr().sort(p)
        quick = fast(p)
        v = fewer(p)
        replay(p, v)
        assert len(v) <= min(len(quick), len(old))
        stats["cases"] += 1
        stats["below PR"] += len(v) < len(old)
        stats["below fast"] += len(v) < len(quick)
        stats["above PR"] += len(v) > len(old)
        stats["above fast"] += len(v) > len(quick)
    print(dict(stats))
