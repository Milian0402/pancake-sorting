"""Optional strengthened opening. Keeps the reviewed release unchanged."""

from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "base"))
from sort21 import numbers, certified, apply, shorten, sort


def opening(p):
    p = list(p)
    n = len(p)
    assert n >= 10 and numbers(p)[:2] == (n, 0)

    # Try the lower neighbor first. Only the first move is fixed.
    def go(a, seq):
        s, b, w = numbers(a)
        assert s + b == n - len(seq)
        if 21 * n - w - 13 * len(seq) >= 4:
            return a, seq
        assert len(seq) < 4
        x = a[0]
        targets = sorted([a.index((x + 1) % n), a.index((x - 1) % n)], reverse=True)
        for k in targets if seq else targets[:1]:
            if k < 2 or abs(a[k - 1] - a[k]) in (1, n - 1):
                continue
            u = a[:k][::-1] + a[k:]
            out = go(u, seq + [k])
            if out is not None:
                return out
        return None

    result = go(p, [])
    assert result is not None
    a, seq = result
    s, b, w = numbers(a)
    assert b >= 1 and s + b >= 6 and 21 * n - w - 13 * len(seq) >= 4
    return a, seq


def stronger(p):
    p = list(p)
    n = len(p)
    best = sort(p)
    if n >= 10 and numbers(p)[1] == 0:
        q, moves = opening(p)
        rem = certified(q)
        assert 13 * len(rem) <= numbers(q)[2] - 3
        alt = shorten(moves + rem)
        assert apply(p, alt) == list(range(n))
        best = min(best, alt, key=len)
    assert n <= 1 or len(best) <= (21 * n - 7) // 13
    return best


if __name__ == "__main__":
    from random import Random
    from collections import Counter

    rng = Random(3112026)
    for n, r in [
        (10, 1000),
        (17, 2000),
        (30, 500),
        (43, 300),
        (56, 200),
        (108, 100),
        (225, 50),
        (1000, 10),
    ]:
        cnt = Counter()
        for i in range(r):
            while True:
                p = rng.sample(range(n), n)
                if numbers(p)[1] == 0:
                    break
            q, seq = opening(p)
            cnt[len(seq)] += 1
            if i < min(100, r):
                best = stronger(p)
                assert apply(p, best) == list(range(n))
                cnt["end to end"] += 1
        print(n, dict(cnt), flush=True)
