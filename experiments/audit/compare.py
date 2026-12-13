"""Cross-check released program against live PR snapshot with exact distances at n=9."""

from collections import Counter, deque
from math import factorial, gcd
from random import Random
from pathlib import Path
import sys

BASE = Path(__file__).resolve().parent
sys.path.insert(0, str(BASE.parent / "base"))
from sort21 import sort

sys.path.insert(0, str(BASE.parents[1] / "src"))
from pancake_13_8_sorter import StandaloneSorter

pr = StandaloneSorter()


def replay(p, seq):
    arr = list(p)
    for k in seq:
        assert type(k) == int and 1 <= k <= len(p)
        arr[:k] = reversed(arr[:k])
    assert arr == list(range(len(p))), p


def ff(p, seq=None):
    if seq is None:
        seq = sort(p)
    old = pr.sort(list(p))
    replay(p, seq)
    replay(p, old)
    assert 13 * len(seq) <= 21 * len(p) - 6
    assert 8 * len(old) <= 13 * len(p) + 6
    return seq, old


def exact(n=9):
    root = bytes(range(n))
    distance = {root: 0}
    track = {root: 0}
    q = deque([root])
    while q:
        p = q.popleft()
        for k in range(2, n + 1):
            t = p[:k][::-1] + p[k:]
            if t not in distance:
                distance[t] = distance[p] + 1
                track[t] = k
                q.append(t)
    assert len(distance) == factorial(n)
    print(
        "Exact distance distribution",
        sorted(Counter(distance.values()).items()),
        flush=True,
    )
    stats = Counter()
    quality = Counter()
    worst = Counter()
    bestdelta = -100
    for p, d in distance.items():
        a, b = ff(list(p))
        assert d <= min(len(a), len(b))
        stats[
            "ours shorter"
            if len(a) < len(b)
            else "equal"
            if len(a) == len(b)
            else "PR shorter"
        ] += 1
        quality[len(a) - d] += 1
        worst["ours"] = max(worst["ours"], len(a))
        worst["PR"] = max(worst["PR"], len(b))
        if len(a) - d > bestdelta:
            bestdelta = len(a) - d
            opt = []
            t = p
            while track[t]:
                k = track[t]
                opt.append(k)
                t = t[:k][::-1] + t[k:]
            replay(p, opt)
            witness = list(p), a, b, opt
    print(
        "Exactly nine",
        dict(stats),
        "worst",
        dict(worst),
        "excess vs optimal",
        sorted(quality.items()),
    )
    print("Farthest from optimal (stack, returned, PR, optimal)", witness)


def trials(name, L):
    stats = Counter()
    ex = {}
    for p in L:
        a, b = ff(p)
        stats["count"] += 1
        label = (
            "ours shorter"
            if len(a) < len(b)
            else "equal"
            if len(a) == len(b)
            else "PR shorter"
        )
        stats[label] += 1
        stats["ours"] += len(a)
        stats["PR"] += len(b)
        if label != "equal" and (
            label not in ex
            or abs(len(a) - len(b)) > abs(len(ex[label][1]) - len(ex[label][2]))
        ):
            ex[label] = (p, a, b)
    print(name, dict(stats), flush=True)
    return ex


def others():
    rng = Random(62026)
    p = list(
        map(
            int,
            (BASE.parent / "base" / "example.txt")
            .read_text()
            .splitlines()[1]
            .split()[1:],
        )
    )
    a, b = ff(p)
    print("Chosen 67", len(a), len(b), flush=True)
    for n, r in [
        (10, 1000),
        (20, 600),
        (50, 400),
        (100, 200),
        (250, 75),
        (500, 30),
        (1000, 10),
    ]:
        trials("Uniform " + str(n), (rng.sample(range(n), n) for _ in range(r)))

    def gadgets():
        for n in [19, 35, 49, 71, 97, 128]:
            for step in range(2, n - 1):
                if gcd(n, step) == 1:
                    for offset in (0, n // 3):
                        yield [(offset + step * i) % n for i in range(n)]
        for n in [21, 42, 70, 105, 154]:
            for _ in range(60):
                S = list(range(n))
                for i in range(0, n, 7):
                    S[i : i + 7] = [i + j for j in [0, 2, 1, 4, 3, 6, 5]]
                k = rng.randrange(n)
                yield [(v + k) % n for v in S]
                chunks = [S[i : i + 7] for i in range(0, n, 7)]
                rng.shuffle(chunks)
                yield [z for r in chunks for z in r]

    ex = trials("Strides and repeated gadgets", gadgets())

    def blocks():
        for _ in range(1000):
            k = rng.randint(2, 25)
            sizes = rng.choices([1, 1, 1, 2, 3, 6, 13, 35, 81], k=k)
            n = sum(sizes)
            start = rng.randrange(n)
            runs = []
            for w in sizes:
                a = [(start + i) % n for i in range(w)]
                start += w
                if rng.randrange(2):
                    a.reverse()
                runs.append(a)
            rng.shuffle(runs)
            yield sum(runs, [])

    trials("Long blocks with rotated target", blocks())
    for name, (p, a, b) in ex.items():
        print(name, "example", len(p), len(a), len(b))


if __name__ == "__main__":
    if len(sys.argv) > 1:
        exact()
    else:
        others()
