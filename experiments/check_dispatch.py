"""Exercise both exception tables through the physical code on long blocks."""

import json
from collections import Counter
import exceptions_db as db
from suffix import engine, suffix, key_and_lengths, maximal_runs, shorten, lift
from pancake import replay


def expand(k):
    t, free = json.loads(k)
    pieces = {}
    next_label = 0
    for i in range(1, len(t) + 1):
        m = 1 if i in free else 2 + (3 * i) % 7
        pieces[i] = list(range(next_label, next_label + m))
        next_label += m
    return sum((pieces[abs(j)][:: 1 if j > 0 else -1] for j in t), [])


def test():
    got = Counter()
    for name in ("strong", "fifth"):
        for i in range(64):
            d = db.part(name, i)
            for k, word in list(d.items())[:: max(1, len(d) // 30)]:
                p = expand(k)
                key, sizes = key_and_lengths(maximal_runs(p))
                assert key == k
                s, b, w = engine.numbers(p)
                seq = suffix(p)
                assert seq == shorten(lift(word, sizes))
                replay(p, seq)
                assert 13 * len(seq) <= w - 5
                got[name, s + b, b] += 1
    print("Physical exception lookups", dict(got), sum(got.values()))
    assert len(got) == 4


if __name__ == "__main__":
    test()
