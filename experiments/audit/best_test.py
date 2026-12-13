from best_flips import best
from compare import ff
from random import Random
from itertools import permutations
from collections import Counter

if __name__ == "__main__":
    hist = Counter()
    for t in permutations(range(9)):
        x = best(t)
        hist[len(x)] += 1
    print("All size nine outputs replayed", sorted(hist.items()), flush=True)
    assert [hist[i] for i in range(11)] == [
        1,
        8,
        56,
        391,
        2278,
        10666,
        38015,
        93585,
        132697,
        79379,
        5804,
    ]
    rng = Random(319)
    win = 0
    for n in (10, 17, 30, 43, 56, 69, 82, 95):
        for j in range(100):
            p = rng.sample(range(n), n)
            a, b = ff(p)
            c = best(p)
            assert len(c) <= min(len(a), len(b))
            win += len(c) < min(len(a), len(b))
    print(
        "At most the length of either comparator in 800 of 800 tests, strictly shorter than both",
        win,
    )
