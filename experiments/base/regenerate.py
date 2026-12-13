"""Optional deterministic repeat of the signed search. Run in the bundle directory.
Compile signed.cpp as described in README.md first. Does not change the stored tables.
"""

from collections import Counter
import json
from landings import gen, state, pp, exceptions, risk, GOAL
from finish import sorter, key_and_lengths
from signedsolver import path
from verify import load
import check_pancake as chk


def main():
    chk.check(sorter.cert)
    small = load("small")
    seen = set()
    for m in range(2, 7):
        for r in gen(m):
            t, free = state(r)
            d = (pp(r) + GOAL) // 8
            while d <= 30:
                moves = path(t, free, d)
                if isinstance(moves, list):
                    break
                d += 1
            key = json.dumps([t, sorted(free)])
            assert small[key] == moves
            seen.add(key)
    assert seen == small.keys()
    print("Rebuilt small table", len(seen), flush=True)
    bad = list(exceptions(small))
    large = load("exact")
    seen = set()
    attempts = Counter()
    for i, r, m in risk(chk.paths, bad):
        key = key_and_lengths(r)[0]
        if key in seen:
            continue
        t, free = json.loads(key)
        d = (pp(r) + GOAL) // 8
        for cap in (250000, 10000000, 200000000):
            word = path(t, free, d, cap)
            if isinstance(word, list):
                break
        assert word == large[key], (i, key, d)
        attempts[cap] += 1
        seen.add(key)
    assert seen == large.keys()
    print("Rebuilt larger table", len(seen), dict(attempts))


if __name__ == "__main__":
    main()
