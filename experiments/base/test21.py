"""Concrete integration tests. These are separate from the proof checks."""

import random, json
from collections import Counter
import finish
from finish import HOME, apply, maximal_runs
from sort21 import engine, certified, bound, numbers, leaves
from verify21 import state, unpack, chk

rng = random.Random(243)


def stack(k, tries=80):
    p, e = unpack(state(k))
    G = {x: [] for t in p if t for x in t}
    for a, b in list(e) + [t for t in p if t and len(t) == 2]:
        G[a].append(b)
        G[b].append(a)
    paths = []
    seen = set()
    for x in sorted(G, key=lambda j: len(G[j])):
        if x in seen:
            continue
        row = [x]
        seen.add(x)
        while True:
            z = next((v for v in G[row[-1]] if v not in seen), None)
            if z is None:
                break
            row.append(z)
            seen.add(z)
        paths.append(row)
    a = len(G)
    physical = []
    for t in p:
        if t:
            physical.append(t)
        else:
            for _ in range(3):
                physical.append((a,))
                paths.append([a])
                a += 1
    for _ in range(tries):
        rng.shuffle(paths)
        order = [x for c in paths for x in (c if rng.randrange(2) else c[::-1])]
        d = {x: i for i, x in enumerate(order)}
        pi = [d[x] for row in physical for x in row]
        if len(maximal_runs(pi)) == len(physical):
            return pi


def check(pi):
    n = len(pi)
    seq = certified(pi)
    assert len(seq) <= bound(n) and apply(pi, seq) == list(range(n))
    return len(seq)


def main():
    eng = engine()
    chk.check(finish.sorter.cert)
    assert all(v == chk.paths[i][2] for i, v in enumerate(leaves(eng.cert)))
    examples = json.load(open(HOME / "examples.json"))
    for i, pi in examples.items():
        old, f, _ = finish.sorter.one_episode(pi)
        assert numbers(pi)[2] - numbers(old)[2] - 13 * len(f) == -1
        eng.last_replaced = None
        eng.episode(pi)
        assert i == eng.last_replaced
        check(pi)
    print("Previous open examples passed", len(examples), flush=True)
    for counts, states in [("joint", eng.second), ("third", eng.third)]:
        outcome = Counter()
        for k in states:
            same = False
            for trial in range(12):
                pi = stack(k)
                if not pi:
                    continue
                for direction in (1, -1):
                    sample = [(direction * x) % len(pi) for x in pi]
                    eng.last_joint = eng.last_third = None
                    q, f = eng.episode(sample)
                    same = getattr(eng, "last_" + counts) == k
                    if same:
                        break
                if same:
                    break
            outcome["matched" if same else "other dispatch"] += 1
            if same and outcome["matched"] <= 5:
                check(sample)
        print(counts, dict(outcome), flush=True)
        assert outcome["matched"] == len(states)
    print("Targeted test activity", dict(eng.hits), flush=True)
    rng.seed(5873)
    for n, r in [
        (9, 100),
        (10, 100),
        (12, 100),
        (17, 100),
        (24, 100),
        (32, 100),
        (50, 100),
        (100, 100),
        (200, 100),
        (500, 20),
        (1000, 10),
    ]:
        comp = Counter()
        for _ in range(r):
            pi = rng.sample(range(n), n)
            v = check(pi)
            old = len(finish.sorter.sort(pi))
            comp["fewer" if v < old else "equal" if v == old else "more"] += 1
        print(n, r, dict(comp), flush=True)
    print("All integration tests passed.")


if __name__ == "__main__":
    main()
