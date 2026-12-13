"""Deterministic regression and out-of-sample input generators, top first."""

import itertools
from math import gcd
from random import Random


def development(challenge):
    # These generators and the exact first calls to each RNG are from PR 80.
    from bench import structured
    from test_dual import more

    rng = Random(692761)
    for n, count in [(20, 240), (100, 80), (300, 24), (1000, 10)]:
        for _ in range(count):
            rng.sample(range(n), n)
    yield "patterns", list(structured(rng))
    yield "more", list(more(Random(2371441)))
    yield "challenge", [list(map(int, t.split())) for t in challenge.read_text().splitlines()]
    yield "strides", [[k * i % 200 for i in range(200)] for k in range(2, 199) if gcd(k, 200) == 1]
    yield "short-prefix", [list(p) + list(range(5, 200)) for p in itertools.permutations(range(5))]
    rng = Random(38429381)
    rng.sample(range(200), 200)
    yield "uniform-200", [rng.sample(range(200), 200) for _ in range(100)]
    yield "uniform-1000", [rng.sample(range(1000), 1000) for _ in range(12)]


def fresh(seed):
    rng = Random(seed)
    for n, count in [(200, 200), (1000, 48)]:
        yield f"random-{n}", [rng.sample(range(n), n) for _ in range(count)]
    modular = []
    for n in (29, 49, 64, 87, 100, 103, 128, 144, 167, 193, 221, 233, 255, 256, 257):
        for d in range(2, n - 1):
            if gcd(d, n) == 1:
                b = rng.randrange(n)
                modular.append([(b + i * d) % n for i in range(n)])
    yield "offsets", modular
    grouped, scrambled, perturb = [], [], []
    for _ in range(600):
        n = rng.randrange(17, 332)
        cuts = [0] + sorted(rng.sample(range(1, n), rng.randrange(1, min(n, 40)))) + [n]
        groups = [list(range(l, r)) for l, r in itertools.pairwise(cuts)]
        rng.shuffle(groups)
        for t in groups:
            if rng.getrandbits(1):
                t.reverse()
        grouped.append(list(itertools.chain.from_iterable(groups)))
        p = list(range(n))
        for _ in range(rng.randrange(1, 15)):
            k = rng.randrange(2, n + 1)
            p[:k] = reversed(p[:k])
        scrambled.append(p)
        d = rng.choice([j for j in range(2, n - 1) if gcd(j, n) == 1])
        q = [i * d % n for i in range(n)]
        for _ in range(rng.randrange(1, 4)):
            i, j = rng.sample(range(n), 2)
            q[i], q[j] = q[j], q[i]
        perturb.append(q)
    yield "intervals", grouped
    yield "few-flips", scrambled
    yield "perturbed", perturb
