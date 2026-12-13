"""Steady-state Python wall times for the two public APIs on identical inputs."""

import platform
from random import Random
from time import perf_counter
from statistics import median
from compare import pr, sort, replay


def measure():
    print(platform.machine(), platform.python_version())
    rng = Random(3112026)
    for n, r in [(20, 180), (100, 60), (300, 14)]:
        batch = [rng.sample(range(n), n) for j in range(r)]
        fn = [pr.sort, sort]
        for f in fn:
            for p in batch:
                replay(p, f(p))
        times = [[], []]
        for it in range(6):
            for j in (0, 1) if it % 2 == 0 else (1, 0):
                f = fn[j]
                t = perf_counter()
                for p in batch:
                    f(p)
                times[j].append(1000 * (perf_counter() - t) / r)
        m1, m2 = map(median, times)
        print(
            n,
            r,
            "PR, reviewed ms/stack, ratio",
            round(m1, 4),
            round(m2, 4),
            round(m2 / m1, 3),
            flush=True,
        )


if __name__ == "__main__":
    measure()
