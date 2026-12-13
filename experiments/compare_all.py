"""Head-to-head comparison of the two PR sorters and the fast search.

Run 'make bench-21' at the repository root. No process startup, parsing of
the input or printing of the result is included in the solver timings.
"""

import argparse
from collections import Counter
import itertools
import json
from math import gcd
from pathlib import Path
import platform
from random import Random
from statistics import mean, median
import subprocess
from time import perf_counter_ns

from pancake import benchmark_pr, bound, fast, lib, replay

ROOT = Path(__file__).resolve().parents[1]
SEED = 38429381
NAMES = ("13/8", "21/13", "fast")


def lean_batch(stacks):
    data = "".join(" ".join(map(str, p)) + "\n" for p in stacks)
    result = subprocess.run(
        [ROOT / ".lake/build/bin/bench21"],
        input=data,
        text=True,
        stdout=subprocess.PIPE,
        check=True,
    )
    for line in result.stdout.splitlines():
        elapsed, *word = map(int, line.split())
        yield elapsed, word


def python_batch(solver, stacks):
    for p in stacks:
        start = perf_counter_ns()
        seq = solver(p)
        yield perf_counter_ns() - start, seq


def run(method, stacks, stats):
    """Check all three outputs outside the clocks, using identical replay."""
    if method == "21/13":
        results = lean_batch(stacks)
        cap = lambda n: (21 * n + 22) // 13
    elif method == "13/8":
        results = python_batch(benchmark_pr().sort, stacks)
        cap = lambda n: (13 * n + 6) // 8
    else:
        results = python_batch(lambda p: fast(p, stats=stats), stacks)
        cap = bound
    times, lengths = [], []
    for p, (ns, seq) in zip(stacks, results, strict=True):
        replay(p, seq)
        if len(seq) > cap(len(p)):
            raise ValueError(f"{method} exceeded its budget for {p}")
        lengths.append(len(seq))
        times.append(ns)
    return lengths, times


def compare(group, stacks, timed=False):
    lengths = {}
    stats = Counter()
    for name in NAMES:
        lengths[name], _ = run(name, stacks, stats)
    summary = {}
    for name, counts in lengths.items():
        w = sum(a < b for a, b in zip(counts, lengths["13/8"], strict=True))
        t = sum(a == b for a, b in zip(counts, lengths["13/8"], strict=True))
        summary[name] = {"mean_flips": round(mean(counts), 4)}
        if name != "13/8":
            summary[name]["fewer_equal_more"] = [w, t, len(stacks) - w - t]
    if timed:
        # Give each implementation every position twice. Five warm-up inputs
        # are excluded, then compute a per-input median before aggregating.
        times = {key: [] for key in NAMES}
        warm = stacks[:5] + stacks
        for order in itertools.permutations(NAMES):
            for name in order:
                got, elapsed = run(name, warm, Counter())
                if got[5:] != lengths[name]:
                    raise RuntimeError(f"Unstable lengths for {name}")
                times[name].append(elapsed[5:])
        for name, batches in times.items():
            summary[name]["median_ms"] = round(
                median(map(median, zip(*batches, strict=True))) / 1e6, 5
            )
    print(
        json.dumps(
            {
                "group": group,
                "inputs": len(stacks),
                "fast_fallbacks": stats["fallback"],
                "methods": summary,
            }
        ),
        flush=True,
    )
    return lengths


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--smoke", action="store_true", help="only the two fixed counterexamples"
    )
    parser.add_argument(
        "--timing", action="store_true", help="time six rounds at n=200"
    )
    args = parser.parse_args()
    lib()  # Never silently time the Python fallback when the library is missing.
    cases = [
        [0, 1, 3, 4, 2] + list(range(5, 200)),
        [(99 * i) % 200 for i in range(200)],
    ]
    print(
        json.dumps(
            {
                "machine": platform.machine(),
                "python": platform.python_version(),
                "seed": SEED,
            }
        )
    )
    results = compare("regressions", cases)
    print(json.dumps({"regression_flips": results}), flush=True)
    if args.smoke:
        return
    rng = Random(SEED)
    rng.sample(range(200), 200)  # Preserve the preliminary run's warm-up draw.
    compare(
        "uniform-200", [rng.sample(range(200), 200) for _ in range(100)], args.timing
    )
    compare(
        "stride-200",
        [
            [(k * i) % 200 for i in range(200)]
            for k in range(2, 199)
            if gcd(k, 200) == 1
        ],
    )
    compare(
        "top-five-200",
        [list(q) + list(range(5, 200)) for q in itertools.permutations(range(5))],
    )
    compare(
        "all-2-to-8",
        [list(p) for n in range(2, 9) for p in itertools.permutations(range(n))],
    )
    compare("uniform-1000", [rng.sample(range(1000), 1000) for _ in range(12)])


if __name__ == "__main__":
    main()
