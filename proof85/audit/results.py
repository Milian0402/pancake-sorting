"""Recompute paired flip-count comparisons from the recorded lengths.

Check the input hashes against the deterministic generator. To replay the
actual flips, use the benchmarks make target with the PR 80 checkout.
"""

import argparse
import csv
import hashlib
import json
import math
import statistics
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "solver"))
from corpora import fresh
from pancakes import MODES, cap

SEED = 0x374086BF
OLD = ("79", "80fast", "80dual", "80fallback", "80fewer")


def counts(a, b):
    return [sum((x > y) - (x < y) == k for x, y in zip(a, b, strict=True)) for k in (-1, 0, 1)]


def report(path):
    if not __debug__:
        raise RuntimeError("Run with Python assertions enabled")
    lines = path.read_text().splitlines()
    all_lengths = {key: [] for key in (*OLD, *MODES)}
    means = {}
    for line, (name, ps) in zip(lines, fresh(SEED), strict=True):
        row = json.loads(line)
        vectors = row["lengths"]
        fingerprint = hashlib.sha256()
        assert name == row["group"] and row["stacks"] == len(ps)
        assert vectors.keys() == all_lengths.keys()
        for key, values in vectors.items():
            assert len(values) == len(ps)
            assert all(type(k) is int and k >= 0 for k in values)
            assert max(values) == row["maxima"][key]
            assert round(statistics.mean(values), 4) == row["means"][key]
            all_lengths[key].extend(values)
        for i, p in enumerate(ps):
            n = len(p)
            fingerprint.update((json.dumps(p) + "\n").encode())
            assert vectors["79"][i] <= (13 * n + 6) // 8
            assert all(vectors[key][i] <= (21 * n + 22) // 13 for key in OLD[1:])
            assert vectors["80fewer"][i] == min(
                vectors[k][i] for k in ("79", "80dual", "80fallback")
            )
            assert vectors["short"][i] <= vectors["balanced"][i] <= vectors["sprint"][i] <= cap(n)
        assert fingerprint.hexdigest() == row["sha256"]
        for key in MODES:
            for prev in OLD:
                assert counts(vectors[key], vectors[prev]) == row["comparisons"][key][prev]
        means[name] = (len(ps), row["means"])
        print(name, len(ps), "short vs 79", counts(vectors["short"], vectors["79"]))
    assert len(all_lengths["79"]) == 3724
    all_lengths["short + 79"] = list(map(min, all_lengths["short"], all_lengths["79"]))
    for label, values in all_lengths.items():
        print(
            label,
            "total",
            sum(values),
            "vs 79",
            counts(values, all_lengths["79"]),
            "vs 80fewer",
            counts(values, all_lengths["80fewer"]),
        )

    return means


def distances():
    """Check all rows of the independent small-stack graph audit."""
    stack_total = edge_total = 0
    with (ROOT / "benchmarks/distances.csv").open(newline="") as src:
        reader = csv.reader(src)
        fixed = ["n", "stacks", "undirected_edges", "diameter", "total_flips"]
        assert next(reader) == fixed + [f"d{d}" for d in range(15)]
        for size, row in zip(range(13), reader, strict=True):
            n, stacks, edges, diameter, flips, *counts = map(int, row)
            assert len(counts) == 15 and min(counts) >= 0
            assert n == size and stacks == math.factorial(n) == sum(counts)
            assert edges * 2 == stacks * max(n - 1, 0)
            assert diameter == cap(n) == max(i for i, x in enumerate(counts) if x)
            assert counts[0] == 1 and counts[1] == max(n - 1, 0)
            assert flips == sum(i * x for i, x in enumerate(counts))
            stack_total += stacks
            edge_total += edges
    print("Distance histograms through twelve:", stack_total, "stacks,", edge_total, "edges")


def timings(path, means):
    """Check all medians, stack counts and reported flip means in the archived run."""
    methods = {"79", "80fast", "80dual", *MODES}
    for line, group in zip(
        path.read_text().splitlines(), ("random-200", "random-1000"), strict=True
    ):
        row = json.loads(line)
        stacks, expected = means[group]
        assert row["group"] == group and row["stacks"] == stacks
        assert row["repeats"] == 6
        assert row["flips"] == {key: expected[key] for key in methods}
        assert row["ms"].keys() == row["raw_ns"].keys() == methods
        for key, samples in row["raw_ns"].items():
            assert len(samples) == stacks
            for values in samples:
                assert len(values) == row["repeats"]
                assert all(type(v) is int and v > 0 for v in values)
            typical = statistics.median(statistics.median(values) for values in samples)
            assert round(typical * 1e-6, 6) == row["ms"][key]
        print(group, "ms", row["ms"])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("file", nargs="?", type=Path)
    parser.add_argument("--timing", type=Path)
    args = parser.parse_args()
    distances()
    means = report(args.file or ROOT / "benchmarks/results.jsonl")
    if args.timing or args.file is None:
        timings(args.timing or ROOT / "benchmarks/timing.jsonl", means)
