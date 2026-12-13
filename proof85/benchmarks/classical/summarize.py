"""Validate complete plans and summarize paired native timings. Standard library only."""

import csv
import gzip
import math
import sys
from collections import Counter, defaultdict
from pathlib import Path
from statistics import median

NAMES = (
    "gates",
    "gates-direct",
    "chitturi",
    "quick",
    "sprint",
    "balanced",
    "short",
    "sprint82",
    "balanced82",
    "short82",
    "array",
)
PHASES = {"c": "checked", "u": "core", "a": "apply"}


def require(ok, what):
    if not ok:
        raise ValueError(f"Bad or incomplete benchmark data at {what}")


def load_plan(folder):
    plans = {}
    for line in (folder / "plan").read_text().splitlines():
        if line.startswith("#") or not line:
            continue
        family, size, count, samples, rounds, methods, phases = line.split()
        group = family, int(size)
        require(group not in plans, group)
        plans[group] = (
            int(count),
            int(samples),
            int(rounds),
            [NAMES[int(x, 16)] for x in methods],
            [PHASES[x] for x in phases],
        )
    return plans


def rows(folder, name):
    file = folder / (name + ".csv")
    with file.open("rt") if file.is_file() else gzip.open(str(file) + ".gz", "rt") as handle:
        yield from csv.DictReader(handle)


def cap(n):
    if n <= 2:
        return max(n - 1, 0)
    if n <= 5:
        return n
    if n == 11:
        return 13
    return min((8 * n - 4 - max(0, n - 724) // 2166) // 5, max(n + 1, 2 * n - 10))


def interval(values):
    """Two-sided sign interval for the median. No interval for fewer than six pairs."""
    v = sorted(values)
    n = len(v)
    cumulative = 0
    bounds = ("", "")
    for offset in range(n // 2):
        cumulative += math.comb(n, offset)
        if 40 * cumulative > (1 << n):
            break
        bounds = v[offset], v[-1 - offset]
    return bounds


def write(folder, name, data):
    with (folder / (name + ".csv")).open("w", newline="") as out:
        writer = csv.DictWriter(out, list(data[0]), lineterminator="\n")
        writer.writeheader()
        writer.writerows(data)


def timing(folder, plans):
    raw = defaultdict(dict)
    slots = set()
    for r in rows(folder, "times"):
        group = r["family"], int(r["n"])
        count, samples, rounds, methods, phases = plans[group]
        batch, repeat, pos = (int(r[x]) for x in ("batch", "round", "position"))
        task = r["method"], r["phase"]
        slot = group, batch, repeat, pos
        key = group, batch, *task
        require(0 <= batch < count and 0 <= repeat < rounds, slot)
        require(0 <= pos < len(methods) * len(phases) and slot not in slots, slot)
        require(task[0] in methods and task[1] in phases and repeat not in raw[key], key)
        require(int(r["samples"]) == samples and int(r["elapsed_ns"]) > 0, key)
        slots.add(slot)
        raw[key][repeat] = int(r["elapsed_ns"]) / samples
    times = {}
    batch_rows = []
    for group, (count, samples, rounds, methods, phases) in plans.items():
        for phase in phases:
            for method in methods:
                t = []
                for batch in range(count):
                    key = group, batch, method, phase
                    require(len(raw[key]) == rounds, key)
                    t.append(median(raw[key].values()))
                    batch_rows.append(
                        {
                            "family": group[0],
                            "n": group[1],
                            "phase": phase,
                            "method": method,
                            "batch": batch,
                            "samples": samples,
                            "median_ns": t[-1],
                        }
                    )
                times[group, method, phase] = t
    write(folder, "batches", batch_rows)
    return times


def execution(folder, plans, metrics):
    data = defaultdict(list)
    lengths = {}
    for r in rows(folder, "words"):
        group = r["family"], int(r["n"])
        for method in plans[group][3]:
            key = group, method, int(r["batch"]), int(r["item"])
            lengths[key] = r["hash"], int(r[method])
    for r in rows(folder, "moves"):
        n = int(r["n"])
        group = r["family"], n
        key = group, r["method"], int(r["batch"]), int(r["item"])
        k, width, swaps = map(int, (r["flips"], r["total_length"], r["swaps"]))
        require(lengths.pop(key) == (r["hash"], k), key)
        require(2 * k <= width <= n * k and swaps >= k and 0 <= width - 2 * swaps <= k, key)
        data[group, r["method"]].append((width, swaps))
    require(not lengths, "missing array costs")
    output = []
    for r in metrics:
        g = r["family"], r["n"]
        widths, swaps = zip(*data[g, r["method"]])
        size = len(widths)
        require(size == r["stacks"], g)
        output.append(
            {
                "family": g[0],
                "n": g[1],
                "method": r["method"],
                "stacks": size,
                "median_ns": r["median_ns"],
                "mean_flips": r["mean_flips"],
                "mean_total_length": sum(widths) / size,
                "mean_swaps": sum(swaps) / size,
                "max_swaps": max(swaps),
            }
        )
    write(folder, "execution", output)


def summarize(folder):
    plans = load_plan(folder)
    times = timing(folder, plans)
    totals = defaultdict(Counter)
    maxima = Counter()
    wins = defaultdict(Counter)
    refinements, seen, distinct = Counter(), set(), set()
    for r in rows(folder, "words"):
        group = r["family"], int(r["n"])
        n = group[1]
        count, samples, _, methods, _ = plans[group]
        batch, item = int(r["batch"]), int(r["item"])
        key = group, batch, item
        require(0 <= batch < count and 0 <= item < samples and key not in seen, key)
        seen.add(key)
        distinct.add((n, r["hash"]))
        counts = {m: int(r[m]) for m in methods}
        total = totals[group]
        total["instances"] += 1
        for method, v in counts.items():
            limit = (
                (5 * n + 5) // 3
                if method.startswith("gates")
                else (18 * n + 22) // 11
                if method == "chitturi"
                else cap(n)
            )
            require(int(r["gaps"]) <= v <= limit, (key, method, v))
            if method + "82" in counts:
                require(v == counts[method + "82"], (key, method))
            total[method] += v
            maxima[group, method] = max(v, maxima[group, method])
            for new in ("quick", "array", method.removesuffix("82")):
                if new in counts and new != method:
                    diff = counts[new] - v
                    wins[group, new, method][(diff > 0) - (diff < 0)] += 1
        if "array" in counts:
            source = int(r["array_source"])
            total["array_fallback"] += int(source >= 200)
            total["array_split"] += int(source == 17)
            total["array_near"] += int(source == 18)
        if "quick" in counts:
            source = int(r["quick_source"])
            total["quick_fallback"] += int(source >= 200)
            total["quick_retry"] += int(source == 15)
            total["quick_repair"] += int(source == 16)
        if "chitturi" in counts:
            uses = int(r["c_refinement"])
            refinements[group, batch] += uses
            total["stacks_refined"] += int(uses > 0)
            for name in (
                "c_direct",
                "c_paid",
                "c_terminal",
                "c_simple",
                "c_table",
                "c_other",
                "c_refinement",
            ):
                total[name] += int(r[name])
    metrics, comparisons, coverage = [], [], []
    for g, (batches, samples, rounds, methods, phases) in plans.items():
        total = totals[g]
        stacks = batches * samples
        require(total["instances"] == stacks, g)
        clean = [i for i in range(batches) if not refinements[g, i]]
        stats = (
            "quick_fallback",
            "quick_retry",
            "quick_repair",
            "array_fallback",
            "array_split",
            "array_near",
            "stacks_refined",
            "c_direct",
            "c_paid",
            "c_terminal",
            "c_simple",
            "c_table",
            "c_other",
            "c_refinement",
        )
        coverage.append(
            dict(
                family=g[0],
                n=g[1],
                stacks=stacks,
                clean_batches=len(clean),
                batches=batches,
                **{k: total[k] for k in stats},
            )
        )
        for phase in phases:
            for ref in methods:
                base = times[g, ref, phase]
                metrics.append(
                    {
                        "family": g[0],
                        "n": g[1],
                        "phase": phase,
                        "method": ref,
                        "stacks": stacks,
                        "batches": batches,
                        "rounds": rounds,
                        "median_ns": median(base),
                        "p95_batch_ns": sorted(base)[math.ceil(0.95 * batches) - 1],
                        "mean_flips": total[ref] / stacks,
                        "max_flips": maxima[g, ref],
                    }
                )
                for new in ("quick", "array", ref.removesuffix("82")):
                    if new == ref or new not in methods:
                        continue
                    proposed = times[g, new, phase]
                    paired = [a / b for a, b in zip(base, proposed, strict=True)]
                    lo, hi = interval(paired)
                    clean_ratio = ""
                    if ref == "chitturi" and clean:
                        clean_ratio = median(paired[i] for i in clean)
                    w = wins[g, new, ref]
                    require(sum(w.values()) == stacks, (g, new, ref))
                    comparisons.append(
                        {
                            "family": g[0],
                            "n": g[1],
                            "phase": phase,
                            "method": new,
                            "baseline": ref,
                            "stacks": stacks,
                            "batches": batches,
                            "paired_speedup": median(paired),
                            "ci_low": lo,
                            "ci_high": hi,
                            "faster_batches": sum(x > 1 for x in paired),
                            "clean_speedup": clean_ratio,
                            "mean_flip_delta": (total[new] - total[ref]) / stacks,
                            "fewer": w[-1],
                            "tied": w[0],
                            "more": w[1],
                        }
                    )
    if all(spec[-1] == ["apply"] for spec in plans.values()):
        execution(folder, plans, metrics)
    write(folder, "metrics", metrics)
    write(folder, "comparisons", comparisons)
    write(folder, "coverage", coverage)
    print(
        f"{folder.name} passed {len(seen)} stack checks across {len(plans)} groups, "
        f"{len(distinct)} input signatures"
    )


if __name__ == "__main__":
    for arg in sys.argv[1:]:
        summarize(Path(arg))
