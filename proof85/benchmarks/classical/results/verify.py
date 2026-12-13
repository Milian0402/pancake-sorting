"""Recompute the saved benchmark summaries independently of summarize.py.

Reads CSVs directly from the data archive. The C++ driver performs the
separate replay and exact-output checks on each fresh benchmark run.
"""

import argparse
from collections import Counter, defaultdict
from csv import DictReader, DictWriter
from hashlib import sha256
from math import comb, isclose
from pathlib import Path
from statistics import median
from zipfile import Path as ZipPath
from zipfile import ZipFile

from cost_per_flip import crossover

HERE = Path(__file__).resolve().parent
ARCHIVE = HERE / "measurements.zip"
DIGEST = "508d703f70a01fd9d1843fe8cf26aa4253f9f431967098f221107eb2d520a164"

METHODS = [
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
]
PHASES = {"c": "checked", "u": "core", "a": "apply"}
AUX = ["c_direct", "c_paid", "c_terminal", "c_simple", "c_table", "c_other", "c_search"]


def read(folder, stem):
    f = folder / (stem + ".csv")
    with f.open("r", encoding="utf-8") as stream:
        yield from DictReader(stream)


def check(test, *where):
    if not test:
        raise ValueError(f"{where}")


def compare(row, column, expected):
    actual = row[column]
    if expected is None:
        check(actual == "", row, column)
    else:
        check(
            isclose(float(actual), expected, rel_tol=2e-13, abs_tol=1e-14),
            column,
            expected,
            actual,
            row,
        )


def index(folder, name, fields):
    values = {}
    for r in read(folder, name):
        key = tuple(r[f] for f in fields.split())
        check(key not in values, folder, name, key)
        values[key] = r
    return values


def band(ratios):
    ordered = sorted(ratios)
    n = len(ordered)
    indices = [i for i in range(n // 2) if sum(comb(n, j) for j in range(i + 1)) / 2**n <= 0.025]
    if not indices:
        return None, None
    i = max(indices)
    return ordered[i], ordered[-1 - i]


def bound(method, size):
    if method.startswith("gates"):
        return (5 * size + 5) // 3
    if method == "chitturi":
        return (18 * size + 22) // 11
    if size < 6:
        return [0, 0, 1, 3, 4, 5][size]
    if size == 11:
        return 13
    saved = max((size - 724) // 2166, 0)
    return min((8 * size - saved - 4) // 5, max(2 * size - 10, size + 1))


def native(folder, words_from=None):
    specs = {}
    for line in (folder / "plan").read_text().splitlines():
        if line.strip() and not line.startswith("#"):
            family, n, batches, samples, rounds, methods, phases = line.split()
            check((family, n) not in specs, line)
            specs[family, n] = (
                int(batches),
                int(samples),
                int(rounds),
                [METHODS[int(i, 16)] for i in methods],
                [PHASES[i] for i in phases],
            )
    metrics = index(folder, "metrics", "family n phase method")
    comps = index(folder, "comparisons", "family n phase method baseline")
    coverage = index(folder, "coverage", "family n")
    extended = "stacks_refined" in next(iter(coverage.values()))
    steps = "c_refinement" if extended else "c_search"
    stacks_key = "stacks_refined" if extended else "stacks_searched"
    fields = AUX[:-1] + [steps]
    batches = index(folder, "batches", "family n phase method batch")
    durations = defaultdict(dict)
    slots = set()
    for r in read(folder, "times"):
        g = r["family"], r["n"]
        count, samples, rounds, methods, phases = specs[g]
        i, j, position = map(int, (r["batch"], r["round"], r["position"]))
        check(0 <= i < count and 0 <= j < rounds and 0 <= position < len(methods) * len(phases), r)
        check((g, i, j, position) not in slots, r)
        slots.add((g, i, j, position))
        item = (*g, r["phase"], r["method"], r["batch"])
        check(item in batches and j not in durations[item] and int(r["samples"]) == samples, r)
        val = int(r["elapsed_ns"])
        check(val > 0, r)
        durations[item][j] = val
    digest = sha256()
    values = defaultdict(list)
    counts = defaultdict(Counter)
    searched = defaultdict(set)
    seen = set()
    for r in read(words_from or folder, "words"):
        g = r["family"], r["n"]
        count, samples, rounds, methods, phases = specs[g]
        i, j = int(r["batch"]), int(r["item"])
        check(0 <= i < count and 0 <= j < samples and (g, i, j) not in seen, r)
        seen.add((g, i, j))
        digest.update(repr((g, i, j, r["hash"], int(r["gaps"]))).encode())
        for method in methods:
            v = int(r[method])
            check(0 <= int(r["gaps"]) <= v <= bound(method, int(g[1])), method, r)
            if method + "82" in methods:
                check(r[method] == r[method + "82"], r)
            values[g, method].append(v)
        if "array" in methods:
            route = int(r["array_source"])
            counts[g]["array_fallback"] += route >= 200
            counts[g]["array_split"] += route == 17
            counts[g]["array_near"] += route == 18
        if "quick" in methods:
            route = int(r["quick_source"])
            counts[g]["quick_retry"] += route == 15
            counts[g]["quick_repair"] += route == 16
            counts[g]["quick_fallback"] += route >= 200
        if "chitturi" in methods:
            for field in fields:
                counts[g][field] += int(r[field])
            if int(r[steps]) > 0:
                searched[g].add(i)
                counts[g][stacks_key] += 1
    for g, (count, samples, rounds, methods, phases) in specs.items():
        total = count * samples
        cov = coverage.pop(g)
        compare(cov, "stacks", total)
        compare(cov, "batches", count)
        compare(cov, "clean_batches", count - len(searched[g]))
        for field in ["quick_retry", "quick_repair", "quick_fallback", stacks_key, *fields]:
            compare(cov, field, counts[g][field])
        if "array" in methods:
            for field in ("array_fallback", "array_split", "array_near"):
                compare(cov, field, counts[g][field])
        for phase in phases:
            ts = {}
            for m in methods:
                key = (*g, phase, m)
                row = metrics.pop(key)
                times = []
                for i in range(count):
                    k = (*key, str(i))
                    d = durations.pop(k)
                    check(len(d) == rounds, k)
                    t = median(d.values()) / samples
                    b = batches.pop(k)
                    compare(b, "median_ns", t)
                    compare(b, "samples", samples)
                    times.append(t)
                ts[m] = times
                flips = values[g, m]
                check(len(flips) == total, key)
                for col, expected in {
                    "stacks": total,
                    "batches": count,
                    "rounds": rounds,
                    "mean_flips": sum(flips) / total,
                    "max_flips": max(flips),
                    "median_ns": median(times),
                    "p95_batch_ns": sorted(times)[(95 * count - 1) // 100],
                }.items():
                    compare(row, col, expected)
            for m in methods:
                for candidate in {"quick", "array", m.removesuffix("82")} - {m}:
                    if candidate not in methods:
                        continue
                    row = comps.pop((*g, phase, candidate, m))
                    ratios = [a / b for a, b in zip(ts[m], ts[candidate])]
                    deltas = [x - y for x, y in zip(values[g, candidate], values[g, m])]
                    clean = [t for i, t in enumerate(ratios) if i not in searched[g]]
                    lo, hi = band(ratios)
                    for col, expected in {
                        "stacks": total,
                        "batches": count,
                        "paired_speedup": median(ratios),
                        "faster_batches": sum(v > 1 for v in ratios),
                        "ci_low": lo,
                        "ci_high": hi,
                        "mean_flip_delta": sum(deltas) / total,
                        "fewer": sum(v < 0 for v in deltas),
                        "tied": deltas.count(0),
                        "more": sum(v > 0 for v in deltas),
                        "clean_speedup": median(clean) if m == "chitturi" and clean else None,
                    }.items():
                        compare(row, col, expected)
    check(not any((metrics, comps, coverage, batches, durations)), folder, "extra results")
    print(folder.name, len(specs), "groups,", len(seen), "stacks,", len(slots), "timings verified")
    return digest.digest()


def execution(folder):
    table = index(folder, "execution", "family n method")
    metrics = index(folder, "metrics", "family n method")
    rows = index(folder, "words", "family n batch item")
    sums = defaultdict(list)
    for r in read(folder, "moves"):
        f, n, method = r["family"], r["n"], r["method"]
        item = rows[f, n, r["batch"], r["item"]]
        check(item["hash"] == r["hash"] and item.pop(method) == r["flips"], r)
        k, width, pairs = map(int, (r["flips"], r["total_length"], r["swaps"]))
        check(2 * k <= width <= int(n) * k and k <= pairs and 0 <= width - 2 * pairs <= k, r)
        sums[f, n, method].append((width, pairs))
    for key, row in table.items():
        m = metrics.pop(key)
        widths, swaps = zip(*sums.pop(key))
        check(row["stacks"] == m["stacks"] and len(widths) == int(m["stacks"]), row)
        check(row["median_ns"] == m["median_ns"] and row["mean_flips"] == m["mean_flips"], row)
        compare(row, "mean_total_length", sum(widths) / len(widths))
        compare(row, "mean_swaps", sum(swaps) / len(swaps))
        compare(row, "max_swaps", max(swaps))
    check(not sums and not metrics, "extra array results")
    print("Physical execution totals verified on", len(rows), "stacks")


def python_runs(folder):
    summary = index(folder, "python_summary", "n")
    methods = ["gates", "chitturi", "quick", "public_quick"]
    if "direct_quick_ns" in next(iter(summary.values())):
        methods.append("direct_quick")
    samples, raw = {}, defaultdict(list)
    slots, rounds = set(), set()
    for r in read(folder, "python_times"):
        n, b, m = r["n"], int(r["batch"]), r["method"]
        s = int(r["samples"])
        i, j = int(r["round"]), int(r["position"])
        check((n,) in summary and m in methods and s == samples.setdefault(n, s) and s > 0, r)
        check(
            b >= 0 and 0 <= i < len(methods) and 0 <= j < len(methods) and int(r["elapsed_ns"]) > 0,
            r,
        )
        check((n, b, i, j) not in slots and (n, b, i, m) not in rounds, r)
        slots.add((n, b, i, j))
        rounds.add((n, b, i, m))
        raw[n, b, m].append(int(r["elapsed_ns"]) / s)
    for (n,), row in summary.items():
        batches, remainder = divmod(int(row["stacks"]), samples[n])
        check(not remainder and batches > 0, row)
        medians = defaultdict(list)
        for method in methods:
            for i in range(batches):
                rs = raw.pop((n, i, method))
                check(len(rs) == len(methods), n, method, i)
                medians[method].append(median(rs))
            compare(row, method + "_ns", median(medians[method]))
        for candidate, ending in [
            ("quick", "adapter"),
            ("public_quick", "public"),
            ("direct_quick", "direct"),
        ]:
            for baseline, tag in [("gates", "gp"), ("chitturi", "c09")]:
                col = tag + "_over_" + ending
                if col in row:
                    compare(
                        row,
                        col,
                        median(x / y for x, y in zip(medians[baseline], medians[candidate])),
                    )
    check(not raw, folder, "extra timings")
    print(folder.name, len(summary), "sizes,", len(slots), "Python timings verified")


def lean_runs(folder):
    expected = index(folder, "metrics", "n method")
    raw = defaultdict(list)
    slots, rounds, flips = set(), set(), {}
    methods = [
        "list_selector",
        "tree_selector",
        "list_pipeline",
        "tree_pipeline",
        "gates",
        "chitturi",
        "quick",
    ]
    for row in read(folder, "times"):
        n, m = row["n"], row["method"]
        i, r, pos = (int(row[c]) for c in ("batch", "round", "position"))
        x, size = int(row["elapsed_ns"]), int(row["flips"])
        item = expected[n, m]
        check(m in methods and x > 0 and 0 <= size <= bound("quick", int(n)), row)
        check(0 <= i < int(item["batches"]) and 0 <= r < int(item["rounds"]), row)
        check(0 <= pos < len(methods) and (n, i, r, pos) not in slots, row)
        check((n, i, r, m) not in rounds, row)
        slots.add((n, i, r, pos))
        rounds.add((n, i, r, m))
        proposal = m if m in ("gates", "chitturi") else "quick"
        check(flips.setdefault((n, i, proposal), size) == size, row)
        raw[n, m, i].append(x)
    for n in {key[0] for key in expected}:
        med = defaultdict(list)
        count = int(expected[n, "quick"]["batches"])
        for m in methods:
            row = expected[n, m]
            check(int(row["batches"]) == count, row)
            for i in range(count):
                times = raw.pop((n, m, i))
                check(len(times) == int(row["rounds"]), row)
                med[m].append(median(times))
            compare(row, "median_ns", median(med[m]))
        for m in methods:
            row = expected[n, m]
            ref = (
                "tree_pipeline"
                if m.endswith("_pipeline")
                else "tree_selector"
                if m.endswith("_selector")
                else "quick"
            )
            stats = [a / b for a, b in zip(med[m], med[ref])]
            compare(row, "paired_ratio", median(stats))
            compare(row, "quick_faster_batches", sum(x > 1 for x in stats))
    check(not raw, folder, "extra measurements")
    print(folder.name, len(slots), "Lean timing rows verified")


def memory(folder):
    table = index(folder, "memory", "n method")
    raw = index(folder, "processes", "n method sample")
    num = len(raw)
    for (n, m), row in table.items():
        peaks, cold = [], []
        for i in range(int(row["processes"])):
            r = raw.pop((n, m, str(i)))
            t, p = int(r["first_ns"]), int(r["peak_bytes"])
            check(t > 0 and p >= int(r["initial_bytes"]) > 0, r)
            check(0 <= int(r["flips"]) <= bound(m, int(n)), r)
            peaks.append(p)
            cold.append(t)
        compare(row, "median_peak_bytes", median(peaks))
        compare(row, "max_peak_bytes", max(peaks))
        compare(row, "median_first_ns", median(cold))
    check(not raw, folder, "extra processes")
    print(num, "process records verified")


def covered(folder):
    groups = {}
    for r in read(folder, "coverage"):
        check(r["c_refinement"] == r["stacks_refined"] == "0", r)
        check(r["clean_batches"] == r["batches"], r)
        batches = int(r["batches"])
        groups[r["n"]] = batches, int(r["stacks"]) // batches
    discarded = 0
    for r in read(folder, "excluded"):
        batches, samples = groups[r["n"]]
        check(r["family"] == "covered" and int(r["c_refinement"]) > 0, r)
        check(0 <= int(r["batch"]) < batches and 0 <= int(r["item"]) < samples, r)
        check(0 <= int(r["hash"], 16) < 2**64, r)
        discarded += 1
    print("Verified zero supplementary rules in covered and", discarded, "excluded draws")


def uniform_summary(folder):
    metrics = index(folder, "metrics", "n phase method")
    comps = index(folder, "comparisons", "n phase method baseline")
    for item in read(folder, "coverage"):
        n = item["n"]
        row = {k: item[k] for k in ("n", "stacks", "batches", "stacks_refined")}
        for name in ("quick", "gates", "chitturi"):
            m = metrics[n, "checked", name]
            row[name + "_ns"] = f"{float(m['median_ns']):.3f}"
            row[name + "_flips"] = f"{float(m['mean_flips']):.3f}"
            if name != "quick":
                pair = comps[n, "checked", "quick", name]
                for col in ("paired_speedup", "ci_low", "ci_high"):
                    row[name + "_" + col] = f"{float(pair[col]):.6f}"
                row[name + "_batches_won_by_quick"] = pair["faster_batches"]
        yield row


def verify_costs(trials):
    saved = list(read(trials, "crossover"))
    for actual, expected in zip(saved, crossover(trials / "legacy"), strict=True):
        check(actual.keys() == expected.keys(), "crossover columns")
        for key, value in expected.items():
            if isinstance(value, float):
                compare(actual, key, value)
            else:
                check(actual[key] == value, key, actual)


def check_rerun(root):
    # Duplicate lengths, route choices and exclusion records are stored
    # once. The second run records its own file hashes, timings and totals.
    print("Portability recheck")
    for name in (
        "uniform",
        "structured",
        "repeat",
        "validation",
        "covered",
        "smoke",
        "equivalence",
    ):
        first = root / "trials" / name
        second = root / "recheck" / name
        for key in ("plan", "coverage.csv"):
            check((first / key).read_bytes() == (second / key).read_bytes(), name, key)
        keys = ["words.csv"]
        if name == "covered":
            keys.append("excluded.csv")
        for key in keys:
            checksum = (second / (key + ".sha256")).read_text().strip()
            check(sha256((first / key).read_bytes()).hexdigest() == checksum, name, key)
        native(second, words_from=first)


def verify(archive, write_summary):
    root = ZipPath(archive)
    trials = root / "trials"
    shared = ("uniform", "structured", "legacy", "repeat", "large")
    plans = (
        *shared,
        "validation",
        "smoke",
        "equivalence",
        "covered",
        "execute",
        "execute-check",
        "motion",
        "motion-checked",
        "delivery",
        "delivery-checked",
    )
    signatures = {}
    for name in plans:
        saved = trials / name
        plan = HERE.parent / "plans" / name
        check((saved / "plan").read_bytes() == plan.read_bytes(), name, "plan mismatch")
        signatures[name] = native(saved)
    covered(trials / "covered")
    for name in ("execute", "execute-check", "motion", "delivery"):
        execution(trials / name)
    for name in ("motion", "delivery"):
        check(signatures[name] == signatures[name + "-checked"], name, "input mismatch")
    lean_runs(trials / "lean")
    memory(trials / "footprint")
    verify_costs(trials)
    for name in ("python", "cpython"):
        python_runs(trials / name)
        python_runs(root / "dispatch" / name)
    check_rerun(root)
    print("Earlier array measurements")
    for name in ("execute", "execute-check"):
        earlier = root / "prior-array" / name
        check(native(earlier) == signatures[name], name, "array input mismatch")
        execution(earlier)
    print("Initial measurements")
    for name in shared:
        earlier = root / "initial" / name
        check(signatures[name] == native(earlier), name, "initial and final inputs differ")
    python_runs(root / "initial" / "python")

    rows = list(uniform_summary(trials / "uniform"))
    if write_summary:
        with (HERE / "uniform.csv").open("w", newline="") as out:
            writer = DictWriter(out, list(rows[0]), lineterminator="\n")
            writer.writeheader()
            writer.writerows(rows)
    check(rows == list(read(HERE, "uniform")), "uniform.csv differs from the measurements")
    for name in ("gates", "chitturi"):
        ratios = [float(r[name + "_paired_speedup"]) for r in rows]
        print(
            f"Quick vs {name}: {sum(r > 1 for r in ratios)}/{len(rows)} lower paired "
            f"medians, {1 - 1 / median(ratios):.1%} less time at the median ratio"
        )
    print("All saved summaries and paired inputs passed.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write-summary", action="store_true", help="regenerate uniform.csv")
    args = parser.parse_args()
    check(sha256(ARCHIVE.read_bytes()).hexdigest() == DIGEST, "wrong measurement archive")
    with ZipFile(ARCHIVE) as archive:
        verify(archive, args.write_summary)
