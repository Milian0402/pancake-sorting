"""Reconstruct the numerical exhibits from the bundled trial records.

Run with Python 3.11 or later. No files are modified. For a full independent
review of the original measurement archive, also run
proof85/benchmarks/classical/results/verify.py.
"""

import csv
import gzip
import io
import json
import math
import statistics as st
import zipfile
from collections import Counter, defaultdict
from hashlib import sha256
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SOLVER = ROOT / "proof85"
DATA = ROOT / "data"
GCC_HASH = "2108c0b4a436aa18369a9e53a6b1d1e469621cab1d22ad9f6b4d0c89bfaa2619"
ARCHIVE = SOLVER / "benchmarks/classical/results/measurements.zip"
METHODS = ("quick", "gates", "chitturi", "gates-direct")
COMPILERS = ("Apple Clang 21", "GCC 16.2")
med = st.median


def verify_table(name, rows):
    """Match both the displayed precision and the ordering of every row."""
    path = DATA / (name + ".csv")
    with path.open(newline="") as stream:
        actual = csv.DictReader(stream)
        if actual.fieldnames != list(rows[0]):
            raise ValueError(f"{path.name} has unexpected columns")
        for i, (a, b) in enumerate(zip(actual, rows, strict=True), start=2):
            if a.keys() != b.keys():
                raise ValueError(f"{path.name} row {i} has unexpected columns")
            for key, expected in b.items():
                if a[key] != str(expected):
                    raise ValueError(
                        f"{path.name} row {i}, {key}: {a[key]} != {expected}"
                    )
    print(f"{path.name}  {len(rows):,} rows match")


def read(trials, trial, table="times"):
    """Read one CSV from the original measurement archive, without extracting it."""
    with io.TextIOWrapper(trials.open(f"trials/{trial}/{table}.csv")) as stream:
        yield from csv.DictReader(stream)


def ci(r):
    """Conservative two-sided sign interval with at least 95% nominal coverage."""
    n = len(r)
    valid = [
        i
        for i in range(1, n // 2 + 1)
        if sum(math.comb(n, j) for j in range(i)) * 40 <= 2**n
    ]
    m = max(valid)
    return sorted(r)[m - 1], sorted(r)[-m]


def ratio(a, b):
    return med(i / j for i, j in zip(a, b, strict=True))


def dp(x, p=3):
    return f"{x:.{p}f}"


def batch_times(batches, samples, n, ids, omit=0):
    """Keep the original batch pairing when changing the rounds included."""
    return {
        m: [
            med(batches[n, b, t][m] for t in range(omit, 8)) / samples[n, b]
            for b in sorted(ids)
        ]
        for m in METHODS
    }


def sensitivity(compiler, batches, samples, counts):
    """Recompute ratios before rounding, with one vote per tested size."""
    for omit in (0, 1, 2):
        ratios = {}
        for n, ids in counts.items():
            times = batch_times(batches, samples, n, ids, omit)
            for m in METHODS[1:]:
                ratios[n, m] = ratio(times[m], times["quick"])
        for minimum in (2, 16):
            sizes = [n for n in counts if n >= minimum]
            stacks = sum(samples[n, b] for n in sizes for b in counts[n])
            for m in METHODS[1:]:
                values = [ratios[n, m] for n in sizes]
                r = med(values)
                yield dict(
                    compiler=compiler,
                    min_n=min(sizes),
                    max_n=max(sizes),
                    sizes=len(sizes),
                    stacks=stacks,
                    batches=sum(len(counts[n]) for n in sizes),
                    rounds_omitted=omit,
                    rounds_used=8 - omit,
                    baseline="alternate_gates" if m == "gates-direct" else m,
                    baseline_over_quick=dp(r, 6),
                    time_saved_pct=dp(100 * (1 - 1 / r), 1),
                    sizes_favoring_quick=sum(v > 1 for v in values),
                )


def planning(trials):
    """Check that the two runs share a schedule, then pair within each batch."""
    source = list(read(trials, "uniform"))
    contents = gzip.decompress((DATA / "gcc-times.csv.gz").read_bytes())
    if sha256(contents).hexdigest() != GCC_HASH:
        raise ValueError("GCC measurement file changed")
    second = list(csv.DictReader(io.StringIO(contents.decode("ascii"))))
    assert len(source) == len(second) == 47040
    for a, b in zip(source, second, strict=True):
        assert a.keys() == b.keys() and all(
            a[k] == b[k] for k in a if k != "elapsed_ns"
        )
        assert int(a["elapsed_ns"]) > 0 and int(b["elapsed_ns"]) > 0
    summaries = []
    measurements = []
    comparisons = []
    for compiler, records in zip(COMPILERS, [source, second]):
        batches = defaultdict(dict)
        samples = {}
        counts = defaultdict(set)
        orders = defaultdict(dict)
        for x in records:
            if x["phase"] != "checked":
                continue
            n, b, t, m = int(x["n"]), int(x["batch"]), int(x["round"]), x["method"]
            assert m in METHODS and m not in batches[n, b, t]
            assert samples.setdefault((n, b), int(x["samples"])) == int(x["samples"])
            batches[n, b, t][m] = int(x["elapsed_ns"])
            orders[n, b, t][int(x["position"])] = m
            counts[n].add(b)
        assert (
            len(batches) == 5880
            and len(counts) == 31
            and sum(samples.values()) == 130285
        )
        # The complete eight-round cycle puts each checked method in each
        # timing slot once. Omitting rounds is a sensitivity check only.
        for n, b in samples:
            cycle = [orders[n, b, t] for t in range(8)]
            for slot in range(8):
                assert sorted(r[slot] for r in cycle if slot in r) == sorted(METHODS)
        for (n, b, t), r in sorted(batches.items()):
            assert len(orders[n, b, t]) == 4 and set(orders[n, b, t]).issubset(range(8))
            measurements.append(
                dict(
                    compiler=compiler,
                    n=n,
                    batch=b,
                    stacks=samples[n, b],
                    round=t,
                    order="".join(
                        "QGCA"[METHODS.index(orders[n, b, t][i])]
                        if i in orders[n, b, t]
                        else "."
                        for i in range(8)
                    ),
                    quick_ns=r["quick"],
                    gates_ns=r["gates"],
                    chitturi_ns=r["chitturi"],
                    alternate_gates_ns=r["gates-direct"],
                )
            )
        for n, ids in sorted(counts.items()):
            row = dict(
                compiler=compiler,
                n=n,
                stacks=sum(samples[n, b] for b in ids),
                batches=len(ids),
            )
            raw = batch_times(batches, samples, n, ids)
            for m in METHODS:
                a = m if m != "gates-direct" else "alternate_gates"
                row[a + "_ns"] = f"{med(raw[m]):.3f}"
                if m == "quick":
                    continue
                r = [b / q for b, q in zip(raw[m], raw["quick"])]
                lo, hi = ci(r)
                row[a + "_over_quick"] = f"{med(r):.6f}"
                row[a + "_ci_low"] = f"{lo:.6f}"
                row[a + "_ci_high"] = f"{hi:.6f}"
                row["quick_wins_vs_" + a] = sum(k > 1 for k in r)
                assert med(r) > 1
            summaries.append(row)
        comparisons.extend(sensitivity(compiler, batches, samples, counts))
        for a in ("gates", "chitturi", "alternate_gates"):
            sel = [r for r in summaries if r["compiler"] == compiler]
            print(
                compiler,
                a,
                "savings",
                round(100 * (1 - 1 / med(float(r[a + "_over_quick"]) for r in sel)), 1),
                "wins",
                sum(r["quick_wins_vs_" + a] for r in sel),
                "uncertain at",
                [r["n"] for r in sel if float(r[a + "_ci_low"]) <= 1],
            )
    verify_table("planning", summaries)
    verify_table("rounds", measurements)
    verify_table("sensitivity", comparisons)


def word_counts(trials):
    """Compare the actual lengths, retaining ties and losses separately."""
    counts = defaultdict(Counter)
    finger = set()
    for r in read(trials, "uniform", "words"):
        n = int(r["n"])
        finger.add(r["hash"])
        acc = counts[n]
        acc["stacks"] += 1
        acc["supplemented"] += int(r["c_refinement"]) > 0
        q = int(r["quick"])
        assert q <= (17327 * n - 5775) // 10830
        acc["quick_total"] += q
        for m in ("gates", "chitturi"):
            g = int(r[m])
            acc[m + "_total"] += g
            for p, val in (("fewer", q < g), ("equal", q == g), ("more", q > g)):
                acc[p + "_vs_" + m] += val
    assert len(finger) == 102602
    total = sum(counts.values(), Counter())
    assert [
        total[k]
        for k in ("stacks", "supplemented", "more_vs_gates", "more_vs_chitturi")
    ] == [130285, 584, 11469, 11827]
    verify_table("flips", [dict(n=n, **v) for n, v in sorted(counts.items())])


def grouped(trials, t, phase=None):
    g = defaultdict(lambda: defaultdict(lambda: defaultdict(list)))
    for row in read(trials, t):
        if phase and row.get("phase") != phase:
            continue
        g[row.get("family", "shuffled"), int(row["n"])][row["method"]][
            int(row["batch"])
        ].append((int(row["elapsed_ns"]), int(row.get("samples", 1))))
    for (family, n), d in sorted(g.items()):
        b = sorted(next(iter(d.values())))
        assert all(sorted(v) == b for v in d.values())
        amounts = [{s for v in d.values() for _, s in v[i]} for i in b]
        assert all(len(s) == 1 for s in amounts)
        samples = sum(next(iter(s)) for s in amounts)
        yield (
            family,
            n,
            samples,
            {
                m: [med(e for e, s in w[i]) / w[i][0][1] for i in b]
                for m, w in d.items()
            },
        )


def coverage(trials):
    """The fresh filtered sample omits stacks that require an extra 2009 rule."""
    covered = []
    discarded = Counter(int(a["n"]) for a in read(trials, "covered", "excluded"))
    assert all(int(a["c_refinement"]) == 0 for a in read(trials, "covered", "words"))
    for f, n, s, d in grouped(trials, "covered", "checked"):
        g = ratio(d["chitturi"], d["quick"])
        covered.append(
            dict(
                n=n,
                retained=s,
                excluded=discarded[n],
                batches=len(d["quick"]),
                quick_ns=dp(med(d["quick"])),
                chitturi_ns=dp(med(d["chitturi"])),
                chitturi_over_quick=dp(g, 6),
            )
        )
        assert g > 1
    assert (
        len(covered) == 31
        and sum(discarded.values()) == 395
        and sum(r["retained"] for r in covered) == 88621
    )
    verify_table("coverage", covered)


def execution(trials):
    """Physical timings include the work of applying the word to an array."""
    execution = []
    for t in ("delivery", "motion"):
        moving = defaultdict(list)
        flips = defaultdict(list)
        for a in read(trials, t, "moves"):
            k = a["family"], int(a["n"]), a["method"]
            moving[k].append(int(a["swaps"]))
            flips[k].append(int(a["flips"]))
        for f, n, s, d in grouped(trials, t, "apply"):
            q = d["quick"]
            ar = d["array"]
            row = dict(sample=t, family=f, n=n, stacks=s, batches=len(q))
            for m in ("quick", "array", "gates", "chitturi"):
                k = f, n, m
                assert len(moving[k]) == s
                row[m + "_ns"] = dp(med(d[m]))
                row[m + "_swaps"] = dp(st.mean(moving[k]))
                row[m + "_flips"] = dp(st.mean(flips[k]))
                if m != "array":
                    row[m + "_over_array"] = dp(ratio(d[m], ar), 6)
            row["swaps_saved_fraction"] = (
                dp(1 - sum(moving[f, n, "array"]) / sum(moving[f, n, "quick"]), 8)
                if sum(moving[f, n, "quick"])
                else ""
            )
            execution.append(row)
            if t == "motion":
                assert all(
                    min(i - j for i, j in zip(d[m], ar)) > 0
                    for m in ("gates", "chitturi")
                )
    sel = [a for a in execution if a["family"] == "uniform" and a["n"] > 2304]
    assert len(sel) == 11 and all(float(a["quick_over_array"]) > 1 for a in sel)
    assert round(100 * med(float(a["swaps_saved_fraction"]) for a in sel), 1) == 11.2
    assert sum(a["batches"] for a in execution if a["sample"] == "motion") == 396
    verify_table("execution", execution)


def certification(trials):
    """Compare the original and accelerated Lean selectors."""
    cert = []
    for f, n, s, d in grouped(trials, "lean"):
        a = dict(n=n, stacks=s)
        for task in ("selector", "pipeline"):
            b = d["list_" + task]
            c = d["tree_" + task]
            a["old_" + task + "_ns"] = dp(med(b))
            a["new_" + task + "_ns"] = dp(med(c))
            a[task + "_ratio"] = dp(ratio(b, c), 6)
        cert.append(a)
    verify_table("certification", cert)


def shorter():
    """Match the three historical solver lengths on each individual stack."""
    short = []
    for line in (SOLVER / "benchmarks/results.jsonl").read_text().splitlines():
        d = json.loads(line)
        v = d["lengths"]
        for i, (older, mid, new) in enumerate(
            zip(v["79"], v["80fewer"], v["short"], strict=True)
        ):
            short.append(
                dict(
                    family=d["group"],
                    sample=i,
                    early=older,
                    intermediate=mid,
                    short=new,
                    best_of_short_and_early=min(new, older),
                )
            )
    assert [
        sum(d[k] for d in short)
        for k in ("early", "intermediate", "short", "best_of_short_and_early")
    ] == [631402, 558851, 555465, 555462]
    assert sum(d["short"] < d["early"] for d in short) == 3148
    assert len(short) == 3724
    verify_table("shorter", short)


def other_inputs(trials):
    """Keep the supplementary plans separate from the primary study."""
    extra = []
    for plan in ("repeat", "validation", "structured", "large"):
        for f, n, s, d in grouped(trials, plan, "checked"):
            row = dict(
                sample=plan,
                family=f,
                n=n,
                stacks=s,
                batches=len(d["quick"]),
                quick_ns=dp(med(d["quick"])),
            )
            for m in ["gates", "chitturi"]:
                row[m + "_ns"] = dp(med(d[m]))
                a = [v / w for v, w in zip(d[m], d["quick"])]
                row[m + "_over_quick"] = dp(med(a), 6)
                row["wins_vs_" + m] = sum(v > 1 for v in a)
                lo, hi = ci(a) if len(a) >= 6 else (None, None)
                row[m + "_lo"] = dp(lo, 6) if lo else ""
                row[m + "_hi"] = dp(hi, 6) if hi else ""
            extra.append(row)
    sel = [x for x in extra if x["sample"] != "large"]
    lost = [
        (x["family"], x["n"])
        for x in sel
        if min(float(x[a + "_over_quick"]) for a in ("gates", "chitturi")) <= 1
    ]
    assert len(sel) == 198 and len(lost) == 13 and all(f == "sorted" for f, n in lost)
    verify_table("other-inputs", extra)


def python_calls(trials):
    """Pair each baseline with three Quick entry points on identical batches."""
    adapter = []
    paths = {"direct": "direct_quick", "adapter": "quick", "public": "public_quick"}
    methods = {"gates", "chitturi", *paths.values()}
    for p in ("python", "cpython"):
        d = defaultdict(lambda: defaultdict(lambda: defaultdict(dict)))
        slots = defaultdict(dict)
        counts = {}
        for row in read(trials, p, "python_times"):
            n, b, t, pos = (int(row[k]) for k in ("n", "batch", "round", "position"))
            m = row["method"]
            elapsed, size = int(row["elapsed_ns"]), int(row["samples"])
            assert m in methods and elapsed > 0 and size > 0
            assert 0 <= t < 5 and 0 <= pos < 5
            assert t not in d[n][m][b] and pos not in slots[n, b, t]
            assert counts.setdefault((n, b), size) == size
            d[n][m][b][t] = elapsed / size
            slots[n, b, t][pos] = m
        for n, b in counts:
            for pos in range(5):
                assert {slots[n, b, t][pos] for t in range(5)} == methods
        saved = {int(r["n"]): r for r in read(trials, p, "python_summary")}
        assert saved.keys() == d.keys()
        for n, raw in sorted(d.items()):
            ids = sorted(raw["quick"])
            ts = {k: [med(v[i].values()) for i in ids] for k, v in raw.items()}
            count = sum(counts[n, i] for i in ids)
            assert count == int(saved[n]["stacks"])
            a = dict(
                adapter="portable" if p == "python" else "extension",
                n=n,
                stacks=count,
                batches=len(ts["quick"]),
            )
            for k in ("direct_quick", "public_quick", "quick", "gates", "chitturi"):
                a[k + "_ns"] = dp(med(ts[k]))
            for label, method in paths.items():
                for m, code in (("gates", "gp"), ("chitturi", "c09")):
                    r = ratio(ts[m], ts[method])
                    assert math.isclose(r, float(saved[n][f"{code}_over_{label}"]))
                    a[f"{m}_over_{label}"] = dp(r, 6)
            a["adapter_over_direct"] = dp(ratio(ts["quick"], ts["direct_quick"]), 6)
            adapter.append(a)
    verify_table("python-calls", adapter)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so the consistency checks stay enabled.")
    with zipfile.ZipFile(ARCHIVE) as trials:
        planning(trials)
        word_counts(trials)
        coverage(trials)
        execution(trials)
        certification(trials)
        shorter()
        other_inputs(trials)
        python_calls(trials)
