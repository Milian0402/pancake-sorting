"""Time four warm Python calls on the same inputs and audit the saved records.

Median, 95th percentile and paired comparisons use four calls per method
per stack. Every method occupies each position in the call order once.
The checked method includes the embedded Lean verifier in its timing.
"""

import argparse
import csv
from pathlib import Path
import platform
from random import Random
from statistics import median
import subprocess
import sys
from time import perf_counter_ns

ROOT = Path(__file__).resolve().parents[2]
SIZES = (8, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 24)
COUNT = 1_000
SEED = 5_059_127
METHODS = ("sprint", "short", "proposal", "checked")
ROUNDS = range(len(METHODS))


def stacks(n):
    rng = Random(SEED + n)
    for _ in range(COUNT):
        yield rng.sample(range(n), n)


def pack(a):
    return " ".join(map(str, a))


def replay(p, cs):
    q = p.copy()
    for k in cs:
        assert type(k) is int and 2 <= k <= len(q)
        q[:k] = reversed(q[:k])
    assert q == list(range(len(q))), (p, cs)


def measure(output, pancakes):
    sys.path.insert(0, str(ROOT))
    from exact import sort
    from exact.runner import proposal

    if pancakes._load() is None:
        raise RuntimeError("Build the proof85 native library first")
    methods = {
        "sprint": lambda p: pancakes.sort(p, mode="sprint"),
        "short": lambda p: pancakes.sort(p, mode="short"),
        "proposal": proposal,
        "checked": lambda p: sort(p, mode="checked"),
    }
    names = ["n", "index", "stack", "sprint_word", "short_word", "exact_word"]
    names.extend(f"{m}_ns_{j + 1}" for m in METHODS for j in ROUNDS)
    print(platform.system(), platform.machine(), platform.python_version(), flush=True)
    with output.open("w", newline="") as file:
        writer = csv.DictWriter(file, names, lineterminator="\n")
        writer.writeheader()
        for n in SIZES:
            for p in (list(range(n)), list(reversed(range(n))), next(stacks(n))):
                for call in methods.values():
                    replay(p, call(p))
            for i, p in enumerate(stacks(n)):
                original = p.copy()
                row = dict(n=n, index=i, stack=pack(p))
                words = {}
                for j in ROUNDS:
                    offset = (i + j) % len(METHODS)
                    for m in METHODS[offset:] + METHODS[:offset]:
                        call = methods[m]
                        start = perf_counter_ns()
                        word = call(p)
                        elapsed = perf_counter_ns() - start
                        assert original == p and words.setdefault(m, word) == word
                        replay(p, word)
                        row[f"{m}_ns_{j + 1}"] = elapsed
                assert words["checked"] == words["proposal"]
                row.update(sprint_word=pack(words["sprint"]), short_word=pack(words["short"]),
                           exact_word=pack(words["checked"]))
                writer.writerow(row)
            file.flush()
            print(f"Measured n={n}", flush=True)


def summarize(rows):
    for m in METHODS:
        times = sorted(r[m] / 1000 for r in rows)
        p95 = times[(95 * len(times) - 1) // 100]
        print(f"{m:>9}  {sum(r[m + '_flips'] for r in rows):7} flips, "
              f"{median(times):8.3f} median, {p95:8.3f} p95, {max(times):10.3f} max (us)")
    for m in ("sprint", "short", "proposal"):
        wins = sum(r["checked"] < r[m] for r in rows)
        tied = sum(r["checked"] == r[m] for r in rows)
        shorter = sum(r["checked_flips"] < r[m + "_flips"] for r in rows)
        print(f"Checked vs {m}: {shorter} shorter, {wins} faster, {tied} equal time.")


def audit(path, pancakes):
    """Regenerate the sample, replay all three words and ask standalone Lean for minima."""
    rows = []
    distinct = set()
    with path.open(newline="") as file:
        reader = csv.DictReader(file)
        for n in SIZES:
            requests = []
            for i, p in enumerate(stacks(n)):
                record = next(reader)
                assert (int(record["n"]), int(record["index"])) == (n, i)
                assert record["stack"] == pack(p)
                distinct.add(tuple(p))
                r = {}
                for m in METHODS:
                    t = [int(record[f"{m}_ns_{j + 1}"]) for j in ROUNDS]
                    assert min(t) > 0
                    r[m] = median(t)
                for m in ("sprint", "short", "exact"):
                    word = list(map(int, record[m + "_word"].split()))
                    replay(p, word)
                    r[m + "_flips"] = len(word)
                r["proposal_flips"] = r["checked_flips"] = r["exact_flips"]
                for m in ("sprint", "short"):
                    assert r["exact_flips"] <= r[m + "_flips"] <= pancakes.cap(n)
                requests.append(pack(p) + "|" + record["exact_word"] + "\n")
                rows.append(r)
            response = subprocess.run(
                [ROOT / "exact" / ".build" / "exact", "--verify"],
                input="".join(requests), text=True, stdout=subprocess.PIPE, check=True,
            )
            assert response.stdout.splitlines() == ["true"] * COUNT
            print(f"n={n}, {COUNT} verified")
            summarize(rows[-COUNT:])
        assert next(reader, None) is None
    savings = [min(r["sprint_flips"], r["short_flips"]) - r["checked_flips"] for r in rows]
    print(f"\n{len(rows)} inputs, {len(distinct)} distinct, {sum(d > 0 for d in savings)} "
          f"strict improvements over both, {sum(savings)} flips saved over the better result.")
    summarize(rows)


def main():
    if not __debug__:
        raise RuntimeError("Enable Python assertions for this benchmark")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--proof85", type=Path, default=ROOT / "proof85")
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--output", type=Path, help="Record a fresh run and check it")
    group.add_argument("--audit", type=Path, help="Check a previous run without timing again")
    args = parser.parse_args()
    sys.path.insert(0, str(args.proof85.resolve()))
    from solver import pancakes

    if args.output:
        measure(args.output, pancakes)
    audit(args.output or args.audit, pancakes)


if __name__ == "__main__":
    main()
