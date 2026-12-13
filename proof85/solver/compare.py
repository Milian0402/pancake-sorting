"""Cross-check every output on the same input and save the complete flip counts."""

import argparse
import collections
import hashlib
import json
import statistics
import sys
from pathlib import Path

import pancakes
from corpora import development, fresh


def bench(name, cases, old, target, include_fallback):
    pr = old.benchmark_pr().sort
    methods = ["79", "80fast", "80dual"]
    if include_fallback:
        methods.extend(["80fallback", "80fewer"])
    methods.extend(pancakes.MODES)
    lengths = {f: [] for f in methods}
    previous_stats = collections.Counter()
    misses = collections.Counter()
    digest = hashlib.sha256()
    for i, p in enumerate(cases):
        digest.update((json.dumps(p) + "\n").encode())
        w = {
            "79": pr(p),
            "80fast": old.fast(p, stats=previous_stats),
            "80dual": old.dual(p, stats=previous_stats),
        }
        if include_fallback:
            w["80fallback"] = old.fallback(p)
            # All benchmark inputs have n>=10. Reuse exactly the three
            # answers compared by PR 80's fewer function.
            assert len(p) >= 10
            w["80fewer"] = min((w["80dual"], w["80fallback"], w["79"]), key=len)
        for mode in pancakes.MODES:
            stats = {}
            w[mode] = pancakes.sort(p, mode, stats=stats)
            misses[mode] += int(stats["lean"])
        for f, cuts in w.items():
            n = len(p)
            limit = (
                (13 * n + 6) // 8
                if f == "79"
                else (old.bound(n) if f.startswith("80") else pancakes.cap(n))
            )
            if not pancakes.replay(p, cuts) or len(cuts) > limit:
                raise RuntimeError((name, i, f, p, cuts))
            lengths[f].append(len(cuts))
        if not len(w["short"]) <= len(w["balanced"]) <= len(w["sprint"]):
            raise RuntimeError(f"Mode order at {name} {i}")

    def versus(a, b):
        values = [(x > y) - (x < y) for x, y in zip(lengths[a], lengths[b])]
        return [values.count(j) for j in (-1, 0, 1)]

    report = {
        "group": name,
        "stacks": len(cases),
        "sha256": digest.hexdigest(),
        "previous_misses": previous_stats["fallback"],
        "misses": misses,
        "means": {f: round(statistics.mean(v), 4) for f, v in lengths.items()},
        "maxima": {f: max(v) for f, v in lengths.items()},
        "comparisons": {
            m: {f: versus(m, f) for f in methods if f not in pancakes.MODES} for m in pancakes.MODES
        },
    }
    print(json.dumps(report), flush=True)
    target.write(json.dumps(dict(**report, lengths=lengths)) + "\n")
    target.flush()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "baseline", type=Path, help="Checkout of PR 80 with experiments/beam.so built"
    )
    parser.add_argument("output", type=Path)
    parser.add_argument("--development", action="store_true")
    parser.add_argument("--seed", type=lambda x: int(x, 0), default=0x3AEA9F1C)
    parser.add_argument(
        "--fallback", action="store_true", help="also load the large optional PR 80 tables"
    )
    parser.add_argument("--only", nargs="+")
    args = parser.parse_args()
    sys.path.insert(0, str(args.baseline.resolve() / "experiments"))
    import pancake

    pancake.lib()
    generator = (
        development(args.baseline / "proof21/challenge.txt")
        if args.development
        else fresh(args.seed)
    )
    with args.output.open("w") as out:
        for name, cases in generator:
            if not args.only or name in args.only:
                bench(name, cases, pancake, out, args.fallback)
