"""Median per input over rotating orders. All compared functions include their own validation."""

import argparse
import functools
import json
import platform
import statistics
import sys
import time
from pathlib import Path
from random import Random

import pancakes
from corpora import development, fresh


def timed(name, methods, ps, repeats, out):
    ns = {key: [[] for _ in ps] for key in methods}
    words = {}
    for key, func in methods.items():
        words[key] = [func(p) for p in ps]
        for p, w in zip(ps, words[key]):
            if not pancakes.replay(p, w):
                raise RuntimeError(f"Unsorted input for {key}")
    keys = list(methods)
    # A full block of m passes places each method in each position once.
    # Alternate forward and reverse blocks. Equal warm-ups outside timing.
    rng = Random(765312)
    for r in range(repeats):
        order = keys[::-1] if (r // len(keys)) % 2 else keys[:]
        offset = r % len(keys)
        sequence = order[offset:] + order[:offset]
        schedule = list(range(len(ps)))
        rng.shuffle(schedule)
        for key in sequence:
            f = methods[key]
            for p in ps[:5]:
                f(p)
            for i in schedule:
                p = ps[i]
                t0 = time.perf_counter_ns()
                cuts = f(p)
                ns[key][i].append(time.perf_counter_ns() - t0)
                if cuts != words[key][i]:
                    raise RuntimeError("Unexpected change within one run")
    medians = {k: [statistics.median(v) for v in rows] for k, rows in ns.items()}
    avg = {k: round(statistics.mean(map(len, v)), 4) for k, v in words.items()}
    ms = {k: round(statistics.median(v) * 1e-6, 6) for k, v in medians.items()}
    print(name, len(ps), repeats, avg, ms, flush=True)
    report = {
        "group": name,
        "stacks": len(ps),
        "repeats": repeats,
        "flips": avg,
        "ms": ms,
        "raw_ns": ns,
        "python": sys.version,
        "system": platform.system(),
        "arch": platform.machine(),
    }
    out.write(json.dumps(report) + "\n")
    out.flush()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("baseline", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--methods", nargs="+", default=["80fast", "80dual", *pancakes.MODES])
    parser.add_argument("--rounds", type=int)
    parser.add_argument("--development", action="store_true")
    parser.add_argument("--seed", type=lambda s: int(s, 0), default=0x3AEA9F1C)
    parser.add_argument("--n", type=int, nargs="+", default=[200, 1000])
    parser.add_argument("--limit", type=int)
    args = parser.parse_args()
    sys.path.insert(0, str(args.baseline.resolve() / "experiments"))
    import pancake

    pancake.lib()
    if pancakes._load() is None:
        raise RuntimeError("Build the native library first")
    methods = {"80fast": pancake.fast, "80dual": pancake.dual}
    if "79" in args.methods:
        methods["79"] = pancake.benchmark_pr().sort
    methods.update({key: functools.partial(pancakes.sort, mode=key) for key in pancakes.MODES})
    selected = {k: methods[k] for k in args.methods}
    generator = (
        development(args.baseline / "proof21/challenge.txt")
        if args.development
        else fresh(args.seed)
    )
    with args.output.open("w") as out:
        for name, ps in generator:
            if name in [f"{s}-{n}" for s in ("uniform", "random") for n in args.n]:
                timed(name, selected, ps[: args.limit], args.rounds or len(selected), out)
