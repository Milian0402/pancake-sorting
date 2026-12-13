"""Time the original and the faster Lean selectors with a warm process each.

Build the portable trial first. Then run:
python3 lean_cost.py /path/to/old/certified /path/to/new/certified .build/lean
"""

import csv
import os
import random
import sys
import time
from contextlib import contextmanager
from pathlib import Path
from statistics import median

from python_cost import engine, independent, methods_for_run, native


@contextmanager
def session(executable):
    previous = os.environ.get("PANCAKE_LEAN")
    os.environ["PANCAKE_LEAN"] = str(executable.resolve(strict=True))
    try:
        with engine.lean_session() as select:
            yield select
    finally:
        if previous is None:
            del os.environ["PANCAKE_LEAN"]
        else:
            os.environ["PANCAKE_LEAN"] = previous


def check(ok, *msg):
    if not ok:
        raise ValueError(msg)


def requests_for_stack(p, word, base, fast, gates, chitturi, quick):
    # Bind this stack and its proposal once, outside the timed section.
    return {
        "list_selector": lambda: base(p, [word]),
        "tree_selector": lambda: fast(p, [word]),
        "list_pipeline": lambda: engine.sort(p, "quick", session=base),
        "tree_pipeline": lambda: engine.sort(p, "quick", session=fast),
        "gates": lambda: engine._lean(p, [gates(p)], fast, native),
        "chitturi": lambda: engine._lean(p, [chitturi(p)], fast, native),
        "quick": lambda: engine._lean(p, [quick(p)], fast, native),
    }


def run(old, new, dest):
    dest.mkdir(exist_ok=True, parents=True)
    gates, chitturi, quick, _, _ = methods_for_run(False)
    with (
        session(old) as base,
        session(new) as fast,
        (dest / "times.csv").open("w") as times,
        (dest / "metrics.csv").open("w") as metrics,
    ):
        raw = csv.writer(times, lineterminator="\n")
        summary = csv.writer(metrics, lineterminator="\n")
        raw.writerow(["n", "batch", "round", "position", "method", "elapsed_ns", "flips"])
        summary.writerow(
            [
                "n",
                "batches",
                "rounds",
                "method",
                "median_ns",
                "paired_ratio",
                "quick_faster_batches",
                "replacements",
            ]
        )
        for n in [8, 64, 127, 128, 160, 192, 224, 256, 512, 1000, 2048, 4096, 8192, 16384]:
            batches = 11 if n <= 8192 else 7
            rounds = 3 if n <= 1000 else 2
            changes = {"gates": 0, "chitturi": 0, "quick": 0}
            totals = {}
            for i in range(batches):
                rng = random.Random((0xB47CDE << 32) + 32 * n + i)
                p = rng.sample(range(n), n)
                word = quick(p)
                proposals = {"gates": gates(p), "chitturi": chitturi(p), "quick": word}
                check(all(independent(p, w) for w in proposals.values()), "bad proposal", n, i)
                funcs = requests_for_stack(p, word, base, fast, gates, chitturi, quick)
                ready = {name: fn() for name, fn in funcs.items()}
                check(
                    all(
                        ready[name] == ready["quick"]
                        for name in funcs
                        if name not in ("gates", "chitturi")
                    ),
                    "selector mismatch",
                    n,
                    i,
                )
                for name, proposal in proposals.items():
                    result = ready[name]
                    check(
                        independent(p, result) and len(result) <= min(len(proposal), engine.cap(n)),
                        "certified replay",
                        n,
                        i,
                        name,
                    )
                    changes[name] += proposal != result
                order = list(funcs)
                rng.shuffle(order)
                batch = {name: [] for name in order}
                for r in range(rounds):
                    offset = r * len(order) // rounds
                    for j, name in enumerate(order[offset:] + order[:offset]):
                        fn = funcs[name]
                        start = time.perf_counter_ns()
                        result = fn()
                        elapsed = time.perf_counter_ns() - start
                        check(result == ready[name] and elapsed > 0, "time or output", n, i, name)
                        raw.writerow([n, i, r, j, name, elapsed, len(result)])
                        batch[name].append(elapsed)
                for name, values in batch.items():
                    totals.setdefault(name, []).append(median(values))
            for name in funcs:
                paired = (
                    "tree_selector"
                    if name.endswith("_selector")
                    else "tree_pipeline"
                    if name.endswith("_pipeline")
                    else "quick"
                )
                ratios = [x / y for x, y in zip(totals[name], totals[paired], strict=True)]
                summary.writerow(
                    [
                        n,
                        batches,
                        rounds,
                        name,
                        median(totals[name]),
                        median(ratios),
                        sum(v > 1 for v in ratios),
                        changes.get(name, changes["quick"]),
                    ]
                )
            times.flush()
            metrics.flush()
            print("Lean timings complete", n, flush=True)


if __name__ == "__main__":
    run(*map(Path, sys.argv[1:]))
