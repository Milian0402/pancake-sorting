"""Estimate a constant physical cost per flip at which a slower method catches up.

Run with a legacy trial directory. Results give costs in nanoseconds.
"""

import csv
import sys
from collections import defaultdict
from pathlib import Path
from statistics import mean


def crossover(folder):
    samples = defaultdict(list)
    with (folder / "batches.csv").open("r", encoding="utf-8") as f:
        for row in csv.DictReader(f):
            if row["phase"] == "checked":
                key = row["family"], row["n"], row["method"]
                samples[key].append(float(row["median_ns"]))
    rows = []
    with (folder / "comparisons.csv").open("r", encoding="utf-8") as f:
        for row in csv.DictReader(f):
            if row["phase"] != "checked" or row["method"] != "quick":
                continue
            family, n, other = row["family"], row["n"], row["baseline"]
            dt = mean(samples[family, n, other]) - mean(samples[family, n, "quick"])
            flips = float(row["mean_flip_delta"])
            cross = dt / flips if dt * flips > 0 else None
            rows.append(
                {
                    "family": family,
                    "n": n,
                    "baseline": other,
                    "baseline_minus_quick_ns": dt,
                    "quick_extra_flips": flips,
                    "crossover_ns_per_flip": "" if cross is None else cross,
                    "lower_at_zero_cost": "quick" if dt > 0 else other,
                    "lower_above_crossover": (other if dt > 0 else "quick") if cross else "",
                }
            )
    return rows


if __name__ == "__main__":
    data = crossover(Path(sys.argv[1]))
    writer = csv.DictWriter(sys.stdout, list(data[0]), lineterminator="\n")
    writer.writeheader()
    writer.writerows(data)
