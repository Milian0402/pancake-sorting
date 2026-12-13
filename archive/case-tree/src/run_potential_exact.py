#!/usr/bin/env python3
"""Reproduce the exact target-dihedral frontier table through n=12."""

from __future__ import annotations

import argparse
import csv
import re
import subprocess
import time
from pathlib import Path


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--binary", default="./potential_frontier")
    parser.add_argument("--max-n", type=int, default=12)
    parser.add_argument("--depth", type=int, default=20)
    parser.add_argument("--out", type=Path, default=Path("potential_frontier_exact.tsv"))
    parser.add_argument("--expected", type=Path, help="compare non-timing columns with a retained table")
    args = parser.parse_args()

    rows = []
    for size in range(4, args.max_n + 1):
        started = time.perf_counter()
        process = subprocess.run(
            [args.binary, str(size), str(args.depth)],
            text=True,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            check=False,
        )
        if process.returncode != 0:
            raise RuntimeError(process.stderr)
        output = list(csv.DictReader(process.stdout.strip().splitlines()))
        if len(output) != 1:
            raise RuntimeError(f"unexpected scanner output for n={size}")
        result = output[0]
        failures_by_depth = []
        for line in process.stderr.splitlines():
            match = re.fullmatch(r"depth=(\d+) failures=(\d+) worst=(-?\d+)", line)
            if match:
                failures_by_depth.append(tuple(map(int, match.groups())))
        peak_failures = max((failure for _, failure, _ in failures_by_depth), default=0)
        last_nonzero = max(
            (depth for depth, failure, _ in failures_by_depth if failure),
            default=0,
        )
        row = {
            "n": size,
            "orbits": int(result["orbits"]),
            "covered_permutations": int(result["covered_permutations"]),
            "closing_depth": int(result["closing_depth"]),
            "last_nonzero_depth": last_nonzero,
            "peak_failures": peak_failures,
            "seconds": f"{time.perf_counter() - started:.3f}",
        }
        rows.append(row)
        print(row, flush=True)

    with args.out.open("w", newline="") as output_file:
        writer = csv.DictWriter(output_file, fieldnames=rows[0].keys(), delimiter="\t")
        writer.writeheader()
        writer.writerows(rows)

    if args.expected:
        with args.expected.open(newline="") as expected_file:
            expected_rows = list(csv.DictReader(expected_file, delimiter="\t"))
        stable_fields = (
            "n",
            "orbits",
            "covered_permutations",
            "closing_depth",
            "last_nonzero_depth",
            "peak_failures",
        )
        actual = [{field: str(row[field]) for field in stable_fields} for row in rows]
        expected = [
            {field: row[field] for field in stable_fields} for row in expected_rows
        ]
        if actual != expected:
            raise RuntimeError(
                f"retained exact table differs: actual={actual!r} expected={expected!r}"
            )
        print(f"retained exact table verified: {args.expected}", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
