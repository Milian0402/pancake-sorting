#!/usr/bin/env python3
"""Replay committed endpoint-potential exact results with the C++ scanner."""

from __future__ import annotations

import argparse
import csv
import os
import subprocess
from pathlib import Path


RESULT_FIELDS = (
    "preset",
    "n",
    "singleton_weight",
    "block_weight",
    "top_discount",
    "bottom_discount",
    "flip_cost",
    "coefficient_numerator",
    "coefficient_denominator",
    "depth_limit",
    "complete_depth",
    "complete",
    "orbits",
    "permutations",
    "first_closed_depth",
    "failures",
    "worst_deficit",
    "witness",
)


def command_for(scanner: str, row: dict[str, str]) -> list[str]:
    command = [scanner, row["n"]]
    if row["preset"] == "custom":
        command += [
            "--weights",
            row["singleton_weight"],
            row["block_weight"],
            row["top_discount"],
            row["bottom_discount"],
            row["flip_cost"],
        ]
    else:
        command += ["--preset", row["preset"]]
    return command


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("scanner")
    parser.add_argument("expected_csv")
    parser.add_argument("--min-n", type=int, default=0)
    parser.add_argument("--max-n", type=int, default=10**9)
    parser.add_argument("--preset", action="append", dest="presets")
    parser.add_argument("--threads", type=int, default=0)
    args = parser.parse_args()

    with Path(args.expected_csv).open() as handle:
        expected = list(csv.DictReader(handle))
    selected = [
        row
        for row in expected
        if args.min_n <= int(row["n"]) <= args.max_n
        and (not args.presets or row["preset"] in args.presets)
    ]
    if not selected:
        parser.error("no expected rows matched the filters")

    environment = dict(os.environ)
    if args.threads > 0:
        environment["OMP_NUM_THREADS"] = str(args.threads)

    errors = 0
    for row in selected:
        command = command_for(args.scanner, row)
        completed = subprocess.run(
            command,
            capture_output=True,
            text=True,
            env=environment,
            check=False,
        )
        if completed.returncode not in (0, 1):
            print("command failed:", " ".join(command))
            print(completed.stderr)
            errors += 1
            continue
        actual_rows = list(csv.DictReader(completed.stdout.splitlines()))
        if len(actual_rows) != 1:
            print("unexpected scanner output:", " ".join(command))
            print(completed.stdout)
            errors += 1
            continue
        actual = actual_rows[0]
        differences = {
            field: (row.get(field, ""), actual.get(field, ""))
            for field in RESULT_FIELDS
            if row.get(field, "") != actual.get(field, "")
        }
        if differences:
            print("mismatch:", " ".join(command))
            for field, (wanted, got) in differences.items():
                print(f"  {field}: expected {wanted!r}, got {got!r}")
            errors += 1
        else:
            print(
                f"verified preset={row['preset']} n={row['n']} "
                f"failures={row['failures']} depth={row['first_closed_depth']}"
            )

    print(f"rows={len(selected)} errors={errors}")
    return 1 if errors else 0


if __name__ == "__main__":
    raise SystemExit(main())
