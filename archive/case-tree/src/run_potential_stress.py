#!/usr/bin/env python3
"""Run the deterministic block-length stress suite for the 11/10 candidate.

Each compact scan is independent. ``--jobs`` runs several single-threaded
scanners concurrently, while ``--shard i:n`` partitions the stable sorted
pattern list exactly for local or distributed reproduction. ``--metadata-only``
validates the suite shape without launching the C++ scanner.
"""

from __future__ import annotations

import argparse
import csv
import itertools
import json
import math
import os
import random
import subprocess
from concurrent.futures import ThreadPoolExecutor, as_completed
from dataclasses import dataclass
from pathlib import Path


@dataclass(frozen=True)
class ScanResult:
    global_index: int
    pattern: tuple[int, ...]
    returncode: int
    row: dict[str, str]


def state_count(pattern: tuple[int, ...]) -> int:
    oriented = sum(length > 1 for length in pattern)
    return math.factorial(len(pattern)) * (1 << oriented)


def patterns(state_cap: int) -> list[tuple[int, ...]]:
    result: set[tuple[int, ...]] = set()
    for block_count in range(2, 7):
        for pattern in itertools.combinations_with_replacement(
            range(1, 7), block_count
        ):
            if state_count(pattern) <= state_cap:
                result.add(pattern)

    for block_count in range(2, 11):
        # Deliberately retain this family above state_cap. It is the only
        # ten-atom family and has no orientation factor.
        result.add((1,) * block_count)

    for length in range(2, 9):
        for block_count in range(2, 7):
            pattern = (length,) * block_count
            if state_count(pattern) <= state_cap:
                result.add(pattern)

    manual = (
        (1, 2, 3, 3, 4, 4),
        (1, 1, 2, 3, 4, 5),
        (1, 2, 2, 3, 3, 5),
        (1, 2, 3, 4, 5, 6),
        (1, 1, 1, 2, 3, 5, 8),
        (1, 2, 2, 3, 4, 4, 5),
        (1, 2, 3, 3, 4, 5, 6),
        (1, 2, 3, 4, 5, 6, 7),
        (1, 1, 2, 2, 3, 3, 4, 4),
    )
    for value in manual:
        pattern = tuple(sorted(value))
        if state_count(pattern) <= state_cap:
            result.add(pattern)

    generator = random.Random(20260804)
    for block_count, target in ((7, 140), (8, 40)):
        created = 0
        attempts = 0
        while created < target and attempts < 100_000:
            attempts += 1
            pattern = tuple(
                sorted(generator.randint(1, 9) for _ in range(block_count))
            )
            if state_count(pattern) > state_cap or sum(pattern) > 40:
                continue
            if pattern not in result:
                result.add(pattern)
                created += 1
        if created != target:
            raise RuntimeError(
                f"could generate only {created} of {target} seeded "
                f"{block_count}-block patterns"
            )

    return sorted(result, key=lambda item: (len(item), sum(item), item))


def parse_shard(value: str) -> tuple[int, int]:
    try:
        index_text, count_text = value.split(":", 1)
        index, count = int(index_text), int(count_text)
    except (ValueError, TypeError) as error:
        raise argparse.ArgumentTypeError("shard must have form INDEX:COUNT") from error
    if count < 1 or index < 0 or index >= count:
        raise argparse.ArgumentTypeError("shard must satisfy 0 <= INDEX < COUNT")
    return index, count


def scan_one(
    binary: str,
    depth: int,
    omp_threads: int,
    global_index: int,
    pattern: tuple[int, ...],
) -> ScanResult:
    process = subprocess.run(
        [binary, str(depth), *(str(length) for length in pattern)],
        text=True,
        stdout=subprocess.PIPE,
        stderr=subprocess.DEVNULL,
        env={**os.environ, "OMP_NUM_THREADS": str(omp_threads)},
        check=False,
    )
    lines = process.stdout.strip().splitlines()
    if len(lines) < 2:
        raise RuntimeError(
            f"scanner produced no CSV row for {pattern}; "
            f"returncode={process.returncode}"
        )
    row = next(csv.DictReader(lines))
    if process.returncode not in (0, 1):
        raise RuntimeError(f"scanner failed for {pattern}: {process.returncode}")

    failure_count = int(row["failures"])
    if (process.returncode == 0) != (failure_count == 0):
        raise RuntimeError(
            f"scanner status mismatch for {pattern}: "
            f"returncode={process.returncode}, failures={failure_count}"
        )

    expected = {
        "blocks": len(pattern),
        "pancakes": sum(pattern),
        "states": state_count(pattern),
    }
    actual = {key: int(row[key]) for key in expected}
    if actual != expected:
        raise RuntimeError(
            f"scanner metadata mismatch for {pattern}: "
            f"expected={expected}, actual={actual}"
        )
    return ScanResult(global_index, pattern, process.returncode, row)


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--binary", default="./compact_potential_frontier")
    parser.add_argument("--depth", type=int, default=32)
    parser.add_argument("--state-cap", type=int, default=2_000_000)
    parser.add_argument(
        "--limit", type=int, default=0, help="use only the first N suite patterns"
    )
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--omp-threads", type=int, default=0)
    parser.add_argument("--shard", type=parse_shard, default=(0, 1))
    parser.add_argument("--metadata-only", action="store_true")
    parser.add_argument("--out", type=Path)
    parser.add_argument(
        "--expected",
        type=Path,
        help="compare stable fields with a retained full-suite summary",
    )
    args = parser.parse_args()

    if args.depth < 1 or args.state_cap < 1 or args.jobs < 1:
        parser.error("--depth, --state-cap and --jobs must be positive")
    if args.limit < 0 or args.omp_threads < 0:
        parser.error("--limit and --omp-threads must be nonnegative")

    if args.expected and args.metadata_only:
        parser.error("--expected requires scanner execution")

    suite_cases = patterns(args.state_cap)
    selected_cases = suite_cases[: args.limit] if args.limit else suite_cases
    shard_index, shard_count = args.shard
    indexed_cases = [
        (global_index, pattern)
        for global_index, pattern in enumerate(selected_cases)
        if global_index % shard_count == shard_index
    ]

    omp_threads = args.omp_threads or (
        1 if args.jobs > 1 else int(os.environ.get("OMP_NUM_THREADS", "4"))
    )
    if omp_threads < 1:
        parser.error("OpenMP thread count must be positive")

    failures: list[dict[str, object]] = []
    maximum_states = max(
        (state_count(pattern) for _, pattern in indexed_cases), default=0
    )
    maximum_pancakes = max((sum(pattern) for _, pattern in indexed_cases), default=0)
    maximum_blocks = max((len(pattern) for _, pattern in indexed_cases), default=0)

    if not args.metadata_only:
        completed = 0
        with ThreadPoolExecutor(max_workers=args.jobs) as executor:
            futures = {
                executor.submit(
                    scan_one,
                    args.binary,
                    args.depth,
                    omp_threads,
                    global_index,
                    pattern,
                ): (global_index, pattern)
                for global_index, pattern in indexed_cases
            }
            for future in as_completed(futures):
                result = future.result()
                if result.returncode == 1:
                    failures.append(
                        {
                            "global_index": result.global_index,
                            "lengths": result.pattern,
                            "result": result.row,
                        }
                    )
                completed += 1
                if completed % 100 == 0 or completed == len(indexed_cases):
                    print(
                        f"done={completed}/{len(indexed_cases)} "
                        f"failures={len(failures)}",
                        flush=True,
                    )

    failures.sort(key=lambda item: int(item["global_index"]))
    summary = {
        "potential": "11S+18B+3H+2SB+BB-4T+2U+J",
        "flip_cost": 10,
        "patterns": len(indexed_cases),
        "total_patterns": len(suite_cases),
        "total_selected_patterns": len(selected_cases),
        "global_indices": [index for index, _ in indexed_cases],
        "failures": len(failures),
        "maximum_blocks": maximum_blocks,
        "maximum_pancakes": maximum_pancakes,
        "maximum_states": maximum_states,
        "selection_state_cap": args.state_cap,
        "depth": args.depth,
        "jobs": args.jobs,
        "omp_threads_per_job": omp_threads,
        "shard_index": shard_index,
        "shard_count": shard_count,
        "metadata_only": args.metadata_only,
        "failure_details": failures,
    }
    print(json.dumps(summary, indent=2))
    if args.out:
        args.out.write_text(json.dumps(summary, indent=2) + "\n")
    if args.expected:
        if shard_count != 1 or args.limit > 0:
            parser.error("--expected requires the complete unsharded selected suite")
        expected = json.loads(args.expected.read_text())
        stable_fields = (
            "potential",
            "flip_cost",
            "patterns",
            "failures",
            "maximum_blocks",
            "maximum_pancakes",
            "maximum_states",
            "selection_state_cap",
            "depth",
            "failure_details",
        )
        actual_stable = {field: summary[field] for field in stable_fields}
        expected_stable = {field: expected[field] for field in stable_fields}
        if actual_stable != expected_stable:
            raise RuntimeError(
                "retained stress summary differs: "
                f"actual={actual_stable!r} expected={expected_stable!r}"
            )
        print(f"retained stress summary verified: {args.expected}", flush=True)
    return 0 if not failures else 1


if __name__ == "__main__":
    raise SystemExit(main())
