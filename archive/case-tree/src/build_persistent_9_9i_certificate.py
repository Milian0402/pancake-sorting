#!/usr/bin/env python3
"""Build the compact two-return 9-9i escape certificate.

Search outputs are discovery artifacts.  This builder keeps only the concrete
flip words used by the proof and regenerates every symbolic case from the
audited return-mode constructor.
"""

from __future__ import annotations

import argparse
import csv
import json
from pathlib import Path

from audit_persistent_9_9i_modes import exact_double_persistent_return_modes
from cyclic_cases import _expand_at, write_cases


OBSERVATION_POLICY = {
    18: 12,
    19: 12,
    89: 12,
    102: 9,
    116: 12,
    122: 11,
    267: 12,
}


def load_passes(paths: list[Path]) -> dict[str, tuple[int, tuple[int, ...]]]:
    passes: dict[str, tuple[int, tuple[int, ...]]] = {}
    for path in paths:
        with path.open(newline="") as handle:
            for row in csv.DictReader(handle, delimiter="\t"):
                if row["status"] != "pass":
                    continue
                candidate = (int(row["depth"]), tuple(map(int, row["path"].split(","))))
                previous = passes.get(row["id"])
                if previous is None or candidate < previous:
                    passes[row["id"]] = candidate
    return passes


def write_paths(path: Path, rows: list[tuple[str, int, tuple[int, ...]]]) -> None:
    with path.open("w", newline="") as handle:
        writer = csv.writer(handle, delimiter="\t", lineterminator="\n")
        writer.writerow(("id", "depth", "path"))
        for case_id, depth, cuts in rows:
            writer.writerow((case_id, depth, ",".join(map(str, cuts))))


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--fixed-results", action="append", type=Path, required=True)
    parser.add_argument("--observed-results", type=Path, required=True)
    parser.add_argument("--out-dir", type=Path, default=Path("data"))
    args = parser.parse_args()

    modes = exact_double_persistent_return_modes()
    if len(modes) != 286:
        raise AssertionError(f"expected 286 modes, got {len(modes)}")
    args.out_dir.mkdir(parents=True, exist_ok=True)

    modes_path = args.out_dir / "persistent_9_9i_two_return_modes.tsv"
    write_cases(
        modes_path,
        ((f"exact-double-{index}", "", case) for index, case in enumerate(modes)),
    )

    fixed_passes = load_passes(args.fixed_results)
    fixed_rows: list[tuple[str, int, tuple[int, ...]]] = []
    for index in range(len(modes)):
        if index in OBSERVATION_POLICY:
            continue
        case_id = f"exact-double-{index}"
        if case_id not in fixed_passes:
            raise AssertionError(f"missing fixed certificate for {case_id}")
        depth, cuts = fixed_passes[case_id]
        fixed_rows.append((case_id, depth, cuts))
    write_paths(
        args.out_dir / "persistent_9_9i_two_return_fixed_paths.tsv", fixed_rows
    )

    observed_passes = load_passes([args.observed_results])
    observed_cases = []
    observed_rows: list[tuple[str, int, tuple[int, ...]]] = []
    for index, endpoint in sorted(OBSERVATION_POLICY.items()):
        parent_id = f"exact-double-{index}@e{endpoint}"
        for child_index, child in enumerate(_expand_at(modes[index], endpoint)):
            child_id = f"{parent_id}@c{child_index}"
            if child_id not in observed_passes:
                raise AssertionError(f"missing observed certificate for {child_id}")
            depth, cuts = observed_passes[child_id]
            observed_cases.append((child_id, parent_id, child))
            observed_rows.append((child_id, depth, cuts))
    write_cases(
        args.out_dir / "persistent_9_9i_two_return_observed_cases.tsv",
        observed_cases,
    )
    write_paths(
        args.out_dir / "persistent_9_9i_two_return_observed_paths.tsv",
        observed_rows,
    )

    summary = {
        "weights": {"singleton": 1799, "block": 2395, "flip": 1100},
        "scale": 64,
        "two_return_debt_micro": 1408,
        "observation_cost_micro": 8,
        "modes": len(modes),
        "fixed_modes": len(fixed_rows),
        "observed_modes": len(OBSERVATION_POLICY),
        "observed_children": len(observed_rows),
        "maximum_fixed_depth": max(depth for _case_id, depth, _cuts in fixed_rows),
        "maximum_observed_depth": max(
            depth for _case_id, depth, _cuts in observed_rows
        ),
        "observation_policy": {
            f"exact-double-{index}": endpoint
            for index, endpoint in sorted(OBSERVATION_POLICY.items())
        },
    }
    (args.out_dir / "persistent_9_9i_two_return_summary.json").write_text(
        json.dumps(summary, indent=2) + "\n", encoding="utf-8"
    )
    print(json.dumps(summary, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
