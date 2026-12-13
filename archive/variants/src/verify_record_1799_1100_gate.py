#!/usr/bin/env python3
"""Fail-closed gate for the candidate 1799/1100 pancake bound.

This verifier deliberately does not turn partial search output into a theorem.
It accepts only a complete, nonduplicated shard partition in which every one of
the 308 deficient archived leaves belongs to a paying normalized exit fibre.

A separate independent path replayer, the exceptional 9-1c-p discharge, and a
global termination certificate remain explicit theorem dependencies.
"""
from __future__ import annotations

import argparse
import json
import subprocess
import sys
import tempfile
from collections import Counter
from pathlib import Path
from typing import Any, Iterable

SCHEMA = "post-p2-exact-closure-search-v1"
WEIGHTS = {"singleton": 1799, "block": 2395, "flip": 1100}
EXPECTED_DEFICIENT_LEAVES = 308
EXPECTED_DEBT_CENSUS = {11: 307, 22: 1}


class GateFailure(RuntimeError):
    """A missing or inconsistent artifact that keeps the theorem closed."""


def _read_object(path: Path) -> dict[str, Any]:
    try:
        value = json.loads(path.read_text(encoding="utf-8"))
    except FileNotFoundError as exc:
        raise GateFailure(f"missing shard: {path}") from exc
    except json.JSONDecodeError as exc:
        raise GateFailure(f"invalid JSON in {path}: {exc}") from exc
    if not isinstance(value, dict):
        raise GateFailure(f"{path}: expected a JSON object")
    return value


def _as_int(value: object, *, field: str, source: Path) -> int:
    if isinstance(value, bool) or not isinstance(value, int):
        raise GateFailure(f"{source}: {field} must be an integer")
    return value


def _check_summary_counts(
    source: Path,
    shard: dict[str, Any],
    rows: list[dict[str, Any]],
) -> None:
    expected = {
        "selected_groups": len(rows),
        "selected_leaves": sum(
            _as_int(row.get("leaf_count"), field="leaf_count", source=source)
            for row in rows
        ),
        "paying_groups": sum(row.get("status") == "paying" for row in rows),
        "refuted_groups": sum(row.get("status") == "refuted" for row in rows),
        "resource_limited_groups": sum(
            row.get("status") == "resource_limit" for row in rows
        ),
        "paying_leaves": sum(
            _as_int(row.get("leaf_count"), field="leaf_count", source=source)
            for row in rows
            if row.get("status") == "paying"
        ),
    }
    for field, value in expected.items():
        if shard.get(field) != value:
            raise GateFailure(
                f"{source}: summary {field}={shard.get(field)!r}, "
                f"expected {value!r}"
            )


def verify_shards(paths: Iterable[Path]) -> dict[str, Any]:
    sources = tuple(sorted(set(paths)))
    if not sources:
        raise GateFailure("no exact-closure shard files were supplied")

    shards: list[tuple[Path, dict[str, Any], list[dict[str, Any]]]] = []
    shard_counts: set[int] = set()
    total_groups_values: set[int] = set()
    shard_indices: set[int] = set()

    for source in sources:
        shard = _read_object(source)
        if shard.get("schema") != SCHEMA:
            raise GateFailure(f"{source}: unexpected schema {shard.get('schema')!r}")
        if shard.get("weights") != WEIGHTS:
            raise GateFailure(f"{source}: weight triple changed")

        shard_index = _as_int(shard.get("shard_index"), field="shard_index", source=source)
        shard_count = _as_int(shard.get("shard_count"), field="shard_count", source=source)
        total_groups = _as_int(shard.get("total_groups"), field="total_groups", source=source)
        if shard_count <= 0 or not 0 <= shard_index < shard_count:
            raise GateFailure(f"{source}: invalid shard index/count")
        if shard_index in shard_indices:
            raise GateFailure(f"duplicate shard index {shard_index}")

        raw_rows = shard.get("rows")
        if not isinstance(raw_rows, list) or any(
            not isinstance(row, dict) for row in raw_rows
        ):
            raise GateFailure(f"{source}: rows must be a list of objects")
        rows = list(raw_rows)
        _check_summary_counts(source, shard, rows)

        shard_indices.add(shard_index)
        shard_counts.add(shard_count)
        total_groups_values.add(total_groups)
        shards.append((source, shard, rows))

    if len(shard_counts) != 1:
        raise GateFailure(f"inconsistent shard counts: {sorted(shard_counts)}")
    if len(total_groups_values) != 1:
        raise GateFailure(
            f"inconsistent total_groups values: {sorted(total_groups_values)}"
        )
    shard_count = next(iter(shard_counts))
    total_groups = next(iter(total_groups_values))
    expected_indices = set(range(shard_count))
    if shard_indices != expected_indices:
        missing = sorted(expected_indices - shard_indices)
        extra = sorted(shard_indices - expected_indices)
        raise GateFailure(f"incomplete shard partition; missing={missing}, extra={extra}")
    if len(sources) != shard_count:
        raise GateFailure(
            f"expected {shard_count} shard files, received {len(sources)}"
        )

    rows_by_group: dict[int, tuple[Path, dict[str, Any]]] = {}
    leaves_seen: dict[str, int] = {}
    debt_census: Counter[int] = Counter()
    minimum_margin: int | None = None
    maximum_depth = 0
    maximum_setup = 0
    total_states = 0

    for source, _shard, rows in shards:
        for row in rows:
            group_index = _as_int(
                row.get("group_index"), field="group_index", source=source
            )
            if group_index in rows_by_group:
                other_source, _ = rows_by_group[group_index]
                raise GateFailure(
                    f"group {group_index} appears in both {other_source} and {source}"
                )
            rows_by_group[group_index] = (source, row)

            status = row.get("status")
            if status != "paying":
                raise GateFailure(
                    f"{source}: group {group_index} is {status!r}, not paying"
                )

            raw_leaves = row.get("leaves")
            if not isinstance(raw_leaves, list) or not raw_leaves or any(
                not isinstance(leaf, str) or not leaf for leaf in raw_leaves
            ):
                raise GateFailure(
                    f"{source}: group {group_index} has an invalid leaf fibre"
                )
            leaf_count = _as_int(
                row.get("leaf_count"), field="leaf_count", source=source
            )
            if leaf_count != len(raw_leaves) or len(set(raw_leaves)) != leaf_count:
                raise GateFailure(
                    f"{source}: group {group_index} leaf count or uniqueness mismatch"
                )

            debt = _as_int(row.get("debt"), field="debt", source=source)
            if debt not in EXPECTED_DEBT_CENSUS:
                raise GateFailure(
                    f"{source}: group {group_index} has unexpected debt {debt}"
                )
            for leaf in raw_leaves:
                if leaf in leaves_seen:
                    raise GateFailure(
                        f"leaf {leaf!r} appears in groups {leaves_seen[leaf]} "
                        f"and {group_index}"
                    )
                leaves_seen[leaf] = group_index
                debt_census[debt] += 1

            cuts = row.get("cuts")
            final_objects = row.get("final_objects")
            if not isinstance(cuts, list) or any(
                isinstance(cut, bool) or not isinstance(cut, int) or cut < 1
                for cut in cuts
            ):
                raise GateFailure(
                    f"{source}: group {group_index} has invalid cuts"
                )
            if not isinstance(final_objects, list):
                raise GateFailure(
                    f"{source}: group {group_index} omits final_objects"
                )

            depth = _as_int(row.get("depth"), field="depth", source=source)
            setup = _as_int(
                row.get("setup_flips"), field="setup_flips", source=source
            )
            contractions = _as_int(
                row.get("contractions"), field="contractions", source=source
            )
            gain = _as_int(row.get("gain"), field="gain", source=source)
            margin = _as_int(
                row.get("net_margin"), field="net_margin", source=source
            )
            maximum_setup_bound = _as_int(
                row.get("maximum_setup"), field="maximum_setup", source=source
            )
            states = _as_int(row.get("states"), field="states", source=source)

            if depth != len(cuts):
                raise GateFailure(
                    f"{source}: group {group_index} depth/cut mismatch"
                )
            if setup < 0 or contractions < 0 or setup + contractions != depth:
                raise GateFailure(
                    f"{source}: group {group_index} inconsistent setup/contractions"
                )
            if setup > maximum_setup_bound:
                raise GateFailure(
                    f"{source}: group {group_index} exceeds its setup bound"
                )
            if gain < debt or margin != gain - debt or margin < 0:
                raise GateFailure(
                    f"{source}: group {group_index} does not repay debt exactly"
                )
            if states < 1:
                raise GateFailure(
                    f"{source}: group {group_index} has invalid state count"
                )

            minimum_margin = margin if minimum_margin is None else min(
                minimum_margin, margin
            )
            maximum_depth = max(maximum_depth, depth)
            maximum_setup = max(maximum_setup, setup)
            total_states += states

    expected_groups = set(range(total_groups))
    if set(rows_by_group) != expected_groups:
        missing = sorted(expected_groups - set(rows_by_group))
        extra = sorted(set(rows_by_group) - expected_groups)
        raise GateFailure(
            f"group partition is incomplete; missing={missing[:20]}, extra={extra[:20]}"
        )
    if len(leaves_seen) != EXPECTED_DEFICIENT_LEAVES:
        raise GateFailure(
            f"covered {len(leaves_seen)} deficient leaves, expected "
            f"{EXPECTED_DEFICIENT_LEAVES}"
        )
    if dict(sorted(debt_census.items())) != EXPECTED_DEBT_CENSUS:
        raise GateFailure(
            f"debt census {dict(sorted(debt_census.items()))} != "
            f"{EXPECTED_DEBT_CENSUS}"
        )

    return {
        "status": "all-deficient-exit-search-witnesses-present",
        "schema": "record-1799-1100-gate-v1",
        "weights": WEIGHTS,
        "shard_count": shard_count,
        "normalized_groups": total_groups,
        "deficient_leaves": len(leaves_seen),
        "debt_census": {str(key): value for key, value in sorted(debt_census.items())},
        "minimum_net_margin": minimum_margin,
        "maximum_continuation_depth": maximum_depth,
        "maximum_setup_flips_used": maximum_setup,
        "reported_search_states": total_states,
        "independent_replay_required": True,
        "star_leaf_discharge_required": True,
        "termination_certificate_required": True,
        "record_theorem_proved": False,
    }


def run_prerequisite_verifiers(root: Path) -> list[dict[str, object]]:
    commands = (
        (
            sys.executable,
            "src/verify_committed_bond_lifting.py",
            "--maximum-n",
            "6",
        ),
        (sys.executable, "src/verify_committed_bond_exact_returns.py"),
        (
            sys.executable,
            "src/verify_committed_bond_outer_reset.py",
            "--maximum-n",
            "7",
        ),
    )
    results: list[dict[str, object]] = []
    with tempfile.TemporaryDirectory(prefix="record-1799-gate-"):
        for command in commands:
            completed = subprocess.run(
                command,
                cwd=root,
                text=True,
                capture_output=True,
                timeout=300,
                check=False,
            )
            results.append(
                {
                    "command": " ".join(command),
                    "returncode": completed.returncode,
                    "stdout_tail": completed.stdout[-1000:],
                    "stderr_tail": completed.stderr[-1000:],
                }
            )
            if completed.returncode != 0:
                raise GateFailure(
                    f"prerequisite verifier failed: {' '.join(command)}\n"
                    f"{completed.stdout[-2000:]}\n{completed.stderr[-2000:]}"
                )
    return results


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("shards", nargs="*", type=Path)
    parser.add_argument("--full", action="store_true")
    parser.add_argument("--json-out", type=Path)
    args = parser.parse_args()

    try:
        report = verify_shards(args.shards)
        if args.full:
            root = Path(__file__).resolve().parents[1]
            report["prerequisite_verifiers"] = run_prerequisite_verifiers(root)
    except GateFailure as exc:
        report = {
            "status": "incomplete",
            "schema": "record-1799-1100-gate-v1",
            "reason": str(exc),
            "record_theorem_proved": False,
        }
        rendered = json.dumps(report, indent=2, sort_keys=True) + "\n"
        print(rendered, end="")
        if args.json_out is not None:
            args.json_out.parent.mkdir(parents=True, exist_ok=True)
            args.json_out.write_text(rendered, encoding="utf-8")
        return 2

    rendered = json.dumps(report, indent=2, sort_keys=True) + "\n"
    print(rendered, end="")
    if args.json_out is not None:
        args.json_out.parent.mkdir(parents=True, exist_ok=True)
        args.json_out.write_text(rendered, encoding="utf-8")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
