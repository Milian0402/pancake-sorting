#!/usr/bin/env python3
"""Verify the compact two-return 9-9i artifact and its physical scope.

The positional certificate is internally valid, but a committed legal target
cycle completion defeats its physical potential accounting. This verifier keeps
both facts explicit so local symbolic evidence cannot be promoted to a theorem.
"""
from __future__ import annotations

import argparse
import csv
import json
from pathlib import Path

from audit_persistent_9_9i_modes import exact_double_persistent_return_modes
from cyclic_cases import _expand_at, load_cases
from verify_gap_end_certificates import verify_path
from verify_persistent_9_9i_completion_obstruction import verify as verify_obstruction

WEIGHTS = {"singleton": 1799, "block": 2395, "flip": 1100}
SCALE = 64
TWO_RETURN_DEBT_MICRO = 1408
OBSERVATION_COST_MICRO = 8
EXPECTED_OBSERVATION_POLICY = {
    18: 12,
    19: 12,
    89: 12,
    102: 9,
    116: 12,
    122: 11,
    267: 12,
}


def load_paths(path: Path) -> dict[str, tuple[int, tuple[int, ...]]]:
    rows: dict[str, tuple[int, tuple[int, ...]]] = {}
    with path.open(newline="") as handle:
        for row in csv.DictReader(handle, delimiter="\t"):
            case_id = row["id"]
            if case_id in rows:
                raise AssertionError(f"duplicate path id {case_id}")
            cuts = tuple(map(int, row["path"].split(",")))
            depth = int(row["depth"])
            if len(cuts) != depth:
                raise AssertionError(f"depth mismatch for {case_id}")
            rows[case_id] = (depth, cuts)
    return rows


def verified_slack(case, cuts: tuple[int, ...]) -> int:
    return verify_path(
        case.tokens,
        case.edges,
        cuts,
        singleton_weight=WEIGHTS["singleton"],
        block_weight=WEIGHTS["block"],
        end_credit=0,
        flip_cost=WEIGHTS["flip"],
    ).slack


def verify_symbolic(data_dir: Path = Path("data")) -> dict[str, object]:
    generated = exact_double_persistent_return_modes()
    if len(generated) != 286:
        raise AssertionError(f"generated mode count changed: {len(generated)}")
    stored_rows = load_cases(data_dir / "persistent_9_9i_two_return_modes.tsv")
    stored = {case_id: case for case_id, _parents, case in stored_rows}
    expected_ids = {f"exact-double-{index}" for index in range(len(generated))}
    if set(stored) != expected_ids:
        raise AssertionError("stored mode ids do not match the generated universe")
    for index, case in enumerate(generated):
        if stored[f"exact-double-{index}"] != case:
            raise AssertionError(f"stored mode {index} differs from regeneration")

    fixed = load_paths(data_dir / "persistent_9_9i_two_return_fixed_paths.tsv")
    observed_cases = {
        case_id: (parents, case)
        for case_id, parents, case in load_cases(
            data_dir / "persistent_9_9i_two_return_observed_cases.tsv"
        )
    }
    observed = load_paths(data_dir / "persistent_9_9i_two_return_observed_paths.tsv")

    expected_fixed = expected_ids - {
        f"exact-double-{index}" for index in EXPECTED_OBSERVATION_POLICY
    }
    if set(fixed) != expected_fixed:
        raise AssertionError("fixed certificate does not cover exactly 279 modes")

    fixed_minimum: int | None = None
    for case_id, (_depth, cuts) in fixed.items():
        slack = verified_slack(stored[case_id], cuts)
        if slack * SCALE < TWO_RETURN_DEBT_MICRO:
            raise AssertionError(f"fixed path for {case_id} does not repay debt")
        fixed_minimum = slack if fixed_minimum is None else min(fixed_minimum, slack)

    expected_observed: dict[str, tuple[str, object]] = {}
    for index, endpoint in EXPECTED_OBSERVATION_POLICY.items():
        parent_id = f"exact-double-{index}@e{endpoint}"
        for child_index, child in enumerate(_expand_at(generated[index], endpoint)):
            expected_observed[f"{parent_id}@c{child_index}"] = (parent_id, child)
    if set(observed_cases) != set(expected_observed) or set(observed) != set(
        expected_observed
    ):
        raise AssertionError("observed certificate does not cover every outcome")

    observed_minimum: int | None = None
    for child_id, (parent_id, expected_case) in expected_observed.items():
        stored_parent, stored_case = observed_cases[child_id]
        if stored_parent != parent_id or stored_case != expected_case:
            raise AssertionError(f"observation child mismatch for {child_id}")
        _depth, cuts = observed[child_id]
        slack = verified_slack(stored_case, cuts)
        if slack * SCALE - OBSERVATION_COST_MICRO < TWO_RETURN_DEBT_MICRO:
            raise AssertionError(f"observed path for {child_id} does not repay debt")
        observed_minimum = (
            slack if observed_minimum is None else min(observed_minimum, slack)
        )

    summary = json.loads(
        (data_dir / "persistent_9_9i_two_return_summary.json").read_text(
            encoding="utf-8"
        )
    )
    expected_summary = {
        "weights": WEIGHTS,
        "scale": SCALE,
        "two_return_debt_micro": TWO_RETURN_DEBT_MICRO,
        "observation_cost_micro": OBSERVATION_COST_MICRO,
        "modes": 286,
        "fixed_modes": 279,
        "observed_modes": len(EXPECTED_OBSERVATION_POLICY),
        "observed_children": len(expected_observed),
        "maximum_fixed_depth": max(depth for depth, _cuts in fixed.values()),
        "maximum_observed_depth": max(depth for depth, _cuts in observed.values()),
        "observation_policy": {
            f"exact-double-{index}": endpoint
            for index, endpoint in sorted(EXPECTED_OBSERVATION_POLICY.items())
        },
    }
    if summary != expected_summary:
        raise AssertionError("summary disagrees with independently expected values")

    return {
        "status": "verified-symbolic-only",
        "modes": len(generated),
        "fixed_modes": len(fixed),
        "observed_modes": len(EXPECTED_OBSERVATION_POLICY),
        "observed_children": len(observed),
        "fixed_minimum_slack": fixed_minimum,
        "observed_minimum_slack": observed_minimum,
        "arbitrary_target_completion_checked": False,
        "physical_certificate_sound": False,
        "record_theorem_use_permitted": False,
    }


def verify(data_dir: Path = Path("data")) -> dict[str, object]:
    symbolic = verify_symbolic(data_dir)
    obstruction = verify_obstruction(data_dir)
    if obstruction.get("status") != "counterexample":
        raise AssertionError("completion obstruction disappeared")
    return {
        "schema": "persistent-9-9i-certificate-status-v2",
        "status": "refuted-physical-interface",
        "symbolic_certificate": symbolic,
        "physical_completion_counterexample": obstruction,
        "physical_certificate_sound": False,
        "record_theorem_use_permitted": False,
        "smallest_open_lemma": (
            "prove the counterexample completion unreachable after two exact returns, "
            "or carry cyclic component order, orientation, occupied completion "
            "junctions, and their entry debit in the successor state"
        ),
    }


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--data-dir", type=Path, default=Path("data"))
    parser.add_argument("--json-out", type=Path)
    args = parser.parse_args()
    report = verify(args.data_dir)
    rendered = json.dumps(report, indent=2, sort_keys=True) + "\n"
    print(rendered, end="")
    if args.json_out is not None:
        args.json_out.parent.mkdir(parents=True, exist_ok=True)
        args.json_out.write_text(rendered, encoding="utf-8")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
