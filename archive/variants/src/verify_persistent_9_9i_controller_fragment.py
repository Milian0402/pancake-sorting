#!/usr/bin/env python3
"""Independently verify the emitted persistent 9-9i controller fragment."""

from __future__ import annotations

import argparse
import json
from fractions import Fraction
from pathlib import Path

from verify_persistent_9_9i_universe import (
    OBSERVATION_COST_MICRO,
    OBSERVATION_POLICY,
    SCALE,
    audit_path,
    load_case_rows,
    load_path_rows,
    verify as verify_universe,
)


FACET_M = 100
RETURN_VECTOR = {
    "delta_singletons": -1,
    "delta_blocks": -2,
    "flips": 6,
    "baseline_credit": 0,
    "exposure": 11,
    "baseline_credit_micro": 0,
    "exposure_micro": 11 * SCALE,
    "target_credit_micro_at_100": -11 * SCALE,
    "path": [],
}


def expected_vector(audit) -> dict[str, object]:
    return {
        "delta_singletons": audit.delta_singletons,
        "delta_blocks": audit.delta_blocks,
        "flips": audit.flips,
        "baseline_credit": audit.baseline_credit,
        "exposure": audit.exposure,
        "baseline_credit_micro": SCALE * audit.baseline_credit,
        "exposure_micro": SCALE * audit.exposure,
        "target_credit_micro_at_100": SCALE * audit.target_slack,
        "path": None,
    }


def check_vector(row: dict[str, object], audit, expected_path: tuple[int, ...]) -> None:
    expected = expected_vector(audit)
    expected["path"] = list(expected_path)
    for key, value in expected.items():
        if row.get(key) != value:
            raise AssertionError(
                f"edge {row.get('id')} has {key}={row.get(key)!r}, expected {value!r}"
            )


def verify_fragment(path: Path, data_dir: Path) -> dict[str, object]:
    universe = verify_universe(data_dir)
    document = json.loads(path.read_text(encoding="utf-8"))
    if document.get("schema") != "persistent-9-9i-controller-fragment-v1":
        raise AssertionError("unknown fragment schema")
    if document.get("complete_controller") is not False:
        raise AssertionError("partial fragment is incorrectly marked complete")
    if document.get("record_claim") is not False:
        raise AssertionError("partial fragment is incorrectly marked as a record claim")
    facet = document.get("facet")
    if facet != {
        "parameter": 100,
        "weights": {"singleton": 1799, "block": 2395, "flip": 1100},
        "scale": SCALE,
        "credit_formula": "m*baseline_credit-exposure",
    }:
        raise AssertionError("facet metadata changed")

    modes = load_case_rows(data_dir / "persistent_9_9i_two_return_modes.tsv")
    fixed = load_path_rows(data_dir / "persistent_9_9i_two_return_fixed_paths.tsv")
    observed_cases = load_case_rows(
        data_dir / "persistent_9_9i_two_return_observed_cases.tsv"
    )
    observed_paths = load_path_rows(
        data_dir / "persistent_9_9i_two_return_observed_paths.tsv"
    )

    return_rows = document.get("return_edges")
    if not isinstance(return_rows, list) or len(return_rows) != 287:
        raise AssertionError("return edge count is not 287")
    returns = {row["id"]: row for row in return_rows}
    if len(returns) != len(return_rows):
        raise AssertionError("duplicate return edge ids")
    first = returns.get("return-1")
    if first is None:
        raise AssertionError("missing first return edge")
    if first.get("source") != "exact-9-9i" or first.get("target") != "exact-9-9i-after-one-return":
        raise AssertionError("first return state transition changed")
    for key, value in RETURN_VECTOR.items():
        if first.get(key) != value:
            raise AssertionError(f"first return {key} changed")
    for index in range(286):
        row = returns.get(f"return-2-mode-{index}")
        if row is None:
            raise AssertionError(f"missing second-return mode {index}")
        if row.get("source") != "exact-9-9i-after-one-return":
            raise AssertionError(f"second return {index} has wrong source")
        if row.get("target") != f"exact-double-{index}":
            raise AssertionError(f"second return {index} has wrong target")
        for key, value in RETURN_VECTOR.items():
            if row.get(key) != value:
                raise AssertionError(f"second return {index} changed {key}")

    fixed_rows = document.get("fixed_continuation_edges")
    if not isinstance(fixed_rows, list) or len(fixed_rows) != 279:
        raise AssertionError("fixed continuation count changed")
    fixed_by_source = {row["source"]: row for row in fixed_rows}
    if set(fixed_by_source) != set(fixed):
        raise AssertionError("fixed continuation source set changed")
    if len(fixed_by_source) != len(fixed_rows):
        raise AssertionError("duplicate fixed continuation source")

    expected_cycles: dict[str, dict[str, object]] = {}
    for case_id, (_depth, cuts) in fixed.items():
        case = modes[case_id][1]
        audit = audit_path(case, cuts)
        row = fixed_by_source[case_id]
        if row.get("target") != "exact-9-9i":
            raise AssertionError(f"fixed continuation {case_id} does not redispatch")
        check_vector(row, audit, cuts)
        baseline_micro = SCALE * audit.baseline_credit
        exposure_micro = SCALE * audit.exposure + 2 * 11 * SCALE
        expected_cycles[case_id] = {
            "branch": case_id,
            "observed": False,
            "baseline_credit_micro": baseline_micro,
            "exposure_micro": exposure_micro,
            "target_credit_micro_at_100": FACET_M * baseline_micro - exposure_micro,
        }

    observation_rows = document.get("observation_edges")
    if not isinstance(observation_rows, list) or len(observation_rows) != 191:
        raise AssertionError("observation edge count changed")
    observations = {row["target"]: row for row in observation_rows}
    if set(observations) != set(observed_cases):
        raise AssertionError("observation targets do not cover all children")
    if len(observations) != len(observation_rows):
        raise AssertionError("duplicate observation target")

    observed_rows = document.get("observed_continuation_edges")
    if not isinstance(observed_rows, list) or len(observed_rows) != 191:
        raise AssertionError("observed continuation count changed")
    observed_by_source = {row["source"]: row for row in observed_rows}
    if set(observed_by_source) != set(observed_paths):
        raise AssertionError("observed continuation source set changed")
    if len(observed_by_source) != len(observed_rows):
        raise AssertionError("duplicate observed continuation source")

    allowed_parent_ids = {
        f"exact-double-{index}@e{endpoint}"
        for index, endpoint in OBSERVATION_POLICY.items()
    }
    for child_id, (parent_id, case) in observed_cases.items():
        if parent_id not in allowed_parent_ids:
            raise AssertionError(f"unexpected observation parent {parent_id}")
        observation = observations[child_id]
        expected_mode = parent_id.split("@e", 1)[0]
        if observation.get("source") != expected_mode:
            raise AssertionError(f"observation {child_id} has wrong source")
        if observation.get("observation_parent") != parent_id:
            raise AssertionError(f"observation {child_id} loses its endpoint guard")
        if observation.get("flips") != 0:
            raise AssertionError(f"observation {child_id} is not zero flip")
        if observation.get("baseline_credit_micro") != 0:
            raise AssertionError(f"observation {child_id} invents baseline credit")
        if observation.get("exposure_micro") != OBSERVATION_COST_MICRO:
            raise AssertionError(f"observation {child_id} has wrong charge")
        if not observation.get("zero_rank_after", 0) < observation.get("zero_rank_before", 0):
            raise AssertionError(f"observation {child_id} does not lower zero rank")

        cuts = observed_paths[child_id][1]
        audit = audit_path(case, cuts)
        continuation = observed_by_source[child_id]
        if continuation.get("target") != "exact-9-9i":
            raise AssertionError(f"observed continuation {child_id} does not redispatch")
        check_vector(continuation, audit, cuts)
        baseline_micro = SCALE * audit.baseline_credit
        exposure_micro = (
            SCALE * audit.exposure
            + 2 * 11 * SCALE
            + OBSERVATION_COST_MICRO
        )
        expected_cycles[child_id] = {
            "branch": child_id,
            "observed": True,
            "baseline_credit_micro": baseline_micro,
            "exposure_micro": exposure_micro,
            "target_credit_micro_at_100": FACET_M * baseline_micro - exposure_micro,
        }

    cycle_rows = document.get("cycles")
    if not isinstance(cycle_rows, list) or len(cycle_rows) != 470:
        raise AssertionError("closed cycle count changed")
    cycles = {row["branch"]: row for row in cycle_rows}
    if set(cycles) != set(expected_cycles) or len(cycles) != len(cycle_rows):
        raise AssertionError("cycle branch set changed")
    for branch, expected in expected_cycles.items():
        row = cycles[branch]
        for key, value in expected.items():
            if row.get(key) != value:
                raise AssertionError(f"cycle {branch} changed {key}")
        baseline = int(row["baseline_credit_micro"])
        exposure = int(row["exposure_micro"])
        if baseline < 0:
            raise AssertionError(f"cycle {branch} violates the published baseline")
        if baseline == 0 and exposure > 0:
            raise AssertionError(f"cycle {branch} is a zero-credit obstruction")
        if baseline > 0:
            ratio = Fraction(exposure, baseline)
            if row.get("ratio_numerator") != ratio.numerator:
                raise AssertionError(f"cycle {branch} has wrong ratio numerator")
            if row.get("ratio_denominator") != ratio.denominator:
                raise AssertionError(f"cycle {branch} has wrong ratio denominator")
        else:
            if row.get("ratio_numerator") is not None or row.get("ratio_denominator") is not None:
                raise AssertionError(f"cycle {branch} invents a finite ratio")

    positive = [row for row in cycles.values() if int(row["baseline_credit_micro"]) > 0]
    critical = max(
        positive,
        key=lambda row: Fraction(
            int(row["ratio_numerator"]), int(row["ratio_denominator"])
        ),
    )
    minimum = min(cycles.values(), key=lambda row: int(row["target_credit_micro_at_100"]))
    if int(minimum["target_credit_micro_at_100"]) != 4472:
        raise AssertionError("two-return minimum target credit is not 4472")

    open_ports = document.get("open_ports")
    expected_open = {
        "first-9-9i-does-not-fine-return",
        "second-9-9i-does-not-fine-return",
        "concrete-two-return-mode-realization",
    }
    if not isinstance(open_ports, list) or {row.get("id") for row in open_ports} != expected_open:
        raise AssertionError("open frontier is not the expected three ports")
    if any(row.get("status") != "open" for row in open_ports):
        raise AssertionError("an open port was silently promoted")

    expected_states = {
        "exact-9-9i",
        "exact-9-9i-after-one-return",
        *modes.keys(),
        *observed_cases.keys(),
    }
    if set(document.get("states", [])) != expected_states:
        raise AssertionError("state set changed")

    summary = document.get("summary")
    expected_ratio = summary.get("maximum_cycle_ratio") if isinstance(summary, dict) else None
    if not isinstance(summary, dict) or expected_ratio != {
        "numerator": critical["ratio_numerator"],
        "denominator": critical["ratio_denominator"],
        "witness": critical["branch"],
    }:
        raise AssertionError("summary critical ratio changed")
    if summary.get("minimum_target_credit_micro_at_100") != 4472:
        raise AssertionError("summary minimum credit changed")
    if summary.get("minimum_target_credit_witness") != minimum["branch"]:
        raise AssertionError("summary minimum witness changed")
    if summary.get("closed_two_return_cycles") != 470 or summary.get("open_ports") != 3:
        raise AssertionError("summary counts changed")
    if summary.get("zero_flip_rank_verified") is not True:
        raise AssertionError("zero-flip rank is not certified")

    return {
        "modes": universe["modes"],
        "cycles": len(cycles),
        "minimum_target_credit_micro_at_100": 4472,
        "maximum_cycle_ratio": {
            "numerator": critical["ratio_numerator"],
            "denominator": critical["ratio_denominator"],
            "witness": critical["branch"],
        },
        "open_ports": len(open_ports),
        "zero_flip_rank_verified": True,
    }


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("fragment", type=Path)
    parser.add_argument("--data-dir", type=Path, default=Path("data"))
    parser.add_argument("--json-out", type=Path)
    args = parser.parse_args()
    report = verify_fragment(args.fragment, args.data_dir)
    if args.json_out is not None:
        args.json_out.write_text(
            json.dumps(report, indent=2, sort_keys=True) + "\n",
            encoding="utf-8",
        )
    ratio = report["maximum_cycle_ratio"]
    print(
        f"cycles={report['cycles']} minimum_target_credit_micro_at_100=4472 "
        f"maximum_cycle_ratio={ratio['numerator']}/{ratio['denominator']} "
        f"open_ports={report['open_ports']} zero_flip_rank_verified"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
