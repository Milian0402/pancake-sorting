#!/usr/bin/env python3
"""Build a complete one-return controller for all exact fine 9-9i modes."""
from __future__ import annotations

import argparse
import json
from pathlib import Path
from typing import Any

from audit_persistent_9_9i_modes import persistent_return_modes
from build_observed_one_return_9_9i_certificate import (
    MODE as OBSERVED_MODE,
    OBSERVATION_COST_MICRO,
    RETURN_DEBT,
    SCALE,
    WEIGHTS,
    build_certificate as build_observed_certificate,
    case_row,
    path_slack,
)

FIXED_MODE_PATHS: dict[str, tuple[int, ...]] = {
    "core-g1-oldE-g0": (8, 5, 7, 4, 10, 6, 3),
    "core-g1-oldE-g1": (8, 2, 11, 7, 2),
    "core-g2-oldE-g0": (10, 7, 9, 6, 10, 4, 7),
    "core-g2-oldE-g1": (10, 4, 11, 5, 2),
    "core-g2-oldE-g2": (10, 2, 11, 5, 2),
    "core-g2-oldE-E": (8, 2, 9, 5, 2),
    "core-g3-oldE-g0": (5, 7, 11, 6, 9, 1, 4),
    "core-g3-oldE-g1": (1, 2, 11, 6, 2, 8, 4),
    "core-g3-oldE-g2": (3, 5, 11, 4, 9, 1, 6),
    "core-g3-oldE-g3": (1, 2, 11, 2, 6, 8, 5),
    "core-g3-oldE-E": (3, 5, 9, 4, 7, 1, 4),
}
EXPECTED_MODE_ORDER = (
    "core-g0-oldE-g0",
    "core-g1-oldE-g0",
    "core-g1-oldE-g1",
    "core-g2-oldE-g0",
    "core-g2-oldE-g1",
    "core-g2-oldE-g2",
    "core-g2-oldE-E",
    "core-g3-oldE-g0",
    "core-g3-oldE-g1",
    "core-g3-oldE-g2",
    "core-g3-oldE-g3",
    "core-g3-oldE-E",
)


def build_certificate() -> dict[str, Any]:
    generated = persistent_return_modes()
    names = tuple(name for name, _case in generated)
    if names != EXPECTED_MODE_ORDER:
        raise AssertionError(f"exact return mode order changed: {names}")
    if set(FIXED_MODE_PATHS) != set(EXPECTED_MODE_ORDER) - {OBSERVED_MODE}:
        raise AssertionError("fixed mode policy is incomplete")

    observed = build_observed_certificate()
    expected_observed = {
        "observed_child_count": 20,
        "terminal_branch_count": 20,
        "minimum_continuation_slack": 92,
        "maximum_continuation_slack": 688,
        "maximum_continuation_flips": 8,
        "maximum_observations": 1,
        "minimum_net_margin_micro": 5176,
    }
    if observed["summary"] != expected_observed:
        raise AssertionError("blocked-mode observation certificate changed")

    rows: list[dict[str, Any]] = []
    fixed_slacks: list[int] = []
    fixed_depths: list[int] = []
    for name, case in generated:
        row = {"mode": name, **case_row(case)}
        if name == OBSERVED_MODE:
            if observed["base"] != case_row(case):
                raise AssertionError("observed policy is attached to the wrong mode")
            row.update({"action": "observe", "policy": observed})
        else:
            path = FIXED_MODE_PATHS[name]
            slack = path_slack(case, path)
            if slack < 92:
                raise AssertionError(f"{name}: fixed continuation slack {slack}")
            row.update(
                {
                    "action": "escape",
                    "path": list(path),
                    "slack": slack,
                    "observations": 0,
                    "net_margin_micro": SCALE * (slack - RETURN_DEBT),
                }
            )
            fixed_slacks.append(slack)
            fixed_depths.append(len(path))
        rows.append(row)

    all_slacks = fixed_slacks + [
        observed["summary"]["minimum_continuation_slack"],
        observed["summary"]["maximum_continuation_slack"],
    ]
    maximum_continuation = max(
        max(fixed_depths),
        observed["summary"]["maximum_continuation_flips"],
    )
    summary = {
        "mode_count": len(rows),
        "fixed_mode_count": len(fixed_slacks),
        "observed_mode_count": 1,
        "terminal_branch_count": len(fixed_slacks)
        + observed["summary"]["terminal_branch_count"],
        "minimum_continuation_slack": min(all_slacks),
        "maximum_continuation_slack": max(all_slacks),
        "maximum_continuation_flips": maximum_continuation,
        "maximum_observations": observed["summary"]["maximum_observations"],
        "maximum_total_flips": 6 + maximum_continuation,
        "minimum_net_margin_micro": min(
            min(SCALE * (slack - RETURN_DEBT) for slack in fixed_slacks),
            observed["summary"]["minimum_net_margin_micro"],
        ),
    }
    expected = {
        "mode_count": 12,
        "fixed_mode_count": 11,
        "observed_mode_count": 1,
        "terminal_branch_count": 31,
        "minimum_continuation_slack": 92,
        "maximum_continuation_slack": 688,
        "maximum_continuation_flips": 8,
        "maximum_observations": 1,
        "maximum_total_flips": 14,
        "minimum_net_margin_micro": 5176,
    }
    if summary != expected:
        raise AssertionError(f"complete exact-return summary changed: {summary}")

    return {
        "schema": "all-exact-one-return-9-9i-v2",
        "status": "all exact fine self-returns close after one traversal",
        "weights": WEIGHTS,
        "scale": SCALE,
        "return_debt": RETURN_DEBT,
        "observation_cost_micro": OBSERVATION_COST_MICRO,
        "mode_order": list(EXPECTED_MODE_ORDER),
        "modes": rows,
        "summary": summary,
    }


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument(
        "--output",
        type=Path,
        default=Path("data/all_exact_one_return_9_9i_certificate.json"),
    )
    args = parser.parse_args()
    certificate = build_certificate()
    rendered = json.dumps(certificate, indent=2, sort_keys=True) + "\n"
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(rendered, encoding="utf-8")
    summary = certificate["summary"]
    print(
        f"modes={summary['mode_count']} branches={summary['terminal_branch_count']} "
        f"minimum_slack={summary['minimum_continuation_slack']} "
        f"maximum_total_flips={summary['maximum_total_flips']} "
        f"minimum_margin_micro={summary['minimum_net_margin_micro']}"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
