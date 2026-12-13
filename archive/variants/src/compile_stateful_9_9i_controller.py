#!/usr/bin/env python3
"""Compile the conditional two-return 9-9i controller proof graph."""

from __future__ import annotations

import argparse
import json
from pathlib import Path
from typing import Any

from cyclic_cases import load_cases
from verify_persistent_9_9i_certificate import (
    EXPECTED_OBSERVATION_POLICY,
    OBSERVATION_COST_MICRO,
    SCALE,
    TWO_RETURN_DEBT_MICRO,
    WEIGHTS,
    load_paths,
    slack_micro,
    verified_slack,
    verify_certificate,
)


SCHEMA = "stateful-9-9i-controller-v1"
ENTRY = "two-return-debt-entry"
EXIT = "paid-outer-exit"
EXACT_RETURN_FLIPS = 6
EXACT_RETURN_COUNT = 2


def state(state_id: str, kind: str, rank: int) -> dict[str, Any]:
    return {"id": state_id, "kind": kind, "rank": rank}


def edge(
    edge_id: str,
    source: str,
    target: str,
    kind: str,
    score_micro: int,
    flips: int,
    cuts: tuple[int, ...] = (),
    **extra: Any,
) -> dict[str, Any]:
    row: dict[str, Any] = {
        "id": edge_id,
        "source": source,
        "target": target,
        "kind": kind,
        "score_micro": score_micro,
        "flips": flips,
        "cuts": list(cuts),
    }
    row.update(extra)
    return row


def compile_controller(data_dir: Path = Path("data")) -> dict[str, Any]:
    audit = verify_certificate(data_dir)

    mode_rows = load_cases(data_dir / "persistent_9_9i_two_return_modes.tsv")
    modes = {case_id: case for case_id, _parents, case in mode_rows}
    fixed = load_paths(data_dir / "persistent_9_9i_two_return_fixed_paths.tsv")
    observed_case_rows = load_cases(
        data_dir / "persistent_9_9i_two_return_observed_cases.tsv"
    )
    observed_cases = {
        child_id: (parent_id, case)
        for child_id, parent_id, case in observed_case_rows
    }
    observed = load_paths(
        data_dir / "persistent_9_9i_two_return_observed_paths.tsv"
    )

    states = [state(ENTRY, "conditional-entry", 3)]
    states.extend(state(mode_id, "two-return-mode", 2) for mode_id in sorted(modes))
    states.extend(
        state(child_id, "observed-outcome", 1) for child_id in sorted(observed_cases)
    )
    states.append(state(EXIT, "paid-exit", 0))

    edges: list[dict[str, Any]] = []
    for mode_id in sorted(modes):
        edges.append(
            edge(
                f"debt:{mode_id}",
                ENTRY,
                mode_id,
                "two-return-image",
                TWO_RETURN_DEBT_MICRO,
                EXACT_RETURN_COUNT * EXACT_RETURN_FLIPS,
                exact_returns=EXACT_RETURN_COUNT,
            )
        )

    for mode_id in sorted(fixed):
        depth, cuts = fixed[mode_id]
        micro = slack_micro(verified_slack(modes[mode_id], cuts))
        edges.append(
            edge(
                f"escape:{mode_id}",
                mode_id,
                EXIT,
                "fixed-escape",
                -micro,
                depth,
                cuts,
                verified_slack_micro=micro,
            )
        )

    for child_id in sorted(observed_cases):
        parent_id, child_case = observed_cases[child_id]
        if "@e" not in parent_id:
            raise AssertionError(f"observation parent lacks endpoint: {parent_id}")
        mode_id, endpoint_text = parent_id.rsplit("@e", 1)
        endpoint = int(endpoint_text)
        if EXPECTED_OBSERVATION_POLICY.get(int(mode_id.rsplit("-", 1)[1])) != endpoint:
            raise AssertionError(f"unexpected observation policy at {child_id}")
        depth, cuts = observed[child_id]
        micro = slack_micro(verified_slack(child_case, cuts))
        edges.append(
            edge(
                f"observe:{child_id}",
                mode_id,
                child_id,
                "target-neighbor-observation",
                OBSERVATION_COST_MICRO,
                0,
                endpoint=endpoint,
            )
        )
        edges.append(
            edge(
                f"escape:{child_id}",
                child_id,
                EXIT,
                "observed-escape",
                -micro,
                depth,
                cuts,
                endpoint=endpoint,
                verified_slack_micro=micro,
            )
        )

    fixed_branch_count = len(fixed)
    observed_branch_count = len(observed_cases)
    controller = {
        "schema": SCHEMA,
        "status": "conditional-two-return-theorem",
        "proof_boundary": (
            "The entry edge packages two already executed exact fine 9-9i "
            "returns. The graph closes that conditional branch but does not classify "
            "all hidden P2 successors."
        ),
        "weights": WEIGHTS,
        "scale": SCALE,
        "entry": ENTRY,
        "exit": EXIT,
        "exact_return_count": EXACT_RETURN_COUNT,
        "exact_return_flips": EXACT_RETURN_FLIPS,
        "two_return_debt_micro": TWO_RETURN_DEBT_MICRO,
        "observation_cost_micro": OBSERVATION_COST_MICRO,
        "minimum_branch_margin_micro": audit["minimum_residual_micro"],
        "maximum_continuation_flips": max(
            audit["maximum_fixed_depth"], audit["maximum_observed_depth"]
        ),
        "maximum_total_flips": (
            EXACT_RETURN_COUNT * EXACT_RETURN_FLIPS
            + max(audit["maximum_fixed_depth"], audit["maximum_observed_depth"])
        ),
        "mode_count": len(modes),
        "fixed_branch_count": fixed_branch_count,
        "observed_mode_count": len(EXPECTED_OBSERVATION_POLICY),
        "observed_branch_count": observed_branch_count,
        "branch_count": fixed_branch_count + observed_branch_count,
        "state_count": len(states),
        "edge_count": len(edges),
        "states": states,
        "edges": edges,
    }
    return controller


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--data-dir", type=Path, default=Path("data"))
    parser.add_argument(
        "--output",
        type=Path,
        default=Path("data/stateful_9_9i_controller.json"),
    )
    args = parser.parse_args()

    controller = compile_controller(args.data_dir)
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(
        json.dumps(controller, indent=2, sort_keys=True) + "\n",
        encoding="utf-8",
    )
    print(
        f"states={controller['state_count']} edges={controller['edge_count']} "
        f"branches={controller['branch_count']} "
        f"minimum_margin_micro={controller['minimum_branch_margin_micro']} "
        f"maximum_total_flips={controller['maximum_total_flips']}"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
