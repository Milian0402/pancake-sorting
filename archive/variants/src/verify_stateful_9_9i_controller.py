#!/usr/bin/env python3
"""Independently verify the conditional stateful 9-9i controller graph."""

from __future__ import annotations

import argparse
import json
from collections import defaultdict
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
ENTRY = "after-two-exact-returns"
EXIT = "paid-outer-exit"
EXACT_RETURN_COUNT = 2
EXACT_RETURN_FLIPS = 6


def expected_objects(data_dir: Path) -> tuple[
    dict[str, dict[str, Any]],
    dict[str, dict[str, Any]],
    dict[str, Any],
]:
    audit = verify_certificate(data_dir)
    modes = {
        case_id: case
        for case_id, _parents, case in load_cases(
            data_dir / "persistent_9_9i_two_return_modes.tsv"
        )
    }
    fixed = load_paths(data_dir / "persistent_9_9i_two_return_fixed_paths.tsv")
    observed_cases = {
        child_id: (parent_id, case)
        for child_id, parent_id, case in load_cases(
            data_dir / "persistent_9_9i_two_return_observed_cases.tsv"
        )
    }
    observed = load_paths(
        data_dir / "persistent_9_9i_two_return_observed_paths.tsv"
    )

    states: dict[str, dict[str, Any]] = {
        ENTRY: {"id": ENTRY, "kind": "conditional-entry", "rank": 3},
        EXIT: {"id": EXIT, "kind": "paid-exit", "rank": 0},
    }
    for mode_id in modes:
        states[mode_id] = {"id": mode_id, "kind": "two-return-mode", "rank": 2}
    for child_id in observed_cases:
        states[child_id] = {"id": child_id, "kind": "observed-outcome", "rank": 1}

    edges: dict[str, dict[str, Any]] = {}
    for mode_id in modes:
        edge_id = f"debt:{mode_id}"
        edges[edge_id] = {
            "id": edge_id,
            "source": ENTRY,
            "target": mode_id,
            "kind": "two-return-image",
            "score_micro": TWO_RETURN_DEBT_MICRO,
            "flips": EXACT_RETURN_COUNT * EXACT_RETURN_FLIPS,
            "cuts": [],
            "exact_returns": EXACT_RETURN_COUNT,
        }

    for mode_id, (depth, cuts) in fixed.items():
        micro = slack_micro(verified_slack(modes[mode_id], cuts))
        edge_id = f"escape:{mode_id}"
        edges[edge_id] = {
            "id": edge_id,
            "source": mode_id,
            "target": EXIT,
            "kind": "fixed-escape",
            "score_micro": -micro,
            "flips": depth,
            "cuts": list(cuts),
            "verified_slack_micro": micro,
        }

    for child_id, (parent_id, child_case) in observed_cases.items():
        mode_id, endpoint_text = parent_id.rsplit("@e", 1)
        endpoint = int(endpoint_text)
        mode_index = int(mode_id.rsplit("-", 1)[1])
        if EXPECTED_OBSERVATION_POLICY.get(mode_index) != endpoint:
            raise AssertionError(f"unexpected observation policy at {child_id}")
        depth, cuts = observed[child_id]
        micro = slack_micro(verified_slack(child_case, cuts))
        observation_id = f"observe:{child_id}"
        edges[observation_id] = {
            "id": observation_id,
            "source": mode_id,
            "target": child_id,
            "kind": "target-neighbor-observation",
            "score_micro": OBSERVATION_COST_MICRO,
            "flips": 0,
            "cuts": [],
            "endpoint": endpoint,
        }
        escape_id = f"escape:{child_id}"
        edges[escape_id] = {
            "id": escape_id,
            "source": child_id,
            "target": EXIT,
            "kind": "observed-escape",
            "score_micro": -micro,
            "flips": depth,
            "cuts": list(cuts),
            "endpoint": endpoint,
            "verified_slack_micro": micro,
        }

    metadata = {
        "schema": SCHEMA,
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
        "fixed_branch_count": len(fixed),
        "observed_mode_count": len(EXPECTED_OBSERVATION_POLICY),
        "observed_branch_count": len(observed_cases),
        "branch_count": len(fixed) + len(observed_cases),
        "state_count": len(states),
        "edge_count": len(edges),
    }
    return states, edges, metadata


def index_unique(rows: list[dict[str, Any]], label: str) -> dict[str, dict[str, Any]]:
    indexed: dict[str, dict[str, Any]] = {}
    for row in rows:
        row_id = row.get("id")
        if not isinstance(row_id, str) or not row_id:
            raise AssertionError(f"{label} has a missing id")
        if row_id in indexed:
            raise AssertionError(f"duplicate {label} id {row_id}")
        indexed[row_id] = row
    return indexed


def enumerate_paths(
    states: dict[str, dict[str, Any]],
    edges: dict[str, dict[str, Any]],
) -> tuple[list[tuple[int, int]], set[str]]:
    outgoing: dict[str, list[dict[str, Any]]] = defaultdict(list)
    for row in edges.values():
        source = row["source"]
        target = row["target"]
        if source not in states or target not in states:
            raise AssertionError(f"edge {row['id']} references an unknown state")
        if states[target]["rank"] >= states[source]["rank"]:
            raise AssertionError(f"edge {row['id']} does not decrease the rank")
        outgoing[source].append(row)

    results: list[tuple[int, int]] = []
    reached: set[str] = set()

    def visit(current: str, score: int, flips: int) -> None:
        reached.add(current)
        if current == EXIT:
            results.append((score, flips))
            return
        choices = outgoing.get(current, [])
        if not choices:
            raise AssertionError(f"nonexit state {current} has no action outcome")
        for row in choices:
            visit(
                row["target"],
                score + int(row["score_micro"]),
                flips + int(row["flips"]),
            )

    visit(ENTRY, 0, 0)
    return results, reached


def verify(controller_path: Path, data_dir: Path = Path("data")) -> dict[str, Any]:
    controller = json.loads(controller_path.read_text(encoding="utf-8"))
    expected_states, expected_edges, expected_metadata = expected_objects(data_dir)

    for key, expected in expected_metadata.items():
        if controller.get(key) != expected:
            raise AssertionError(
                f"controller metadata {key} changed: "
                f"expected {expected!r}, found {controller.get(key)!r}"
            )
    if controller.get("status") != "conditional-two-return-theorem":
        raise AssertionError("controller status is not fail-closed")
    proof_boundary = controller.get("proof_boundary")
    if not isinstance(proof_boundary, str) or "does not classify" not in proof_boundary:
        raise AssertionError("controller proof boundary is missing")

    states = index_unique(controller.get("states", []), "state")
    edges = index_unique(controller.get("edges", []), "edge")
    if states != expected_states:
        raise AssertionError("controller state universe differs from regeneration")
    if edges != expected_edges:
        raise AssertionError("controller edge universe differs from independent replay")

    paths, reached = enumerate_paths(states, edges)
    if reached != set(states):
        missing = sorted(set(states) - reached)
        raise AssertionError(f"unreachable controller states: {missing[:5]}")
    if len(paths) != expected_metadata["branch_count"]:
        raise AssertionError(f"controller path count changed: {len(paths)}")

    maximum_score = max(score for score, _flips in paths)
    minimum_margin = min(-score for score, _flips in paths)
    maximum_flips = max(flips for _score, flips in paths)
    if maximum_score >= 0:
        raise AssertionError(f"controller has a nonpaying branch: {maximum_score}")
    if minimum_margin != expected_metadata["minimum_branch_margin_micro"]:
        raise AssertionError(f"minimum branch margin changed: {minimum_margin}")
    if maximum_flips != expected_metadata["maximum_total_flips"]:
        raise AssertionError(f"maximum total flips changed: {maximum_flips}")

    return {
        "states": len(states),
        "edges": len(edges),
        "branches": len(paths),
        "minimum_margin_micro": minimum_margin,
        "maximum_total_flips": maximum_flips,
        "rank_height": max(row["rank"] for row in states.values()),
    }


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument(
        "controller",
        type=Path,
        nargs="?",
        default=Path("data/stateful_9_9i_controller.json"),
    )
    parser.add_argument("--data-dir", type=Path, default=Path("data"))
    args = parser.parse_args()

    report = verify(args.controller, args.data_dir)
    print(
        f"states={report['states']} edges={report['edges']} "
        f"branches={report['branches']} "
        f"minimum_margin_micro={report['minimum_margin_micro']} "
        f"maximum_total_flips={report['maximum_total_flips']} "
        f"rank_height={report['rank_height']}"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
