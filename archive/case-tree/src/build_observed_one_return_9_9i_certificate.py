#!/usr/bin/env python3
"""Build the one-observation exact-return 9-9i certificate.

PR #50 proves that the mode core-g0-oldE-g0 has no fixed whole-gap
continuation. Revealing the missing target neighbor of endpoint 9 produces
twenty canonical outcomes, each with a fixed paying continuation.
"""
from __future__ import annotations

import argparse
import json
from pathlib import Path
from typing import Any

from audit_persistent_9_9i_modes import persistent_return_modes
from cyclic_cases import _expand_at, format_edges, format_tokens
from verify_gap_end_certificates import verify_path

MODE = "core-g0-oldE-g0"
WEIGHTS = {"singleton": 1799, "block": 2395, "flip": 1100}
SCALE = 64
RETURN_DEBT = 11
OBSERVATION_COST_MICRO = 8
OBSERVATION_ENDPOINT = 9

PATHS: dict[int, tuple[int, ...]] = {
    0: (1, 8, 4, 12, 12, 8, 9),
    1: (1, 8, 6, 12, 12, 8, 9),
    2: (1, 8, 2, 12, 12, 8, 9),
    3: (11, 14, 10, 6, 9, 3, 2),
    4: (9, 14, 12, 6, 11, 5, 4),
    5: (1, 6, 4, 10, 10, 6, 7),
    6: (4, 8, 4, 10),
    7: (11, 12, 8, 6, 7, 1, 10),
    8: (11, 12, 8, 8, 1, 11),
    9: (12, 14, 13, 13, 9, 6, 8, 2),
    10: (11, 14, 10, 10, 3, 2),
    11: (12, 13),
    12: (9, 14, 12, 12, 5, 4),
    13: (10, 13),
    14: (6, 10, 4, 12),
    15: (7, 13),
    16: (4, 10, 6, 12),
    17: (5, 13),
    18: (2, 10, 8, 12),
    19: (3, 13),
}


def case_row(case: Any) -> dict[str, Any]:
    return {
        "tokens": format_tokens(case.tokens),
        "edges": format_edges(case.edges),
        "cycle": bool(case.cycle),
    }


def path_slack(case: Any, path: tuple[int, ...]) -> int:
    return verify_path(
        case.tokens,
        case.edges,
        path,
        singleton_weight=WEIGHTS["singleton"],
        block_weight=WEIGHTS["block"],
        end_credit=0,
        flip_cost=WEIGHTS["flip"],
    ).slack


def build_certificate() -> dict[str, Any]:
    modes = dict(persistent_return_modes())
    if MODE not in modes:
        raise AssertionError(f"missing exact one-return mode {MODE}")
    base = modes[MODE]
    children = _expand_at(base, OBSERVATION_ENDPOINT)
    if len(children) != 20:
        raise AssertionError(f"observation fanout changed: {len(children)}")
    if set(PATHS) != set(range(len(children))):
        raise AssertionError("one-observation policy is not total")

    rows: list[dict[str, Any]] = []
    slacks: list[int] = []
    depths: list[int] = []
    for index, case in enumerate(children):
        path = PATHS[index]
        slack = path_slack(case, path)
        if slack < 92:
            raise AssertionError(f"child {index} has slack {slack}")
        rows.append(
            {
                "index": index,
                **case_row(case),
                "path": list(path),
                "slack": slack,
            }
        )
        slacks.append(slack)
        depths.append(len(path))

    margins = [
        SCALE * slack - SCALE * RETURN_DEBT - OBSERVATION_COST_MICRO
        for slack in slacks
    ]
    summary = {
        "observed_child_count": len(children),
        "terminal_branch_count": len(children),
        "minimum_continuation_slack": min(slacks),
        "maximum_continuation_slack": max(slacks),
        "maximum_continuation_flips": max(depths),
        "maximum_observations": 1,
        "minimum_net_margin_micro": min(margins),
    }
    expected = {
        "observed_child_count": 20,
        "terminal_branch_count": 20,
        "minimum_continuation_slack": 92,
        "maximum_continuation_slack": 688,
        "maximum_continuation_flips": 8,
        "maximum_observations": 1,
        "minimum_net_margin_micro": 5176,
    }
    if summary != expected:
        raise AssertionError(f"certificate summary changed: {summary}")

    return {
        "schema": "observed-one-return-9-9i-v2",
        "weights": WEIGHTS,
        "scale": SCALE,
        "return_debt": RETURN_DEBT,
        "observation_cost_micro": OBSERVATION_COST_MICRO,
        "observation_endpoint": OBSERVATION_ENDPOINT,
        "base": case_row(base),
        "children": rows,
        "summary": summary,
    }


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument(
        "--output",
        type=Path,
        default=Path("data/observed_one_return_9_9i_certificate.json"),
    )
    args = parser.parse_args()
    certificate = build_certificate()
    rendered = json.dumps(certificate, indent=2, sort_keys=True) + "\n"
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(rendered, encoding="utf-8")
    summary = certificate["summary"]
    print(
        f"branches={summary['terminal_branch_count']} "
        f"minimum_slack={summary['minimum_continuation_slack']} "
        f"maximum_flips={summary['maximum_continuation_flips']} "
        f"minimum_margin_micro={summary['minimum_net_margin_micro']}"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
