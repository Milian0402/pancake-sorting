#!/usr/bin/env python3
"""Build the observation-assisted replacement for deficient leaf 8-1b-p."""
from __future__ import annotations

import argparse
import json
from pathlib import Path
from typing import Any

from cyclic_cases import Case, _expand_at, canonical, format_edges, format_tokens
from verify_gap_end_certificates import verify_path

WEIGHTS = {"singleton": 1799, "block": 2395, "flip": 1100}
SCALE = 64
OBSERVATION_COST_MICRO = 8
OBSERVED_ENDPOINT = 3

# Canonical endpoint form of archived case 8-1b-p.
# Endpoint 3 is the anonymous free end of P~. The four declared target
# relations are A-B, C-D, P-Q, and H-I.
BASE = canonical(
    Case(
        (
            (0, 1),
            (2, 3),
            None,
            (4, 5),
            None,
            (6, 7),
            (8, 8),
            None,
            (9, 9),
            None,
            (10, 10),
            None,
        ),
        frozenset({(0, 7), (1, 10), (2, 5), (8, 9)}),
    )
)

PATHS: dict[int, tuple[int, ...]] = {
    0: (4, 2, 5, 3, 10),
    1: (6, 4, 7, 2, 11, 9, 2),
    2: (2, 5),
    3: (6, 4),
    4: (2, 3),
    5: (4, 2),
    6: (2, 5),
    7: (2, 6, 4),
    8: (2, 8, 8, 6, 4),
    9: (11, 9, 9, 7, 9, 7, 2),
    10: (13, 11, 11, 9, 11, 9, 2),
    11: (2, 8, 10, 8, 4, 2, 4),
    12: (11, 9, 9, 7, 9, 7, 2),
    13: (2, 12),
    14: (13, 11),
    15: (2, 10),
    16: (11, 9),
    17: (2, 8),
    18: (9, 7),
}
EXPECTED_SLACKS = {
    0: 493,
    1: 688,
    2: 195,
    3: 195,
    4: 195,
    5: 195,
    6: 195,
    7: 894,
    8: 493,
    9: 92,
    10: 92,
    11: 92,
    12: 92,
    13: 195,
    14: 195,
    15: 195,
    16: 195,
    17: 195,
    18: 195,
}


def case_row(case: Case) -> dict[str, Any]:
    return {
        "tokens": format_tokens(case.tokens),
        "edges": format_edges(case.edges),
        "cycle": bool(case.cycle),
    }


def slack(case: Case, path: tuple[int, ...]) -> int:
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
    children = _expand_at(BASE, OBSERVED_ENDPOINT)
    if len(children) != 19:
        raise AssertionError(f"8-1b-p observation fanout changed: {len(children)}")
    if set(PATHS) != set(range(len(children))):
        raise AssertionError("8-1b-p policy is not total")

    rows: list[dict[str, Any]] = []
    slacks: list[int] = []
    depths: list[int] = []
    for index, child in enumerate(children):
        path = PATHS[index]
        gain = slack(child, path)
        if gain != EXPECTED_SLACKS[index]:
            raise AssertionError(
                f"8-1b-p child {index}: slack {gain}, "
                f"expected {EXPECTED_SLACKS[index]}"
            )
        rows.append(
            {
                "index": index,
                **case_row(child),
                "path": list(path),
                "slack": gain,
                "net_margin_micro": SCALE * gain - OBSERVATION_COST_MICRO,
            }
        )
        slacks.append(gain)
        depths.append(len(path))

    summary = {
        "leaf": "8-1b-p",
        "observation_endpoint": OBSERVED_ENDPOINT,
        "outcomes": len(rows),
        "terminal_branches": len(rows),
        "minimum_slack": min(slacks),
        "maximum_slack": max(slacks),
        "maximum_flips": max(depths),
        "observations": 1,
        "minimum_net_margin_micro": SCALE * min(slacks)
        - OBSERVATION_COST_MICRO,
    }
    expected = {
        "leaf": "8-1b-p",
        "observation_endpoint": 3,
        "outcomes": 19,
        "terminal_branches": 19,
        "minimum_slack": 92,
        "maximum_slack": 894,
        "maximum_flips": 7,
        "observations": 1,
        "minimum_net_margin_micro": 5880,
    }
    if summary != expected:
        raise AssertionError(f"8-1b-p summary changed: {summary}")

    return {
        "schema": "observed-8-1b-p-replacement-v1",
        "status": "deficient P2 leaf replaced",
        "weights": WEIGHTS,
        "scale": SCALE,
        "observation_cost_micro": OBSERVATION_COST_MICRO,
        "source": case_row(BASE),
        "children": rows,
        "summary": summary,
    }


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument(
        "--output",
        type=Path,
        default=Path("data/observed_8_1b_p_replacement.json"),
    )
    args = parser.parse_args()
    certificate = build_certificate()
    rendered = json.dumps(certificate, indent=2, sort_keys=True) + "\n"
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(rendered, encoding="utf-8")
    summary = certificate["summary"]
    print(
        f"outcomes={summary['outcomes']} minimum_slack={summary['minimum_slack']} "
        f"maximum_flips={summary['maximum_flips']} "
        f"minimum_margin_micro={summary['minimum_net_margin_micro']}"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
