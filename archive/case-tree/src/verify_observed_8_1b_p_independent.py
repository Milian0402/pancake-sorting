#!/usr/bin/env python3
"""Independently verify the observation-assisted 8-1b-p replacement."""
from __future__ import annotations

import argparse
import json
from pathlib import Path
from typing import Any

from verify_observed_one_return_9_9i_independent import (
    A,
    B,
    C,
    OBSERVATION_COST_MICRO,
    SCALE,
    Case,
    canonical,
    case_matches_row,
    expand_at,
    path_slack,
)

OBSERVED_ENDPOINT = 3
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
EXPECTED_SLACKS = (
    493,
    688,
    195,
    195,
    195,
    195,
    195,
    894,
    493,
    92,
    92,
    92,
    92,
    195,
    195,
    195,
    195,
    195,
    195,
)


def verify_certificate(path: Path) -> dict[str, Any]:
    certificate = json.loads(path.read_text(encoding="utf-8"))
    if certificate.get("schema") != "observed-8-1b-p-replacement-v1":
        raise ValueError("unexpected 8-1b-p certificate schema")
    if certificate.get("status") != "deficient P2 leaf replaced":
        raise ValueError("8-1b-p certificate has the wrong status")
    if certificate.get("weights") != {
        "singleton": A,
        "block": B,
        "flip": C,
    }:
        raise ValueError("8-1b-p certificate weights changed")
    if certificate.get("scale") != SCALE:
        raise ValueError("8-1b-p scale changed")
    if certificate.get("observation_cost_micro") != OBSERVATION_COST_MICRO:
        raise ValueError("8-1b-p observation charge changed")
    if not case_matches_row(BASE, certificate.get("source", {})):
        raise ValueError("8-1b-p source image changed")

    children = expand_at(BASE, OBSERVED_ENDPOINT)
    rows = certificate.get("children")
    if not isinstance(rows, list) or len(rows) != len(children):
        raise ValueError("8-1b-p observation is not completely covered")
    if len(children) != len(EXPECTED_SLACKS):
        raise AssertionError("independent 8-1b-p fanout changed")

    slacks: list[int] = []
    depths: list[int] = []
    signatures: set[tuple[Any, ...]] = set()
    for index, (child, row) in enumerate(zip(children, rows)):
        if not isinstance(row, dict) or row.get("index") != index:
            raise ValueError(f"8-1b-p child index changed at {index}")
        if not case_matches_row(child, row):
            raise ValueError(f"8-1b-p child image changed at {index}")
        raw_path = row.get("path")
        if not isinstance(raw_path, list) or not raw_path:
            raise ValueError(f"8-1b-p child {index} has no fixed path")
        gain = path_slack(child, raw_path)
        if gain != EXPECTED_SLACKS[index] or row.get("slack") != gain:
            raise ValueError(f"8-1b-p child {index} has slack {gain}")
        margin = SCALE * gain - OBSERVATION_COST_MICRO
        if row.get("net_margin_micro") != margin:
            raise ValueError(f"8-1b-p child {index} margin is wrong")
        signature = (
            tuple((-1, -1) if token is None else token for token in child.tokens),
            tuple(sorted(child.edges)),
            child.cycle,
        )
        if signature in signatures:
            raise ValueError("8-1b-p observation contains duplicate outcomes")
        signatures.add(signature)
        slacks.append(gain)
        depths.append(len(raw_path))

    summary = {
        "leaf": "8-1b-p",
        "observation_endpoint": OBSERVED_ENDPOINT,
        "outcomes": len(children),
        "terminal_branches": len(children),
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
    if summary != expected or certificate.get("summary") != expected:
        raise ValueError(f"8-1b-p summary changed: {summary}")
    return {"verified": True, **summary}


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument(
        "certificate",
        type=Path,
        nargs="?",
        default=Path("data/observed_8_1b_p_replacement.json"),
    )
    args = parser.parse_args()
    print(json.dumps(verify_certificate(args.certificate), indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
