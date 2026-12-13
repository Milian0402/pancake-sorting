#!/usr/bin/env python3
"""Verify the rational proof object emitted by record_cycle_oracle.py.

This checker deliberately does not import the optimizer.  It independently
parses the policy edges, recovers their merge vectors from the original
integer-scaled drops, and checks both certificates in the JSON report:

* every fixed-policy edge satisfies the claimed rational potential inequality;
* every zero-flip edge strictly decreases the claimed termination rank.

Action/outcome semantics are checked separately by the oracle's adapter to the
repository's independent reveal-game verifier.
"""

from __future__ import annotations

import argparse
import csv
import json
from collections import defaultdict
from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path


@dataclass(frozen=True)
class Edge:
    source: str
    target: str
    action: str
    d_singletons: int
    d_blocks: int
    flips: int


def classify_drop(
    drop: int, *, singleton: int, block: int, scale: int
) -> tuple[int, int]:
    if drop % scale:
        raise ValueError(f"drop {drop} is not divisible by scale {scale}")
    units = drop // scale
    candidates: dict[int, list[tuple[int, int]]] = defaultdict(list)
    candidates[0].append((0, 0))
    candidates[2 * singleton - block].append((2, -1))
    candidates[singleton].append((1, 0))
    candidates[block].append((0, 1))
    matches = candidates.get(units, [])
    if len(matches) != 1:
        raise ValueError(
            f"drop {units} does not identify one merge vector: {matches or 'none'}"
        )
    return matches[0]


def parse_policy(
    path: Path, *, singleton: int, block: int, flip_cost: int, scale: int
) -> tuple[set[str], list[Edge]]:
    states: set[str] = set()
    targets: set[str] = set()
    edges: list[Edge] = []
    with path.open(newline="") as handle:
        reader = csv.DictReader(handle, delimiter="\t")
        required = {"state", "action", "target", "drop", "cost"}
        if reader.fieldnames is None or not required.issubset(reader.fieldnames):
            raise ValueError(f"unexpected policy header: {reader.fieldnames}")
        for line_number, row in enumerate(reader, 2):
            source = row["state"]
            states.add(source)
            action = row["action"]
            if action == "terminal":
                continue
            target = row["target"]
            if not target or target == "-":
                raise ValueError(f"line {line_number}: missing target")
            targets.add(target)
            flips = int(action.startswith("flip:"))
            if flips and int(row["cost"]) != flip_cost * scale:
                raise ValueError(f"line {line_number}: stored flip cost is inconsistent")
            d_singletons, d_blocks = classify_drop(
                int(row["drop"]), singleton=singleton, block=block, scale=scale
            )
            if not flips and (d_singletons or d_blocks):
                raise ValueError(f"line {line_number}: zero-flip edge has a merge")
            edges.append(
                Edge(source, target, action, d_singletons, d_blocks, flips)
            )
    missing = targets - states
    if missing:
        raise ValueError(f"targets missing from the policy: {sorted(missing)}")
    return states, edges


def verify(
    policy_path: Path,
    report_path: Path,
    *,
    singleton: int,
    block: int,
    flip_cost: int,
    scale: int,
) -> dict[str, object]:
    states, edges = parse_policy(
        policy_path,
        singleton=singleton,
        block=block,
        flip_cost=flip_cost,
        scale=scale,
    )
    report = json.loads(report_path.read_text())
    if report.get("states") != len(states) or report.get("outcomes") != len(edges):
        raise ValueError("report graph dimensions do not match the policy")
    if report.get("base_weights") != [singleton, block, flip_cost]:
        raise ValueError("report base weights do not match the requested policy")

    optimum = report.get("fixed_policy_optimum")
    if not isinstance(optimum, dict):
        raise ValueError("report has no fixed-policy optimum")
    a = Fraction(optimum["singleton"])
    b = Fraction(optimum["block"])
    c = Fraction(optimum["flip_cost"])
    if min(a, b, c) <= 0 or b > 2 * a:
        raise ValueError("claimed optimum violates the potential envelope")
    ratio = Fraction(optimum["ratio"])
    if ratio != a / c:
        raise ValueError("claimed ratio does not equal A/C")

    raw_credit = optimum.get("state_credit")
    if not isinstance(raw_credit, dict) or set(raw_credit) != states:
        raise ValueError("state-credit certificate does not cover the policy")
    credit = {state: Fraction(value) for state, value in raw_credit.items()}
    if min(credit.values(), default=Fraction(0)) < 0:
        raise ValueError("state credits must be nonnegative")

    termination = report.get("termination")
    if not isinstance(termination, dict) or not termination.get("zero_flip_acyclic"):
        raise ValueError("report does not claim zero-flip termination")
    raw_rank = termination.get("rank")
    if not isinstance(raw_rank, dict) or set(raw_rank) != states:
        raise ValueError("termination rank does not cover the policy")
    rank = {state: int(value) for state, value in raw_rank.items()}

    tight = 0
    minimum_slack: Fraction | None = None
    zero_flip_edges = 0
    for edge in edges:
        slack = (
            a * edge.d_singletons
            + b * edge.d_blocks
            - c * edge.flips
            + credit[edge.source]
            - credit[edge.target]
        )
        minimum_slack = slack if minimum_slack is None else min(minimum_slack, slack)
        if slack < 0:
            raise ValueError(
                f"potential inequality fails on {edge.source} -> {edge.target}: {slack}"
            )
        tight += int(slack == 0)
        if edge.flips == 0:
            zero_flip_edges += 1
            if rank[edge.source] <= rank[edge.target]:
                raise ValueError(
                    f"termination rank does not decrease on {edge.source} -> {edge.target}"
                )

    return {
        "states": len(states),
        "outcomes": len(edges),
        "ratio": str(ratio),
        "minimum_slack": str(minimum_slack or 0),
        "tight_edges": tight,
        "zero_flip_edges": zero_flip_edges,
        "proof_verified": True,
    }


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("policy")
    parser.add_argument("report")
    parser.add_argument("--singleton", type=int, required=True)
    parser.add_argument("--block", type=int, required=True)
    parser.add_argument("--flip-cost", type=int, required=True)
    parser.add_argument("--scale", type=int, default=64)
    args = parser.parse_args()
    summary = verify(
        Path(args.policy),
        Path(args.report),
        singleton=args.singleton,
        block=args.block,
        flip_cost=args.flip_cost,
        scale=args.scale,
    )
    print(json.dumps(summary, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
