#!/usr/bin/env python3
"""Exact recurrent-cycle optimizer for a fixed reveal-game policy.

A local improvement matters only when it changes every worst recurrent cycle.
The oracle removes artificial non-flip charges, verifies zero-flip termination
separately, minimizes the fixed policy's asymptotic coefficient exactly, and
returns the critical zero-slack SCCs where actions must change.
"""

from __future__ import annotations

import argparse
import csv
import json
from fractions import Fraction
from pathlib import Path
from typing import Optional

from record_cycle_cycles import distinct_cycle_vectors
from record_cycle_model import (
    CycleWitness,
    PolicyEdge,
    parse_certificate,
    shortest_potential,
)
from record_cycle_optimize import (
    PolicyOptimum,
    analyze_policy,
    optimize_policy_ratio,
    report_json,
)

__all__ = [
    "CycleWitness",
    "PolicyEdge",
    "PolicyOptimum",
    "analyze_policy",
    "distinct_cycle_vectors",
    "optimize_policy_ratio",
    "parse_certificate",
    "report_json",
    "shortest_potential",
    "verify_policy_semantics",
]


def verify_policy_semantics(
    path: Path, *, singleton: int, block: int, scale: int
) -> dict[str, int]:
    """Independently re-derive actions and outcomes, ignoring micro-charges."""
    try:
        import verify_reveal_game as verifier
        from cyclic_cases import Case, canonical, case_key, free_endpoints, roots
    except ImportError as error:  # pragma: no cover
        raise RuntimeError(
            "semantic verification requires the repository reveal-game modules"
        ) from error

    states: dict[str, object] = {}
    actions: dict[str, str] = {}
    terminal: set[str] = set()
    declared: dict[tuple[str, str], dict[str, int]] = {}
    rows = 0
    with path.open(newline="") as handle:
        reader = csv.DictReader(handle, delimiter="\t")
        required = {
            "state", "tokens", "edges", "marker", "action", "target", "drop"
        }
        if reader.fieldnames is None or not required.issubset(reader.fieldnames):
            raise ValueError(f"unexpected certificate header: {reader.fieldnames}")
        for line_number, row in enumerate(reader, 2):
            case = canonical(Case(
                verifier.parse_tokens(row["tokens"]),
                verifier.parse_edges(row["edges"]),
                row["marker"] == "cycle",
            ))
            name = row["state"]
            previous = states.setdefault(name, case)
            if case_key(previous) != case_key(case):
                raise ValueError(f"line {line_number}: state {name} is redefined")
            label = row["action"]
            if label == "terminal":
                terminal.add(name)
                continue
            if name in terminal:
                raise ValueError(f"line {line_number}: terminal state has an action")
            if actions.setdefault(name, label) != label:
                raise ValueError(f"line {line_number}: state chooses two actions")
            target = row["target"]
            if not target or target == "-":
                raise ValueError(f"line {line_number}: nonterminal row lacks target")
            slot = declared.setdefault((name, label), {})
            if target in slot:
                raise ValueError(f"line {line_number}: duplicate target {target}")
            slot[target] = int(row["drop"])
            rows += 1

    missing = {
        target for outcomes in declared.values() for target in outcomes
        if target not in states
    }
    if missing:
        raise ValueError(f"undefined outcome targets: {sorted(missing)}")
    by_key: dict[object, str] = {}
    for name, case in states.items():
        key = case_key(case)
        if key in by_key:
            raise ValueError(f"duplicate canonical states {by_key[key]} and {name}")
        by_key[key] = name
    for root in roots():
        if case_key(root) not in by_key:
            raise ValueError("a reveal-game root is missing")

    checked = sinks = 0
    for name, case in states.items():
        if verifier.is_sink_case(case):
            if name in actions or name not in terminal:
                raise ValueError(f"sink {name} is not terminal")
            sinks += 1
            continue
        if name in terminal or name not in actions:
            raise ValueError(f"open state {name} lacks exactly one action")
        label = actions[name]
        try:
            kind, raw_argument = label.split(":", 1)
            argument = int(raw_argument)
        except ValueError as error:
            raise ValueError(f"state {name} has malformed action {label}") from error
        if kind == "flip":
            derived = verifier.derive_flip(case, argument, singleton, block, scale)
            if derived is None:
                raise ValueError(f"state {name} chooses a symbolic no-op")
        elif kind == "observe":
            if case.cycle or argument not in free_endpoints(case):
                raise ValueError(f"state {name} observes an unavailable endpoint")
            derived = verifier.derive_observe(case, argument)
        elif kind == "forget":
            derived = verifier.derive_forget(case, argument)
        else:
            raise ValueError(f"state {name} has unknown action kind {kind}")

        declared_outcomes = declared.get((name, label))
        if declared_outcomes is None:
            raise ValueError(f"state {name} has no outcome rows")
        declared_by_key: dict[object, tuple[str, int]] = {}
        for target, drop in declared_outcomes.items():
            key = case_key(states[target])
            if key in declared_by_key:
                raise ValueError(f"state {name} duplicates a canonical outcome")
            declared_by_key[key] = (target, drop)
        if set(declared_by_key) != set(derived):
            raise ValueError(f"state {name} outcome set differs from derivation")
        for key, (target, drop) in declared_by_key.items():
            expected = derived[key][1]
            if drop != expected:
                raise ValueError(
                    f"state {name} -> {target} drop {drop}, expected {expected}"
                )
        checked += 1
    return {
        "states": len(states), "sinks": sinks,
        "actions_verified": checked, "outcome_rows": rows,
    }


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("certificate")
    parser.add_argument("--singleton", type=int, default=18)
    parser.add_argument("--block", type=int, default=24)
    parser.add_argument("--flip-cost", type=int, default=11)
    parser.add_argument("--scale", type=int, default=64)
    parser.add_argument("--max-cuts", type=int, default=10_000)
    parser.add_argument("--skip-semantic-verification", action="store_true")
    args = parser.parse_args()
    path = Path(args.certificate)

    semantic = None
    if not args.skip_semantic_verification:
        semantic = verify_policy_semantics(
            path, singleton=args.singleton, block=args.block, scale=args.scale
        )
    vertices, edges = parse_certificate(
        path, singleton=args.singleton, block=args.block,
        flip_cost=args.flip_cost, scale=args.scale,
    )
    analysis = analyze_policy(
        vertices, edges, singleton=args.singleton, block=args.block,
        flip_cost=args.flip_cost, max_cuts=args.max_cuts,
    )
    report = report_json(
        vertices, edges, analysis, singleton=args.singleton,
        block=args.block, flip_cost=args.flip_cost,
    )
    report["semantic_verification"] = (
        {"skipped": True} if semantic is None else semantic
    )
    print(json.dumps(report, indent=2, sort_keys=True))

    if not analysis["base_feasible"]:
        return 2
    if analysis["termination_rank"] is None:
        return 3
    optimum: Optional[PolicyOptimum] = analysis["optimum"]  # type: ignore[assignment]
    if optimum is None:
        return 4
    return int(optimum.ratio >= Fraction(args.singleton, args.flip_cost))


if __name__ == "__main__":
    raise SystemExit(main())
