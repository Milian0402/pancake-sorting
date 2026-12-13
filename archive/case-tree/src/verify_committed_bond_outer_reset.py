#!/usr/bin/env python3
"""Verify the commit-all reset wrapper for the archived controller.

The wrapper starts each ordinary outer macro with every currently realized
physical target edge committed. It executes the archived object-boundary word,
committing only its declared landings, then commits every surviving target edge
at the exit. This makes the endpoint committed-bond score equal to the original
maximal-run score without allowing accidental intermediate bonds to constrain
later cuts.
"""
from __future__ import annotations

import argparse
import itertools
import json
from collections import Counter
from pathlib import Path
from typing import Sequence

from audit_concrete_cut_lifting import collect_cut_lift_audit
from verify_published_certificate import (
    EXPECTED_CASES,
    EXPECTED_STAR_CASE,
    EXPECTED_TRANSITIONS,
    parse_certificate,
    read_certificate,
    verify_file,
)

ROOT = Path(__file__).resolve().parents[1]
CERTIFICATE = ROOT / "data" / "published_18_11_certificate.txt.gz"
A = 1799
B = 2395
C = 1100


def edge(left: int, right: int) -> tuple[int, int]:
    if left == right:
        raise ValueError("target edges cannot be loops")
    return (left, right) if left < right else (right, left)


def target_edges(size: int) -> frozenset[tuple[int, int]]:
    return frozenset(edge(value, (value + 1) % size) for value in range(size))


def physical_edges(stack: Sequence[int]) -> frozenset[tuple[int, int]]:
    return frozenset(edge(left, right) for left, right in zip(stack, stack[1:]))


def marked_potential(
    stack: Sequence[int], marked: frozenset[tuple[int, int]]
) -> int:
    if not marked <= physical_edges(stack):
        raise AssertionError("a commitment is not physically realized")
    lengths = [1]
    for left, right in zip(stack, stack[1:]):
        if edge(left, right) in marked:
            lengths[-1] += 1
        else:
            lengths.append(1)
    return sum(A if length == 1 else B for length in lengths)


def exhaustive_reset_check(maximum_n: int = 7) -> dict[str, int]:
    if not 2 <= maximum_n <= 8:
        raise ValueError("maximum_n must lie in [2,8]")
    marked_states = optional_commitments = 0
    maximum_reset_drop = 0
    for size in range(2, maximum_n + 1):
        target = target_edges(size)
        for stack in itertools.permutations(range(size)):
            realized = tuple(sorted(target & physical_edges(stack)))
            full = frozenset(realized)
            full_potential = marked_potential(stack, full)
            for mask in range(1 << len(realized)):
                marked = frozenset(
                    item
                    for index, item in enumerate(realized)
                    if mask & (1 << index)
                )
                before = marked_potential(stack, marked)
                if full_potential > before:
                    raise AssertionError("commit-all reset increased the potential")
                marked_states += 1
                optional_commitments += len(full - marked)
                maximum_reset_drop = max(
                    maximum_reset_drop, before - full_potential
                )
    return {
        "maximum_n": maximum_n,
        "marked_states": marked_states,
        "optional_commitments": optional_commitments,
        "maximum_reset_drop": maximum_reset_drop,
    }


def near_record_score(case) -> int:
    return B * case.delta_blocks + A * case.delta_singletons + C * case.flips


def build_report(maximum_n: int = 7) -> dict[str, object]:
    if B > 2 * A:
        raise AssertionError("committed-run potential is not bounded by A*n")
    merge_credits = {
        "singleton_singleton": 2 * A - B,
        "singleton_block": A,
        "block_block": B,
    }
    if min(merge_credits.values()) <= 0:
        raise AssertionError("commit-all reset is not monotone")

    archive = verify_file(CERTIFICATE)
    cases = parse_certificate(read_certificate(CERTIFICATE).decode("ascii"))
    if len(cases) != EXPECTED_CASES:
        raise AssertionError("archived case count changed")

    cut_audit = collect_cut_lift_audit(CERTIFICATE)
    if not cut_audit.complete:
        raise AssertionError(f"archived cut lifting failed: {cut_audit.failures[:3]}")
    if cut_audit.transition_count != EXPECTED_TRANSITIONS:
        raise AssertionError("archived transition count changed")

    physical_cases = [case for case in cases if case.name != EXPECTED_STAR_CASE]
    induction_cases = [case for case in cases if case.name == EXPECTED_STAR_CASE]
    if len(induction_cases) != 1 or len(physical_cases) != EXPECTED_CASES - 1:
        raise AssertionError("induction split changed")

    scores = {case.name: near_record_score(case) for case in physical_cases}
    deficient = {name: score for name, score in scores.items() if score > 0}
    paying = {name: score for name, score in scores.items() if score <= 0}
    positive_counts = Counter(deficient.values())
    if len(deficient) != 308:
        raise AssertionError(f"near-record deficient census changed: {len(deficient)}")
    if positive_counts != Counter({11: 307, 22: 1}):
        raise AssertionError(f"near-record debt values changed: {positive_counts}")
    if len(paying) != 1987:
        raise AssertionError(f"near-record paying physical census changed: {len(paying)}")

    reset = exhaustive_reset_check(maximum_n)
    if maximum_n == 7 and reset != {
        "maximum_n": 7,
        "marked_states": 32920,
        "optional_commitments": 48986,
        "maximum_reset_drop": 10198,
    }:
        raise AssertionError(f"reset exhaustion changed: {reset}")

    return {
        "status": "ordinary outer controller compatible with committed bonds",
        "weights": {"singleton": A, "block": B, "flip": C},
        "reset_merge_credits": merge_credits,
        "small_state_reset": reset,
        "archive": {
            "cases": archive["cases"],
            "physical_cases": len(physical_cases),
            "induction_cases": len(induction_cases),
            "transitions": cut_audit.transition_count,
            "object_boundary_cuts": cut_audit.object_boundary_count,
            "whole_run_projections": cut_audit.projection_count,
            "positive_physical_prefixes": cut_audit.nonempty_prefix_count,
        },
        "near_record_endpoint_scores": {
            "paying_physical_leaves": len(paying),
            "deficient_physical_leaves": len(deficient),
            "positive_score_counts": {
                str(score): count for score, count in sorted(positive_counts.items())
            },
            "maximum_deficit": max(deficient.values()),
        },
        "theorem": (
            "Start an ordinary archived physical macro after committing every "
            "currently realized target edge. Execute each symbolic cut at its "
            "committed-component boundary, commit declared landings, leave "
            "accidental landings uncommitted, and commit all surviving target "
            "edges at exit. Source and exit marked potentials then equal the "
            "maximal-run potentials used by the archive, so every nondeficient "
            "physical leaf keeps exactly its endpoint score."
        ),
        "remaining_boundary": (
            "The 308 deficient leaves still need replacements or amortization. "
            "The unique starred induction discharge and the complete successor "
            "cycle and termination proof remain separate obligations."
        ),
    }


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--maximum-n", type=int, default=7)
    parser.add_argument("--json-out", type=Path)
    args = parser.parse_args()
    report = build_report(args.maximum_n)
    rendered = json.dumps(report, indent=2, sort_keys=True) + "\n"
    print(rendered, end="")
    if args.json_out is not None:
        args.json_out.parent.mkdir(parents=True, exist_ok=True)
        args.json_out.write_text(rendered, encoding="utf-8")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
