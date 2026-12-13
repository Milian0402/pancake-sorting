#!/usr/bin/env python3
"""Finite interface checks for generic long-block normalization.

This module deliberately makes no arbitrary-size theorem claim. It provides the
concrete cycle/run operations used to instantiate the formal controller model,
checks the archived star support, and exhaustively exercises small physical
instances. The all-size theorem lives only in
``proof/LongBlockControllerBisimulation.lean`` and
``proof/LongBlockTraceValidity.lean`` and is composed by
``verify_long_block_controller_bisimulation.py``.
"""
from __future__ import annotations

import argparse
import itertools
import json
from pathlib import Path
from typing import Iterable, Sequence

from verify_published_certificate import (
    EXPECTED_STAR_CASE,
    parse_certificate,
    read_certificate,
    verify_file,
)
from verify_record_controller_runtime import verify as verify_controller_runtime
from verify_star_premise_bridge import verify as verify_star_premise


A = 1799
B = 2395


def bond(left: int, right: int) -> tuple[int, int]:
    if left == right:
        raise AssertionError("target bonds cannot be loops")
    return (left, right) if left < right else (right, left)


def cycle_bonds(order: Sequence[int]) -> frozenset[tuple[int, int]]:
    if len(order) < 2:
        raise AssertionError("target cycle needs at least two atoms")
    return frozenset(
        bond(order[index], order[(index + 1) % len(order)])
        for index in range(len(order))
    )


def physical_bonds(stack: Sequence[int]) -> frozenset[tuple[int, int]]:
    return frozenset(
        bond(left, right) for left, right in zip(stack, stack[1:])
    )


def maximal_runs(
    stack: Sequence[int],
    target: frozenset[tuple[int, int]],
) -> tuple[tuple[int, ...], ...]:
    if not stack:
        return ()
    result: list[list[int]] = [[stack[0]]]
    for left, right in zip(stack, stack[1:]):
        if bond(left, right) in target:
            result[-1].append(right)
        else:
            result.append([right])
    return tuple(tuple(run) for run in result)


def potential(runs: Iterable[Sequence[int]]) -> int:
    return sum(A if len(run) == 1 else B for run in runs)


def remove_atom(values: Sequence[int], atom: int) -> tuple[int, ...]:
    if tuple(values).count(atom) != 1:
        raise AssertionError("contracted atom must occur exactly once")
    return tuple(value for value in values if value != atom)


def contract_runs(
    runs: Iterable[Sequence[int]], atom: int
) -> tuple[tuple[int, ...], ...]:
    result = []
    seen = 0
    for run in runs:
        row = tuple(value for value in run if value != atom)
        seen += len(run) - len(row)
        if row:
            result.append(row)
    if seen != 1:
        raise AssertionError("run partition did not contain contracted atom once")
    return tuple(result)


def component_boundaries(runs: Sequence[Sequence[int]]) -> tuple[int, ...]:
    result = []
    total = 0
    for run in runs:
        if not run:
            raise AssertionError("component boundary received an empty run")
        total += len(run)
        result.append(total)
    return tuple(result)


def flip(stack: Sequence[int], cut: int) -> tuple[int, ...]:
    if not 2 <= cut <= len(stack):
        raise AssertionError("invalid nontrivial prefix reversal")
    return tuple(reversed(stack[:cut])) + tuple(stack[cut:])


def choose_internal(run: Sequence[int]) -> int:
    if len(run) < 3:
        raise AssertionError("long-block contraction needs three atoms")
    return run[1]


def verify_small_instances(maximum_n: int = 7) -> dict[str, int]:
    """Supplementary exhaustive regression, never an all-size premise."""

    if not 3 <= maximum_n <= 9:
        raise AssertionError("maximum_n must lie in [3,9]")
    stacks = long_runs = cuts = resets = terminals = 0
    maximum_potential_delta = -(10**9)

    for size in range(3, maximum_n + 1):
        order = tuple(range(size))
        target = cycle_bonds(order)
        for stack in itertools.permutations(order):
            runs = maximal_runs(stack, target)
            for run in runs:
                if len(run) < 3:
                    continue
                atom = choose_internal(run)
                quotient_order = remove_atom(order, atom)
                quotient_target = cycle_bonds(quotient_order)
                quotient_stack = remove_atom(stack, atom)
                quotient_runs = maximal_runs(quotient_stack, quotient_target)
                if contract_runs(runs, atom) != quotient_runs:
                    raise AssertionError(
                        "initial maximal-run contraction changed external partition"
                    )
                delta = potential(quotient_runs) - potential(runs)
                if delta != 0:
                    raise AssertionError("long-block contraction changed potential")
                maximum_potential_delta = max(maximum_potential_delta, delta)
                stacks += 1
                long_runs += 1

                for quotient_cut in component_boundaries(quotient_runs):
                    if quotient_cut < 2:
                        continue
                    full_cut = quotient_cut + int(stack.index(atom) < quotient_cut)
                    if full_cut < 2:
                        continue
                    full_after = flip(stack, full_cut)
                    quotient_after = flip(quotient_stack, quotient_cut)
                    if remove_atom(full_after, atom) != quotient_after:
                        raise AssertionError(
                            "long-block deletion did not commute with reversal"
                        )
                    full_reset = maximal_runs(full_after, target)
                    quotient_reset = maximal_runs(
                        quotient_after, quotient_target
                    )
                    if contract_runs(full_reset, atom) != quotient_reset:
                        raise AssertionError(
                            "commit-all reset did not commute with contraction"
                        )
                    if potential(full_reset) != potential(quotient_reset):
                        raise AssertionError(
                            "post-reset singleton/block potential changed"
                        )
                    cuts += 1
                    resets += 1

                if len(quotient_runs) == 1:
                    if len(runs) != 1:
                        raise AssertionError(
                            "quotient terminal did not expand to full terminal"
                        )
                    terminals += 1

    if stacks == 0 or cuts == 0:
        raise AssertionError("long-block regression exercised no source or cut")
    return {
        "maximum_n": maximum_n,
        "long_block_sources": stacks,
        "long_runs_checked": long_runs,
        "component_boundary_flips": cuts,
        "post_flip_resets": resets,
        "terminal_expansions": terminals,
        "maximum_quotient_minus_full_potential": maximum_potential_delta,
    }


def verify_star_support(certificate: Path) -> dict[str, object]:
    premise = verify_star_premise(certificate)
    if premise.get("premise_derived") is not True:
        raise AssertionError("the exact physical star premise was not derived")
    route = premise.get("route")
    matcher = premise.get("physical_matcher")
    commitment = premise.get("commitment")
    if not isinstance(route, dict) or not isinstance(matcher, dict):
        raise AssertionError("star-premise report is malformed")
    if not isinstance(commitment, dict):
        raise AssertionError("star-premise commitment report is malformed")
    if route.get("child_path") != EXPECTED_STAR_CASE:
        raise AssertionError("the guarded star child changed")
    if (
        route.get("direct_child") is not True
        or route.get("forward_rebuilt") is not True
    ):
        raise AssertionError("the guarded star child is not reconstructed exactly")
    if matcher.get("marked_token") != "~G*H":
        raise AssertionError("the physical marked token changed")
    minimum_atoms = int(matcher.get("minimum_component_atoms", 0))
    if minimum_atoms < 3:
        raise AssertionError("the guarded star support is not a long block")
    if commitment.get("potential_nonincreasing") is not True:
        raise AssertionError("committing the guarded target bond is not free")
    return {
        "parent": route["parent_path"],
        "child": EXPECTED_STAR_CASE,
        "located_role": matcher["retained_role"],
        "star_cell": [
            "guarded-target-bond",
            matcher["retained_role"],
            matcher["contracted_role"],
        ],
        "star_cell_is_fusion": True,
        "physical_guard": (
            "preceding maximal run is nontrivial, ends at G, and is fused "
            "through the realized G-H target bond"
        ),
        "minimum_guarded_run_atoms": minimum_atoms,
        "target_bond_committed_for_free": True,
        "exact_premise": premise,
        "support_excluded_by_normalized_case": True,
    }


def verify(certificate: Path, maximum_n: int = 7) -> dict[str, object]:
    root = Path(__file__).resolve().parents[1]
    archive = verify_file(certificate)
    cases = parse_certificate(read_certificate(certificate).decode("ascii"))
    star = [case for case in cases if case.name == EXPECTED_STAR_CASE]
    if len(star) != 1:
        raise AssertionError("unique typed star leaf changed")
    if star[0].flips != 0:
        raise AssertionError("typed star leaf unexpectedly became physical")

    controller = verify_controller_runtime(root)
    if not controller.get("ordinary_runtime_complete", False):
        raise AssertionError("ordinary controller runtime is incomplete")
    if not controller.get("typed_induction_route_isolated", False):
        raise AssertionError("typed star route is not isolated")

    support = verify_star_support(certificate)
    regression = verify_small_instances(maximum_n)
    return {
        "schema": "long-block-normalization-finite-interface-v3",
        "status": "verified",
        "archive_sha256": archive["sha256"],
        "weights": {"singleton": A, "block": B},
        "finite_regression": regression,
        "star_support": support,
        "finite_scope": {
            "ordinary_runtime_available": True,
            "typed_route_isolated": True,
            "star_support_is_fusion": True,
            "star_support_minimum_atoms_three": True,
            "small_instance_regression_only": True,
            "record_theorem_use_permitted": False,
        },
        "all_size_proof_source": None,
    }


def main() -> int:
    root = Path(__file__).resolve().parents[1]
    parser = argparse.ArgumentParser()
    parser.add_argument(
        "--certificate",
        type=Path,
        default=root / "data/published_18_11_certificate.txt.gz",
    )
    parser.add_argument("--maximum-n", type=int, default=7)
    parser.add_argument("--json-out", type=Path)
    args = parser.parse_args()
    report = verify(args.certificate, args.maximum_n)
    rendered = json.dumps(report, indent=2, sort_keys=True) + "\n"
    print(rendered, end="")
    if args.json_out is not None:
        args.json_out.write_text(rendered, encoding="utf-8")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
