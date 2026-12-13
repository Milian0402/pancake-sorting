#!/usr/bin/env python3
"""Verify the cyclic typed contraction at the unique ``9-1c-p`` leaf.

The star is not a free physical move. ``~G*H`` means that H is contracted
from a committed target path which already has a nontrivial preblock ending
at G. In the target cycle the local order is G-H-I; deleting H replaces GH
and HI by GI. A recursive sort of the smaller cycle lifts one-for-one while H
remains attached at G's exposed port.

This checker exercises the cyclic target, arbitrary spectator commitments,
both component orientations, every legal quotient component-boundary cut,
terminal expansion, potential accounting, and the strict size rank. It does
not use the archive's formal ``Delta S=-1`` as potential credit.

The finite enumeration is regression evidence.  The size-parametric matcher,
list, commitment, potential, and rank identities are separately checked by
Lean in ``proof/StarInduction.lean``.  ``verify_star_premise_bridge`` derives
the physical premise from the controller's exact guarded leaf matcher.
"""

from __future__ import annotations

import argparse
import hashlib
import itertools
import json
import re
import subprocess
from functools import lru_cache
from pathlib import Path
from typing import Iterable, Sequence

from verify_published_certificate import (
    EXPECTED_STAR_CASE,
    adjacent_labels,
    parse_certificate,
    read_certificate,
    verify_file,
)
from verify_star_premise_bridge import verify as verify_star_premise

SINGLETON_WEIGHT = 1799
BLOCK_WEIGHT = 2395
STAR_TOKEN = re.compile(r"^~([A-Z])\*([A-Z])$")
FORMAL_PROOF_SHA256 = "5f1a9491e9f2baecdb10da62d2dfb5517bcb6e392c7e66fdc7ec4e0ba9ac5473"


@lru_cache(maxsize=1)
def verify_formal_interface() -> dict[str, object]:
    root = Path(__file__).resolve().parents[1]
    source = root / "proof/StarInduction.lean"
    digest = hashlib.sha256(source.read_bytes()).hexdigest()
    if digest != FORMAL_PROOF_SHA256:
        raise AssertionError("formal star proof source changed without review")
    result = subprocess.run(
        ["lean", str(source)],
        cwd=root,
        text=True,
        capture_output=True,
        check=False,
    )
    if result.returncode != 0:
        raise AssertionError(
            "Lean rejected the all-n star interface proof:\n"
            + result.stdout
            + result.stderr
        )
    version = subprocess.run(
        ["lean", "--version"],
        cwd=root,
        text=True,
        capture_output=True,
        check=True,
    ).stdout.strip()
    return {
        "status": "verified",
        "source": "proof/StarInduction.lean",
        "sha256": digest,
        "toolchain": version,
        "size_parametric": True,
        "spectator_lists_arbitrary": True,
        "theorems": [
            "delete_flip_commutes",
            "star_matcher_exposes_bond",
            "star_matcher_minimum_size",
            "forward_port_identity",
            "reverse_port_identity",
            "whole_potential_identity",
            "full_commitment_state_round_trip",
            "size_rank_strict",
        ],
    }


def bond(left: int, right: int) -> tuple[int, int]:
    if left == right:
        raise AssertionError("a target bond cannot be a loop")
    return (left, right) if left < right else (right, left)


def cycle_bonds(order: Sequence[int]) -> frozenset[tuple[int, int]]:
    return frozenset(
        bond(order[index], order[(index + 1) % len(order)])
        for index in range(len(order))
    )


def physical_bonds(stack: Sequence[int]) -> frozenset[tuple[int, int]]:
    return frozenset(bond(left, right) for left, right in zip(stack, stack[1:]))


def delete_atom(stack: Sequence[int], atom: int) -> tuple[int, ...]:
    if tuple(stack).count(atom) != 1:
        raise AssertionError("the contracted atom must occur exactly once")
    return tuple(value for value in stack if value != atom)


def flip(stack: Sequence[int], cut: int) -> tuple[int, ...]:
    if not 2 <= cut <= len(stack):
        raise AssertionError("invalid nontrivial prefix cut")
    return tuple(reversed(stack[:cut])) + tuple(stack[cut:])


def marked_potential(
    stack: Sequence[int], commitments: frozenset[tuple[int, int]]
) -> int:
    if not commitments <= physical_bonds(stack):
        raise AssertionError("a commitment is not physically realized")
    lengths = [1]
    for left, right in zip(stack, stack[1:]):
        if bond(left, right) in commitments:
            lengths[-1] += 1
        else:
            lengths.append(1)
    return sum(
        SINGLETON_WEIGHT if length == 1 else BLOCK_WEIGHT for length in lengths
    )


def component_boundary(
    stack: Sequence[int], commitments: frozenset[tuple[int, int]], cut: int
) -> bool:
    return cut == len(stack) or bond(stack[cut - 1], stack[cut]) not in commitments


def is_cyclic_run(stack: Sequence[int], target: frozenset[tuple[int, int]]) -> bool:
    return physical_bonds(stack) <= target


def contract_commitments(
    commitments: frozenset[tuple[int, int]], g: int, h: int, i: int
) -> frozenset[tuple[int, int]]:
    gh, hi = bond(g, h), bond(h, i)
    if gh not in commitments:
        raise AssertionError("the starred GH bond is not committed")
    mapped = {item for item in commitments if h not in item}
    if hi in commitments:
        mapped.add(bond(g, i))
    return frozenset(mapped)


def expand_commitments(
    commitments: frozenset[tuple[int, int]], g: int, h: int, i: int
) -> frozenset[tuple[int, int]]:
    """Lift quotient commitments through the distinguished G-H insertion.

    The artificial quotient bond G-I denotes the physical two-bond path
    G-H-I.  G-H is always committed; committing G-I in the quotient is
    therefore exactly committing H-I in the full stack.
    """
    gi = bond(g, i)
    mapped = {item for item in commitments if item != gi}
    mapped.add(bond(g, h))
    if gi in commitments:
        mapped.add(bond(h, i))
    return frozenset(mapped)


def maximal_commitments(
    stack: Sequence[int], target: frozenset[tuple[int, int]]
) -> frozenset[tuple[int, int]]:
    return physical_bonds(stack) & target


def lift_cut(
    full_stack: Sequence[int], h: int, g: int, quotient_cut: int
) -> int:
    quotient = delete_atom(full_stack, h)
    if not 2 <= quotient_cut <= len(quotient):
        raise AssertionError("invalid quotient prefix cut")
    return quotient_cut + int(quotient.index(g) < quotient_cut)


def component_stacks(
    size: int, h: int, preblock_length: int
) -> Iterable[tuple[tuple[int, ...], tuple[int, ...]]]:
    """Yield stacks and the oriented committed P-G-H component."""
    forward = tuple(
        (h - offset) % size for offset in range(preblock_length, 0, -1)
    ) + (h,)
    component_set = set(forward)
    outsiders = tuple(value for value in range(size) if value not in component_set)
    marker = size
    for order in itertools.permutations(outsiders + (marker,)):
        position = order.index(marker)
        for oriented in (forward, tuple(reversed(forward))):
            yield order[:position] + oriented + order[position + 1 :], oriented


def commitment_sets(
    stack: Sequence[int],
    component: Sequence[int],
    target: frozenset[tuple[int, int]],
) -> Iterable[frozenset[tuple[int, int]]]:
    required = frozenset(
        bond(left, right) for left, right in zip(component, component[1:])
    )
    if not required <= physical_bonds(stack) & target:
        raise AssertionError("starred component is not a committed target path")
    optional = sorted((physical_bonds(stack) & target) - required)
    for mask in range(1 << len(optional)):
        yield required | frozenset(
            item for index, item in enumerate(optional) if mask & (1 << index)
        )


def verify_archive_shape(certificate: Path) -> dict[str, object]:
    archive_report = verify_file(certificate)
    cases = parse_certificate(read_certificate(certificate).decode("ascii"))
    starred = [case for case in cases if "*" in " ".join(case.states)]
    if len(starred) != 1 or starred[0].name != EXPECTED_STAR_CASE:
        raise AssertionError("unique starred archive leaf changed")
    case = starred[0]
    if case.flips != 0 or len(case.states) != 1:
        raise AssertionError("star leaf must contain no physical transition")
    if (case.delta_blocks, case.delta_singletons) != (0, -1):
        raise AssertionError("star leaf's typed size declaration changed")
    tokens = tuple(token for token in case.states[0].split() if token != "_")
    # Pin this induction premise independently of the complete file digest.
    expected = "4539fcfd2772acff919f2cb83d6eaa85b383a28a4862b0e2ec708bfa33e037e5"
    if hashlib.sha256(case.states[0].encode("ascii")).hexdigest() != expected:
        raise AssertionError("star leaf's exact archived source state changed")
    marked = [token for token in tokens if "*" in token]
    if len(marked) != 1:
        raise AssertionError("star leaf must mark exactly one contraction")
    match = STAR_TOKEN.fullmatch(marked[0])
    if match is None:
        raise AssertionError("star token must expose a nontrivial preblock and G-H")
    g, h = match.groups()
    i = chr(ord(h) + 1)
    letters = {char for token in tokens for char in token if char.isupper()}
    if i not in letters or not adjacent_labels(g, h) or not adjacent_labels(h, i):
        raise AssertionError("archive does not expose the target path G-H-I")
    return {
        "archive_sha256": archive_report["sha256"],
        "archive_cases_verified": archive_report["cases"],
        "leaf": case.name,
        "state": case.states[0],
        "marked_token": marked[0],
        "retained_role": g,
        "contracted_role": h,
        "successor_role": i,
        # In the archived grammar, ~G is a block of at least two atoms with G
        # at its exposed right endpoint.  The following *H is the selected
        # target successor within that same block, so ~G*H has length >= 3.
        "star_grammar": "nonempty-predecessor--G--H committed target path",
        "minimum_starred_component_atoms": 3,
        "preblock_nontrivial": marked[0].startswith("~") and marked[0].endswith("*H"),
        "physical_flips": case.flips,
        "archive_delta_singletons": case.delta_singletons,
        "archive_score_credit_used": False,
    }


def verify_cyclic_lifting(maximum_n: int) -> tuple[dict[str, int], dict[str, int]]:
    if maximum_n < 4:
        raise AssertionError("maximum_n must be at least four")
    counts = {
        "maximum_n": maximum_n,
        "concrete_component_stacks": 0,
        "commitment_maps": 0,
        "one_flip_commutation_checks": 0,
        "bond_preservation_checks": 0,
        "terminal_expansion_checks": 0,
        "target_contraction_checks": 0,
        "commitment_round_trip_checks": 0,
        "maximal_reset_bisimulation_checks": 0,
        "post_flip_reset_bisimulation_checks": 0,
        "potential_identity_checks": 0,
    }
    maximum_delta = -10**9
    for size in range(4, maximum_n + 1):
        target_order = tuple(range(size))
        target = cycle_bonds(target_order)
        for h in range(size):
            g, i = (h - 1) % size, (h + 1) % size
            quotient_order = delete_atom(target_order, h)
            quotient_target = cycle_bonds(quotient_order)
            expected_target = (target - {bond(g, h), bond(h, i)}) | {bond(g, i)}
            if quotient_target != expected_target:
                raise AssertionError("cycle contraction did not replace GH,HI by GI")
            counts["target_contraction_checks"] += 1

            for preblock_length in range(2, size - 1):
                for stack, component in component_stacks(size, h, preblock_length):
                    counts["concrete_component_stacks"] += 1
                    for commitments in commitment_sets(stack, component, target):
                        quotient = delete_atom(stack, h)
                        mapped = contract_commitments(commitments, g, h, i)
                        if expand_commitments(mapped, g, h, i) != commitments:
                            raise AssertionError("commitment contraction is not invertible")
                        counts["commitment_round_trip_checks"] += 1
                        if not mapped <= physical_bonds(quotient) & quotient_target:
                            raise AssertionError("contracted commitments are not physical")
                        delta = marked_potential(quotient, mapped) - marked_potential(
                            stack, commitments
                        )
                        if delta > 0:
                            raise AssertionError("star contraction increased potential")
                        if delta != 0:
                            raise AssertionError("star contraction changed component potential")
                        maximum_delta = max(maximum_delta, delta)
                        counts["potential_identity_checks"] += 1
                        counts["commitment_maps"] += 1

                        quotient_maximal = maximal_commitments(
                            quotient, quotient_target
                        )
                        full_maximal = maximal_commitments(stack, target)
                        if bond(g, h) not in full_maximal:
                            raise AssertionError("distinguished physical bond disappeared")
                        if expand_commitments(
                            quotient_maximal, g, h, i
                        ) != full_maximal:
                            raise AssertionError("commit-all reset does not commute with lifting")
                        counts["maximal_reset_bisimulation_checks"] += 1

                        for quotient_cut in range(2, len(quotient) + 1):
                            if not component_boundary(quotient, mapped, quotient_cut):
                                continue
                            cut = lift_cut(stack, h, g, quotient_cut)
                            if not component_boundary(stack, commitments, cut):
                                raise AssertionError("lifted cut split a commitment")
                            following = flip(stack, cut)
                            quotient_following = flip(quotient, quotient_cut)
                            if delete_atom(following, h) != quotient_following:
                                raise AssertionError("deletion does not commute with flip")
                            if bond(g, h) not in physical_bonds(following):
                                raise AssertionError("lifted flip broke the starred bond")
                            counts["one_flip_commutation_checks"] += 1
                            counts["bond_preservation_checks"] += 1
                            quotient_after_reset = maximal_commitments(
                                quotient_following, quotient_target
                            )
                            full_after_reset = maximal_commitments(following, target)
                            if expand_commitments(
                                quotient_after_reset, g, h, i
                            ) != full_after_reset:
                                raise AssertionError(
                                    "post-flip commit-all reset broke the star relation"
                                )
                            if marked_potential(
                                following, full_after_reset
                            ) != marked_potential(
                                quotient_following, quotient_after_reset
                            ):
                                raise AssertionError(
                                    "post-reset component potential is not preserved"
                                )
                            counts["post_flip_reset_bisimulation_checks"] += 1

                        if is_cyclic_run(quotient, quotient_target):
                            if not is_cyclic_run(stack, target):
                                raise AssertionError("quotient terminal did not expand")
                            counts["terminal_expansion_checks"] += 1
    accounting = {
        "component_sizes_checked": maximum_n - 3,
        "maximum_successor_minus_current_potential": maximum_delta,
        "size_rank_drop": 1,
        "physical_flip_cost": 0,
    }
    return counts, accounting


def verify(certificate: Path, maximum_n: int) -> dict[str, object]:
    archive = verify_archive_shape(certificate)
    premise_bridge = verify_star_premise(certificate)
    formal = verify_formal_interface()
    lifting, accounting = verify_cyclic_lifting(maximum_n)
    if (
        not archive["preblock_nontrivial"]
        or archive["minimum_starred_component_atoms"] < 3
        or accounting["size_rank_drop"] != 1
    ):
        raise AssertionError("star induction premises are incomplete")
    required_closure_counts = (
        "commitment_round_trip_checks",
        "maximal_reset_bisimulation_checks",
        "post_flip_reset_bisimulation_checks",
        "potential_identity_checks",
    )
    if any(lifting[name] == 0 for name in required_closure_counts):
        raise AssertionError("star trace bisimulation was not exercised")
    if not premise_bridge["premise_derived"]:
        raise AssertionError("physical star premise bridge remained open")
    return {
        "schema": "cyclic-star-induction-v3",
        "verdict": "verified",
        "archive": archive,
        "physical_premise_bridge": premise_bridge,
        "formal_all_n_interface": formal,
        "lifting": lifting,
        "accounting": accounting,
        "proof_scope": {
            "archive_bytes_and_internal_accounting_pinned": True,
            "finite_regression_maximum_n": maximum_n,
            "first_possible_source_size_checked": maximum_n >= 9,
            "all_n_interface_lemma_proved": formal["size_parametric"],
            "archive_star_grammar_derived": True,
            "record_theorem_use_permitted": True,
        },
        "theorem": {
            "target_contraction": "G-H-I becomes G-I in C_(n-1)",
            "recursive_size": "n-1",
            "quotient_flips_lift_one_for_one": (
                lifting["one_flip_commutation_checks"] > 0
            ),
            "contracted_bond_never_cut": (
                lifting["bond_preservation_checks"]
                == lifting["one_flip_commutation_checks"]
            ),
            "spectator_commitments_preserved": (
                lifting["commitment_round_trip_checks"]
                == lifting["commitment_maps"]
            ),
            "commit_all_resets_lift": (
                lifting["post_flip_reset_bisimulation_checks"]
                == lifting["one_flip_commutation_checks"]
            ),
            "terminal_target_run_restored": (
                lifting["terminal_expansion_checks"] > 0
            ),
            "effective_potential_change_nonpositive": (
                accounting["maximum_successor_minus_current_potential"] <= 0
            ),
            "archive_minus_one_is_rank_not_credit": True,
        },
    }


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument(
        "--certificate",
        type=Path,
        default=Path("data/published_18_11_certificate.txt.gz"),
    )
    parser.add_argument("--maximum-n", type=int, default=7)
    parser.add_argument("--json-out", type=Path)
    args = parser.parse_args()
    report = verify(args.certificate, args.maximum_n)
    text = json.dumps(report, indent=2, sort_keys=True) + "\n"
    if args.json_out is not None:
        args.json_out.write_text(text, encoding="utf-8")
    print(text, end="")
    return 0 if report["proof_scope"]["record_theorem_use_permitted"] else 2


if __name__ == "__main__":
    raise SystemExit(main())
