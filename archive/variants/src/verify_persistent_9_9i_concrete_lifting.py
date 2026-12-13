#!/usr/bin/env python3
"""Verify concrete boundary lifting for all persistent 9-9i continuations.

Every symbolic gap is either empty or one nonempty intact spectator word.  A
nonempty word is represented by one inert singleton because its internal run
potential is unchanged when the whole word is transported or reversed.  The
verifier enumerates every empty/nonempty assignment, translates each symbolic
cut to a concrete prefix length, replays oriented target intervals, contracts
all named target bonds, and recomputes the exact potential.

Unknown spectator bonds are deliberately omitted.  This is worst-case once the
initial objects are maximal runs: the physical atom permutation and every
tracked cut boundary are independent of those extra target edges, while adding
edges can only join final adjacent components and lower the final potential.
Bonds formed and later cut have no endpoint contribution.  Thus the no-extra-
bond replay lower-bounds the total potential drop for every spectator filling.
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass
import itertools
import json
from pathlib import Path

from verify_persistent_9_9i_universe import (
    IndependentCase,
    OBSERVATION_COST_MICRO,
    SCALE,
    TWO_RETURN_DEBT_MICRO,
    edge,
    load_case_rows,
    load_path_rows,
)


SINGLETON_WEIGHT = 1799
BLOCK_WEIGHT = 2395
FLIP_COST = 1100
EXPECTED_RAW_MINIMUM = 92
EXPECTED_BATCH_MARGIN_MICRO = 4472


@dataclass(frozen=True, slots=True)
class Piece:
    left: int
    right: int
    block: bool
    minimum_length: int
    gap_id: int | None = None

    def reversed(self) -> "Piece":
        return Piece(
            self.right,
            self.left,
            self.block,
            self.minimum_length,
            self.gap_id,
        )


@dataclass(frozen=True, slots=True)
class Bundle:
    kind: str
    pieces: tuple[Piece, ...]
    gap_id: int | None = None

    def reversed(self) -> "Bundle":
        return Bundle(
            self.kind,
            tuple(piece.reversed() for piece in reversed(self.pieces)),
            self.gap_id,
        )


@dataclass(frozen=True, slots=True)
class LiftAudit:
    slack: int
    delta_singletons: int
    delta_blocks: int
    minimum_prefix_length: int
    physical_cuts: tuple[int, ...]
    valid: bool
    reason: str = ""


def initial_bundles(
    case: IndependentCase,
    nonempty: tuple[bool, ...],
) -> tuple[Bundle, ...]:
    bundles: list[Bundle] = []
    gap_index = 0
    fresh = -1
    for token in case.tokens:
        if token is None:
            if nonempty[gap_index]:
                bundles.append(
                    Bundle(
                        "gap",
                        (Piece(fresh, fresh, False, 1, gap_index),),
                        gap_index,
                    )
                )
                fresh -= 1
            else:
                bundles.append(Bundle("gap", (), gap_index))
            gap_index += 1
        elif token[0] == token[1]:
            bundles.append(
                Bundle("run", (Piece(token[0], token[1], False, 1),))
            )
        else:
            bundles.append(
                Bundle("run", (Piece(token[0], token[1], True, 2),))
            )
    if gap_index != len(nonempty):
        raise AssertionError("gap assignment length mismatch")
    return tuple(bundles)


def flatten(bundles: tuple[Bundle, ...]) -> tuple[Piece, ...]:
    return tuple(piece for bundle in bundles for piece in bundle.pieces)


def named_bond(left: Piece, right: Piece, edges: frozenset[tuple[int, int]]) -> bool:
    if left.gap_id is not None or right.gap_id is not None:
        return False
    return edge(left.right, right.left) in edges


def potential_counts(
    pieces: tuple[Piece, ...],
    edges: frozenset[tuple[int, int]],
) -> tuple[int, int]:
    if not pieces:
        return 0, 0
    singletons = 0
    blocks = 0
    component_pieces = 1
    component_has_block = pieces[0].block
    for left, right in zip(pieces, pieces[1:]):
        if named_bond(left, right, edges):
            component_pieces += 1
            component_has_block = component_has_block or right.block
            continue
        if component_pieces == 1 and not component_has_block:
            singletons += 1
        else:
            blocks += 1
        component_pieces = 1
        component_has_block = right.block
    if component_pieces == 1 and not component_has_block:
        singletons += 1
    else:
        blocks += 1
    return singletons, blocks


def impossible_initial_assignment(
    pieces: tuple[Piece, ...],
    edges: frozenset[tuple[int, int]],
) -> bool:
    """An encoded maximal-run boundary cannot already carry a named bond."""
    return any(named_bond(left, right, edges) for left, right in zip(pieces, pieces[1:]))


def contract_bundles(
    bundles: tuple[Bundle, ...],
    edges: frozenset[tuple[int, int]],
) -> tuple[Bundle, ...]:
    work = list(bundles)
    while True:
        for index in range(len(work) - 1):
            left, right = work[index], work[index + 1]
            if left.kind != "run" or right.kind != "run":
                continue
            if not left.pieces or not right.pieces:
                raise AssertionError("run bundle is empty")
            if not named_bond(left.pieces[-1], right.pieces[0], edges):
                continue
            work[index : index + 2] = [
                Bundle("run", left.pieces + right.pieces)
            ]
            break
        else:
            return tuple(work)


def lift_one(
    case: IndependentCase,
    cuts: tuple[int, ...],
    nonempty: tuple[bool, ...],
) -> LiftAudit:
    bundles = initial_bundles(case, nonempty)
    pieces = flatten(bundles)
    if impossible_initial_assignment(pieces, case.edges):
        return LiftAudit(0, 0, 0, 0, (), False, "initial named bond")

    initial_s, initial_b = potential_counts(pieces, case.edges)
    physical_cuts: list[int] = []
    minimum_prefix = None
    for step, cut in enumerate(cuts, 1):
        if not 1 <= cut <= len(bundles):
            raise AssertionError(
                f"symbolic cut {cut} at step {step} exceeds {len(bundles)} bundles"
            )
        prefix = bundles[:cut]
        physical_cut = sum(len(bundle.pieces) for bundle in prefix)
        minimum_length = sum(
            piece.minimum_length for bundle in prefix for piece in bundle.pieces
        )
        if physical_cut <= 0:
            return LiftAudit(
                0,
                0,
                0,
                0,
                tuple(physical_cuts),
                False,
                "empty physical prefix",
            )
        if minimum_length < 2:
            return LiftAudit(
                0,
                0,
                0,
                minimum_length,
                tuple(physical_cuts),
                False,
                "one-pancake physical prefix",
            )
        physical_cuts.append(physical_cut)
        minimum_prefix = (
            minimum_length
            if minimum_prefix is None
            else min(minimum_prefix, minimum_length)
        )
        bundles = (
            tuple(bundle.reversed() for bundle in reversed(prefix))
            + bundles[cut:]
        )
        bundles = contract_bundles(bundles, case.edges)

    final_pieces = flatten(bundles)
    final_s, final_b = potential_counts(final_pieces, case.edges)
    delta_s = final_s - initial_s
    delta_b = final_b - initial_b
    slack = (
        -SINGLETON_WEIGHT * delta_s
        - BLOCK_WEIGHT * delta_b
        - FLIP_COST * len(cuts)
    )
    return LiftAudit(
        slack,
        delta_s,
        delta_b,
        minimum_prefix if minimum_prefix is not None else 0,
        tuple(physical_cuts),
        True,
    )


def audit_case(
    case: IndependentCase,
    cuts: tuple[int, ...],
) -> tuple[LiftAudit, dict[str, int]]:
    gap_count = sum(token is None for token in case.tokens)
    valid: list[LiftAudit] = []
    invalid_reasons: dict[str, int] = {}
    for nonempty in itertools.product((False, True), repeat=gap_count):
        audit = lift_one(case, cuts, nonempty)
        if audit.valid:
            valid.append(audit)
        else:
            invalid_reasons[audit.reason] = invalid_reasons.get(audit.reason, 0) + 1
    if not valid:
        raise AssertionError("case has no valid empty/nonempty gap realization")
    return min(valid, key=lambda row: row.slack), invalid_reasons


def verify(data_dir: Path) -> dict[str, object]:
    modes = load_case_rows(data_dir / "persistent_9_9i_two_return_modes.tsv")
    fixed = load_path_rows(data_dir / "persistent_9_9i_two_return_fixed_paths.tsv")
    observed_cases = load_case_rows(
        data_dir / "persistent_9_9i_two_return_observed_cases.tsv"
    )
    observed = load_path_rows(
        data_dir / "persistent_9_9i_two_return_observed_paths.tsv"
    )

    rows: list[dict[str, object]] = []
    total_assignments = 0
    total_valid = 0
    invalid: dict[str, int] = {}
    maximum_gaps = 0

    def check(
        case_id: str,
        case: IndependentCase,
        cuts: tuple[int, ...],
        observation: bool,
    ) -> None:
        nonlocal total_assignments, total_valid, maximum_gaps
        gap_count = sum(token is None for token in case.tokens)
        maximum_gaps = max(maximum_gaps, gap_count)
        assignments = 1 << gap_count
        worst, rejected = audit_case(case, cuts)
        rejected_count = sum(rejected.values())
        total_assignments += assignments
        total_valid += assignments - rejected_count
        for reason, count in rejected.items():
            invalid[reason] = invalid.get(reason, 0) + count
        net_micro = (
            worst.slack * SCALE
            - TWO_RETURN_DEBT_MICRO
            - (OBSERVATION_COST_MICRO if observation else 0)
        )
        if net_micro < 0:
            raise AssertionError(
                f"concrete lifting for {case_id} has net margin {net_micro}"
            )
        rows.append(
            {
                "id": case_id,
                "observation": observation,
                "gaps": gap_count,
                "assignments": assignments,
                "valid_assignments": assignments - rejected_count,
                "minimum_slack": worst.slack,
                "minimum_net_micro": net_micro,
                "minimum_prefix_length": worst.minimum_prefix_length,
                "witness_physical_cuts_in_abstract_atoms": list(worst.physical_cuts),
            }
        )

    for case_id, (_depth, cuts) in sorted(fixed.items()):
        check(case_id, modes[case_id][1], cuts, False)
    for case_id, (_depth, cuts) in sorted(observed.items()):
        check(case_id, observed_cases[case_id][1], cuts, True)

    minimum = min(rows, key=lambda row: int(row["minimum_net_micro"]))
    raw_minimum = min(int(row["minimum_slack"]) for row in rows)
    if raw_minimum != EXPECTED_RAW_MINIMUM:
        raise AssertionError(
            f"concrete lifting raw minimum changed: {raw_minimum}"
        )
    if int(minimum["minimum_net_micro"]) != EXPECTED_BATCH_MARGIN_MICRO:
        raise AssertionError(
            "concrete lifting batch minimum changed: "
            f"{minimum['minimum_net_micro']}"
        )
    if len(rows) != 470:
        raise AssertionError(f"continuation count changed: {len(rows)}")

    return {
        "schema": "persistent-9-9i-concrete-lifting-v1",
        "continuations": len(rows),
        "fixed_continuations": len(fixed),
        "observed_continuations": len(observed),
        "maximum_gaps": maximum_gaps,
        "empty_nonempty_assignments": total_assignments,
        "valid_assignments": total_valid,
        "invalid_assignments": invalid,
        "minimum_raw_slack": raw_minimum,
        "minimum_batch_margin_micro": minimum["minimum_net_micro"],
        "minimum_witness": minimum["id"],
        "minimum_prefix_length": min(
            int(row["minimum_prefix_length"]) for row in rows
        ),
        "arbitrary_run_lengths": True,
        "gap_orientations_preserved": True,
        "unknown_spectator_bonds": "omitted-by-final-potential-dominance",
        "scope": (
            "all concrete fillings of every certified continuation mode, "
            "conditional on sound realization of the mode after two returns"
        ),
        "rows": rows,
    }


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--data-dir", type=Path, default=Path("data"))
    parser.add_argument("--json-out", type=Path)
    args = parser.parse_args()
    report = verify(args.data_dir)
    if args.json_out is not None:
        args.json_out.write_text(
            json.dumps(report, indent=2, sort_keys=True) + "\n",
            encoding="utf-8",
        )
    print(
        f"continuations={report['continuations']} "
        f"assignments={report['empty_nonempty_assignments']} "
        f"minimum_raw_slack={report['minimum_raw_slack']} "
        f"minimum_batch_margin_micro={report['minimum_batch_margin_micro']} "
        f"minimum_prefix_length={report['minimum_prefix_length']}"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
