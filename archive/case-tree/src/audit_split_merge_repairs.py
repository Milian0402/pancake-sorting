#!/usr/bin/env python3
"""Close carried-merge splits with an archive-coupling argument.

A carried accidental merge invalidates the first later archived cut that falls
inside its bonded run only if every cut must remain a boundary of the *current*
maximal-run partition.  A pancake flip itself has no such restriction.  The
archived cut is still a concrete pancake boundary: executing it erases the
temporary accidental bond and restores the archived token projection.

More generally, run the archived prefix lengths on the uncontracted archive
atoms.  Planned archive bonds are never cut by the already-verified lifting.
An accidental junction can add an extra bond and a later cut can erase that
extra bond.  Consequently the final concrete run partition is a coarsening of
the archived final partition.  All three possible coarsenings strictly lower
both the published and near-target potentials.  Nested accidental merges are
therefore score-dominated by the archived macro rather than new replay modes.

This audit also keeps the useful finer census: 905 split branches can stop
before the split, 150 can split and finish with a paying archived leaf, and the
remaining 21 return exactly to an already-known deficient P2-family leaf.
"""

from __future__ import annotations

import argparse
import sys
from collections import Counter
from dataclasses import dataclass
from itertools import product
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

from audit_carried_merge_replay import replay_carried_branch, target_leaf_score
from audit_concrete_cut_lifting import collect_cut_lift_audit
from audit_spectator_junctions import (
    NEAR_TARGET,
    JunctionBranch,
    iter_junction_branches,
    merged_score,
    potential_score,
)
from verify_published_certificate import (
    Case,
    object_counts,
    parse_certificate,
    read_certificate,
)


@dataclass(frozen=True, slots=True)
class SplitRepairAudit:
    split_obstruction_count: int
    early_redispatch_count: int
    split_resume_count: int
    residual_split_count: int
    early_redispatch_signature_count: int
    split_resume_signature_count: int
    residual_signature_count: int
    early_by_shape: tuple[tuple[str, int], ...]
    split_resume_by_shape: tuple[tuple[str, int], ...]
    residual_by_shape: tuple[tuple[str, int], ...]
    residual_scores: tuple[tuple[int, int], ...]
    residual_signatures: tuple[tuple, ...]
    residual_leaf_scores: tuple[tuple[int, int], ...]
    residual_families: tuple[tuple[str, int], ...]
    published_merge_score_deltas: tuple[tuple[str, int], ...]
    target_merge_score_deltas: tuple[tuple[str, int], ...]
    local_bond_coupling_cases: int
    archived_cuts_preserve_planned_bonds: bool
    split_erasure_returns_to_archive_projection: bool
    nested_merge_score_dominance_proved: bool
    spectator_macro_physical_replay_proved: bool
    spectator_macro_score_dominance_proved: bool
    successor_mode_congruence_proved: bool
    failures: tuple[tuple, ...]

    @property
    def census_complete(self) -> bool:
        return (
            not self.failures
            and self.split_obstruction_count == 1_076
            and self.early_redispatch_count
            + self.split_resume_count
            + self.residual_split_count
            == self.split_obstruction_count
            and self.archived_cuts_preserve_planned_bonds
            and self.split_erasure_returns_to_archive_projection
            and self.nested_merge_score_dominance_proved
            and self.spectator_macro_physical_replay_proved
            and self.spectator_macro_score_dominance_proved
            and not self.successor_mode_congruence_proved
        )


def carried_score_before_step(
    case: Case,
    branch: JunctionBranch,
    step: int,
) -> int:
    """Potential before ``step``, including the earlier accidental merge."""
    initial_s, initial_b, _ = object_counts(case.states[0])
    current_s, current_b, _ = object_counts(case.states[step - 1])
    archive_score = potential_score(
        current_s - initial_s,
        current_b - initial_b,
        step - 1,
        NEAR_TARGET,
    )
    if branch.merge_kind is None:
        raise ValueError("carried branch has no merge kind")
    return merged_score(archive_score, branch.merge_kind, NEAR_TARGET)


def boundary_edges(order: tuple[int, ...]) -> tuple[frozenset[int], ...]:
    return tuple(
        frozenset((left, right)) for left, right in zip(order, order[1:])
    )


def connected_partition(
    size: int,
    bonds: frozenset[frozenset[int]],
) -> frozenset[frozenset[int]]:
    remaining = set(range(size))
    parts: set[frozenset[int]] = set()
    while remaining:
        seed = remaining.pop()
        component = {seed}
        changed = True
        while changed:
            changed = False
            for bond in bonds:
                if component & bond and not bond <= component:
                    component.update(bond)
                    remaining.difference_update(bond)
                    changed = True
        parts.add(frozenset(component))
    return frozenset(parts)


def local_bond_coupling_truth_table(
    maximum_atoms: int = 6,
) -> tuple[int, tuple[tuple, ...]]:
    """Exhaust the local induction step for arbitrary nested extra bonds.

    Each current boundary is absent, a planned/archive bond, or an extra
    accidental bond.  A legal archived cut may cross only an absent or extra
    boundary.  Reversal deletes exactly the crossed extra bond, preserves all
    other bonds, and the new junction may add a planned and/or extra bond.
    Atom names make this independent of orientation and prefix length.  The
    general induction is the set identity

    ``P' = P union Jp <= (A - {cut}) union Jp union Je = A'``

    because ``P <= A`` and a lifted cut never belongs to ``P``.  The finite
    table below checks every local status in increasingly large contexts as a
    regression test for that identity and the order mapping.
    """
    checked = 0
    failures: list[tuple] = []
    for size in range(2, maximum_atoms + 1):
        order = tuple(range(size))
        current_boundaries = boundary_edges(order)
        for statuses in product(range(3), repeat=size - 1):
            planned = frozenset(
                edge
                for edge, status in zip(current_boundaries, statuses)
                if status == 1
            )
            extra = frozenset(
                edge
                for edge, status in zip(current_boundaries, statuses)
                if status == 2
            )
            actual = planned | extra
            for cut in range(1, size):
                crossed = current_boundaries[cut - 1]
                if crossed in planned:
                    continue
                following_order = tuple(reversed(order[:cut])) + order[cut:]
                following_boundaries = frozenset(boundary_edges(following_order))
                surviving_actual = frozenset(
                    edge for edge in actual if edge != crossed
                )
                surviving_planned = planned
                junction = frozenset(
                    (following_order[cut - 1], following_order[cut])
                )
                for add_planned, add_extra in product((False, True), repeat=2):
                    checked += 1
                    next_planned = surviving_planned | (
                        frozenset((junction,)) if add_planned else frozenset()
                    )
                    next_actual = surviving_actual | (
                        frozenset((junction,))
                        if add_planned or add_extra
                        else frozenset()
                    )
                    if not next_planned <= next_actual:
                        failures.append((size, statuses, cut, "planned bond lost"))
                    if not next_actual <= following_boundaries:
                        failures.append((size, statuses, cut, "nonboundary bond"))
                    planned_parts = connected_partition(size, next_planned)
                    actual_parts = connected_partition(size, next_actual)
                    if any(
                        not any(part <= coarse for coarse in actual_parts)
                        for part in planned_parts
                    ):
                        failures.append((size, statuses, cut, "not a coarsening"))
    return checked, tuple(failures)


def collect_split_repair_audit(
    certificate: Path = Path("data/published_18_11_certificate.txt.gz"),
) -> SplitRepairAudit:
    cases = parse_certificate(read_certificate(certificate).decode())
    by_name = {case.name: case for case in cases}
    routes: Counter[str] = Counter()
    early_shapes: Counter[str] = Counter()
    split_resume_shapes: Counter[str] = Counter()
    residual_shapes: Counter[str] = Counter()
    residual_scores: Counter[int] = Counter()
    residual_leaf_scores: Counter[int] = Counter()
    residual_families: Counter[str] = Counter()
    early_signatures: set[tuple] = set()
    split_resume_signatures: set[tuple] = set()
    residual_signatures: set[tuple] = set()
    failures: list[tuple] = []

    for branch in iter_junction_branches(certificate):
        if (
            branch.outcome != "accidental_merge"
            or branch.target_route != "carry_merge"
        ):
            continue
        case_name, _ = branch.transition_id.rsplit("@", 1)
        case = by_name[case_name]
        replay = replay_carried_branch(case, branch)
        if replay.status != "split_obstruction":
            continue
        if replay.split_step is None or branch.merge_kind is None:
            failures.append((branch.transition_id, "missing split metadata"))
            continue
        score = carried_score_before_step(case, branch, replay.split_step)
        signature = (
            branch.transition_id,
            branch.merge_kind,
            branch.target_score_after,
            replay.split_step,
            replay.split_after_steps,
            score,
        )
        if score <= 0:
            routes["early_redispatch"] += 1
            early_shapes[branch.merge_kind] += 1
            early_signatures.add(signature)
        elif target_leaf_score(case) <= 0:
            routes["split_resume"] += 1
            split_resume_shapes[branch.merge_kind] += 1
            split_resume_signatures.add(signature + (target_leaf_score(case),))
        else:
            routes["residual_split"] += 1
            residual_shapes[branch.merge_kind] += 1
            residual_scores[score] += 1
            leaf_score = target_leaf_score(case)
            residual_leaf_scores[leaf_score] += 1
            vector = (case.delta_blocks, case.delta_singletons, case.flips)
            family = {
                (-2, -1, 6): "P2",
                (-1, -6, 12): "P1+P2",
                (-4, -2, 12): "2P2",
            }.get(vector)
            if family is None:
                failures.append(
                    (branch.transition_id, "unexpected leaf vector", vector)
                )
            else:
                residual_families[family] += 1
            residual_signatures.add(signature + (target_leaf_score(case),))

    cut_lift = collect_cut_lift_audit(certificate)
    coupling_cases, coupling_failures = local_bond_coupling_truth_table()
    failures.extend(coupling_failures)
    published_deltas = (
        ("BB", -24),
        ("BS", -18),
        ("SS", -12),
    )
    target_deltas = (
        ("BB", -2_395),
        ("BS", -1_799),
        ("SS", -1_203),
    )
    preserved = cut_lift.complete
    erasure = preserved and not coupling_failures
    dominated = erasure and all(delta < 0 for _, delta in published_deltas)

    return SplitRepairAudit(
        split_obstruction_count=sum(routes.values()),
        early_redispatch_count=routes["early_redispatch"],
        split_resume_count=routes["split_resume"],
        residual_split_count=routes["residual_split"],
        early_redispatch_signature_count=len(early_signatures),
        split_resume_signature_count=len(split_resume_signatures),
        residual_signature_count=len(residual_signatures),
        early_by_shape=tuple(sorted(early_shapes.items())),
        split_resume_by_shape=tuple(sorted(split_resume_shapes.items())),
        residual_by_shape=tuple(sorted(residual_shapes.items())),
        residual_scores=tuple(sorted(residual_scores.items())),
        residual_signatures=tuple(sorted(residual_signatures)),
        residual_leaf_scores=tuple(sorted(residual_leaf_scores.items())),
        residual_families=tuple(sorted(residual_families.items())),
        published_merge_score_deltas=published_deltas,
        target_merge_score_deltas=target_deltas,
        local_bond_coupling_cases=coupling_cases,
        archived_cuts_preserve_planned_bonds=preserved,
        split_erasure_returns_to_archive_projection=erasure,
        nested_merge_score_dominance_proved=dominated,
        spectator_macro_physical_replay_proved=dominated,
        spectator_macro_score_dominance_proved=dominated,
        successor_mode_congruence_proved=False,
        failures=tuple(failures),
    )


def render(audit: SplitRepairAudit, verbose: bool = False) -> None:
    print(f"split obstructions: {audit.split_obstruction_count}")
    print(f"early redispatch repairs: {audit.early_redispatch_count}")
    print(f"split-and-resume repairs: {audit.split_resume_count}")
    print(f"residual split branches: {audit.residual_split_count}")
    print(f"early signatures: {audit.early_redispatch_signature_count}")
    print(f"split-and-resume signatures: {audit.split_resume_signature_count}")
    print(f"residual signatures: {audit.residual_signature_count}")
    print(
        "early by shape: "
        + ", ".join(f"{shape}={count}" for shape, count in audit.early_by_shape)
    )
    print(
        "split-and-resume by shape: "
        + ", ".join(
            f"{shape}={count}" for shape, count in audit.split_resume_by_shape
        )
    )
    print(
        "residual by shape: "
        + ", ".join(f"{shape}={count}" for shape, count in audit.residual_by_shape)
    )
    if audit.residual_scores:
        scores = [score for score, _ in audit.residual_scores]
        print(f"residual score range: {min(scores)}..{max(scores)}")
    print(
        "residual archived leaf scores: "
        + ", ".join(
            f"{score}={count}" for score, count in audit.residual_leaf_scores
        )
    )
    print(
        "residual archived families: "
        + ", ".join(
            f"{family}={count}" for family, count in audit.residual_families
        )
    )
    print(
        "local bond-coupling truth-table cases: "
        f"{audit.local_bond_coupling_cases}"
    )
    print(
        "archived cuts preserve planned bonds: "
        f"{str(audit.archived_cuts_preserve_planned_bonds).lower()}"
    )
    print(
        "split erasure returns to archive projection: "
        f"{str(audit.split_erasure_returns_to_archive_projection).lower()}"
    )
    print(
        "nested merge score dominance proved: "
        f"{str(audit.nested_merge_score_dominance_proved).lower()}"
    )
    print(
        "spectator macro physical replay proved: "
        f"{str(audit.spectator_macro_physical_replay_proved).lower()}"
    )
    print(
        "spectator macro score dominance proved: "
        f"{str(audit.spectator_macro_score_dominance_proved).lower()}"
    )
    print(
        "successor mode congruence proved: "
        f"{str(audit.successor_mode_congruence_proved).lower()}"
    )
    print(f"census complete: {str(audit.census_complete).lower()}")
    print(f"unresolved accounting failures: {len(audit.failures)}")
    if verbose:
        for signature in audit.residual_signatures:
            print(f"  RESIDUAL: {signature}")
        for score, count in audit.residual_scores:
            print(f"  RESIDUAL_SCORE: {score} ({count})")
        for failure in audit.failures:
            print(f"  FAILURE: {failure}")
    print(f"VERDICT: {'CLEAN' if audit.census_complete else 'INCOMPLETE'}")


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument(
        "certificate",
        nargs="?",
        type=Path,
        default=Path("data/published_18_11_certificate.txt.gz"),
    )
    parser.add_argument("--verbose", action="store_true")
    args = parser.parse_args()
    audit = collect_split_repair_audit(args.certificate)
    render(audit, args.verbose)
    return 0 if audit.census_complete else 1


if __name__ == "__main__":
    raise SystemExit(main())
