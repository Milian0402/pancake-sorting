#!/usr/bin/env python3
"""Replay one carried accidental merge through the archived macro suffix.

Near-target spectator accounting leaves accidental merges whose immediate
credit does not yet pay the prefix.  Such a merge joins two archive tokens,
possibly across gap markers known to be empty.  Later archived cuts are usable
only while none falls between those bonded token positions.

This audit transports the bond through every later reversal and planned archive
contraction.  A branch either reaches the archived leaf with enough final
credit or identifies the first later cut that would split the carried run.  It
does not yet branch on a second accidental merge along that suffix.
"""

from __future__ import annotations

import argparse
import sys
from collections import Counter
from dataclasses import dataclass
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

from audit_concrete_cut_lifting import reversed_object, split_cut
from audit_spectator_junctions import (
    NEAR_TARGET,
    JunctionBranch,
    iter_junction_branches,
    merged_score,
)
from verify_published_certificate import (
    Case,
    classify_transition,
    parse_certificate,
    read_certificate,
)


@dataclass(frozen=True, slots=True)
class CarriedReplay:
    transition_id: str
    merge_kind: str
    initial_debt: int
    status: str
    split_step: int | None
    split_after_steps: int | None
    final_score: int | None


@dataclass(frozen=True, slots=True)
class CarriedMergeReplayAudit:
    target_carry_branch_count: int
    archive_suffix_safe_count: int
    archive_suffix_paying_count: int
    archive_suffix_failing_count: int
    split_obstruction_count: int
    split_initiating_transition_count: int
    split_signature_count: int
    split_shape_counts: tuple[tuple[str, int], ...]
    split_distance_counts: tuple[tuple[int, int], ...]
    split_signatures: tuple[tuple[str, str, int, int, int], ...]
    nested_accidental_merges_proved: bool
    spectator_stability_proved: bool
    failures: tuple[tuple, ...]

    @property
    def single_merge_replay_census_complete(self) -> bool:
        return (
            not self.failures
            and self.target_carry_branch_count == 15_307
            and self.archive_suffix_safe_count + self.split_obstruction_count
            == self.target_carry_branch_count
            and self.archive_suffix_paying_count + self.archive_suffix_failing_count
            == self.archive_suffix_safe_count
        )

    @property
    def complete(self) -> bool:
        return self.single_merge_replay_census_complete


def state_tokens(state: str) -> list[str]:
    return state.replace("|", " ").split()


def contraction_position(position: int, junction: int) -> int:
    """Map one raw token position through a contraction at b-1,b."""
    if position < junction - 1:
        return position
    if position in (junction - 1, junction):
        return junction - 1
    return position - 1


def target_leaf_score(case: Case) -> int:
    singleton, block, flip_cost = NEAR_TARGET
    return (
        singleton * case.delta_singletons
        + block * case.delta_blocks
        + flip_cost * case.flips
    )


def replay_carried_branch(case: Case, branch: JunctionBranch) -> CarriedReplay:
    if branch.merge_kind is None:
        raise ValueError("carried branch has no merge kind")
    _, raw_step = branch.transition_id.rsplit("@", 1)
    initial_step = int(raw_step)
    prefix, suffix = split_cut(case.states[initial_step - 1])
    junction = len(prefix)
    raw_following = [
        reversed_object(token) for token in reversed(prefix)
    ] + list(suffix)
    archived_following = state_tokens(case.states[initial_step])
    if raw_following != archived_following:
        raise ValueError(
            f"{branch.transition_id} flip-only token projection changed"
        )

    first = junction - 1 - branch.top.token_index
    second = junction + branch.below.token_index
    for step in range(initial_step + 1, case.flips + 1):
        later_prefix, later_suffix = split_cut(case.states[step - 1])
        cut = len(later_prefix)
        if len(later_prefix) + len(later_suffix) != len(
            state_tokens(case.states[step - 1])
        ):
            raise ValueError(f"{case.name}@{step} token census changed")
        if min(first, second) < cut <= max(first, second):
            return CarriedReplay(
                transition_id=branch.transition_id,
                merge_kind=branch.merge_kind,
                initial_debt=branch.target_score_after,
                status="split_obstruction",
                split_step=step,
                split_after_steps=step - initial_step,
                final_score=None,
            )

        first = cut - 1 - first if first < cut else first
        second = cut - 1 - second if second < cut else second
        if classify_transition(case.states[step - 1], case.states[step]) != "flip_only":
            first = contraction_position(first, cut)
            second = contraction_position(second, cut)

    final_score = merged_score(
        target_leaf_score(case),
        branch.merge_kind,
        NEAR_TARGET,
    )
    return CarriedReplay(
        transition_id=branch.transition_id,
        merge_kind=branch.merge_kind,
        initial_debt=branch.target_score_after,
        status=(
            "archive_suffix_pays" if final_score <= 0 else "archive_suffix_fails"
        ),
        split_step=None,
        split_after_steps=None,
        final_score=final_score,
    )


def collect_carried_merge_replay_audit(
    certificate: Path = Path("data/published_18_11_certificate.txt.gz"),
) -> CarriedMergeReplayAudit:
    cases = parse_certificate(read_certificate(certificate).decode())
    by_name = {case.name: case for case in cases}
    statuses: Counter[str] = Counter()
    split_shapes: Counter[str] = Counter()
    split_distances: Counter[int] = Counter()
    split_transitions: set[str] = set()
    split_signatures: set[tuple[str, str, int, int, int]] = set()
    failures: list[tuple] = []

    for branch in iter_junction_branches(certificate):
        if branch.outcome != "accidental_merge" or branch.target_route != "carry_merge":
            continue
        case_name, _ = branch.transition_id.rsplit("@", 1)
        replay = replay_carried_branch(by_name[case_name], branch)
        statuses[replay.status] += 1
        if replay.status != "split_obstruction":
            continue
        assert replay.split_step is not None
        assert replay.split_after_steps is not None
        split_shapes[replay.merge_kind] += 1
        split_distances[replay.split_after_steps] += 1
        split_transitions.add(replay.transition_id)
        split_signatures.add(
            (
                replay.transition_id,
                replay.merge_kind,
                replay.initial_debt,
                replay.split_step,
                replay.split_after_steps,
            )
        )

    safe = statuses["archive_suffix_pays"] + statuses["archive_suffix_fails"]
    return CarriedMergeReplayAudit(
        target_carry_branch_count=sum(statuses.values()),
        archive_suffix_safe_count=safe,
        archive_suffix_paying_count=statuses["archive_suffix_pays"],
        archive_suffix_failing_count=statuses["archive_suffix_fails"],
        split_obstruction_count=statuses["split_obstruction"],
        split_initiating_transition_count=len(split_transitions),
        split_signature_count=len(split_signatures),
        split_shape_counts=tuple(sorted(split_shapes.items())),
        split_distance_counts=tuple(sorted(split_distances.items())),
        split_signatures=tuple(sorted(split_signatures)),
        nested_accidental_merges_proved=False,
        spectator_stability_proved=False,
        failures=tuple(failures),
    )


def render(audit: CarriedMergeReplayAudit, verbose: bool = False) -> None:
    print(f"near-target carried merge branches: {audit.target_carry_branch_count}")
    print(f"archive-suffix boundary-safe branches: {audit.archive_suffix_safe_count}")
    print(f"archive-suffix paying branches: {audit.archive_suffix_paying_count}")
    print(f"archive-suffix failing branches: {audit.archive_suffix_failing_count}")
    print(f"later-cut split obstructions: {audit.split_obstruction_count}")
    print(
        "split initiating transitions: "
        f"{audit.split_initiating_transition_count}"
    )
    print(f"split signatures: {audit.split_signature_count}")
    print(
        "split shapes: "
        + ", ".join(f"{kind}={count}" for kind, count in audit.split_shape_counts)
    )
    print(
        "split distance after merge: "
        + ", ".join(
            f"{distance}={count}"
            for distance, count in audit.split_distance_counts
        )
    )
    print(
        "single-merge replay census complete: "
        f"{str(audit.single_merge_replay_census_complete).lower()}"
    )
    print(
        "nested accidental merges proved: "
        f"{str(audit.nested_accidental_merges_proved).lower()}"
    )
    print(
        "spectator stability proved: "
        f"{str(audit.spectator_stability_proved).lower()}"
    )
    print(f"unresolved replay accounting failures: {len(audit.failures)}")
    if verbose:
        for signature in audit.split_signatures:
            print(f"  SPLIT: {signature}")
        for failure in audit.failures:
            print(f"  UNRESOLVED: {failure}")
    print(f"VERDICT: {'CLEAN' if audit.complete else 'INCOMPLETE'}")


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
    audit = collect_carried_merge_replay_audit(args.certificate)
    render(audit, args.verbose)
    return 0 if audit.complete else 1


if __name__ == "__main__":
    raise SystemExit(main())
