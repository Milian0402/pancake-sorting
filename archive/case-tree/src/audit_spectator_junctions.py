#!/usr/bin/env python3
"""Enumerate hidden-endpoint outcomes at every archived macro junction.

The concrete cut audit isolates transitions whose new junction touches an
elastic gap or an anonymous block endpoint.  For each such transition this
module expands every leading gap as empty or positive, splits a positive gap's
exposed run into singleton/block shape, and branches unknown labels into
nonmerge/accidental-merge outcomes.

No-merge and no-junction outcomes follow the archived transition.  An
accidental merge may stop and redispatch as soon as its potential credit pays
the whole macro prefix.  Unpaid merges are retained as explicit carry
obligations.  This closes the endpoint and accounting census, not the replay of
those carried merged runs through later flips.
"""

from __future__ import annotations

import argparse
import sys
from collections import Counter
from dataclasses import dataclass, replace
from pathlib import Path
from typing import Iterator

sys.path.insert(0, str(Path(__file__).resolve().parent))

from audit_concrete_cut_lifting import endpoint_kind, split_cut
from verify_published_certificate import (
    classify_transition,
    object_counts,
    parse_certificate,
    read_certificate,
)


PUBLISHED = (18, 24, 11)
NEAR_TARGET = (1_799, 2_395, 1_100)


@dataclass(frozen=True, slots=True)
class EndpointChoice:
    choice_id: str
    token_index: int
    source_kind: str
    shape: str
    label: str | None


@dataclass(frozen=True, slots=True)
class JunctionBranch:
    transition_id: str
    top: EndpointChoice
    below: EndpointChoice
    outcome: str
    merge_kind: str | None
    published_score_after: int
    target_score_after: int
    published_route: str
    target_route: str


@dataclass(frozen=True, slots=True)
class SpectatorJunctionAudit:
    sensitive_transition_count: int
    endpoint_pair_count: int
    branch_count: int
    no_junction_count: int
    no_merge_count: int
    accidental_merge_count: int
    forced_merge_count: int
    optional_merge_count: int
    merge_shape_counts: tuple[tuple[str, int], ...]
    published_immediate_redispatch_count: int
    published_carry_count: int
    published_maximum_carry_debt: int
    target_immediate_redispatch_count: int
    target_carry_count: int
    target_maximum_carry_debt: int
    target_carry_transition_ids: tuple[str, ...]
    target_carry_signatures: tuple[tuple[str, str, int], ...]
    spectator_stability_proved: bool
    failures: tuple[tuple, ...]

    @property
    def accounting_complete(self) -> bool:
        return (
            not self.failures
            and self.sensitive_transition_count == 4_698
            and self.endpoint_pair_count == 35_702
            and self.branch_count
            == self.no_junction_count
            + self.no_merge_count
            + self.accidental_merge_count
            and self.accidental_merge_count
            == self.forced_merge_count + self.optional_merge_count
            and self.published_immediate_redispatch_count
            + self.published_carry_count
            == self.accidental_merge_count
            and self.target_immediate_redispatch_count
            + self.target_carry_count
            == self.accidental_merge_count
        )

    @property
    def complete(self) -> bool:
        return self.accounting_complete


def explicit_shape(token: str) -> str:
    return "S" if len(token) == 1 and token.isupper() else "B"


def endpoint_choices(tokens: tuple[str, ...]) -> tuple[EndpointChoice, ...]:
    """All first physical endpoints after empty/positive gap decisions."""
    choices: list[EndpointChoice] = []
    for index, token in enumerate(tokens):
        if token == "_":
            for shape in ("S", "B"):
                choices.append(
                    EndpointChoice(
                        choice_id=f"gap-{index}-{shape}",
                        token_index=index,
                        source_kind="positive_gap",
                        shape=shape,
                        label=None,
                    )
                )
            continue
        label = token[0] if token[0].isupper() else None
        shape = explicit_shape(token)
        choices.append(
            EndpointChoice(
                choice_id=f"object-{index}-{shape}-{label or 'anonymous'}",
                token_index=index,
                source_kind="explicit_object",
                shape=shape,
                label=label,
            )
        )
        return tuple(choices)
    choices.append(
        EndpointChoice(
            choice_id="no-endpoint",
            token_index=len(tokens),
            source_kind="empty_suffix",
            shape="N",
            label=None,
        )
    )
    return tuple(choices)


def potential_score(
    delta_singletons: int,
    delta_blocks: int,
    flips: int,
    weights: tuple[int, int, int],
) -> int:
    singleton, block, flip_cost = weights
    return (
        singleton * delta_singletons
        + block * delta_blocks
        + flip_cost * flips
    )


def merge_delta(kind: str) -> tuple[int, int]:
    if kind == "SS":
        return -2, 1
    if kind == "BS":
        return -1, 0
    if kind == "BB":
        return 0, -1
    raise ValueError(f"unknown merge kind {kind}")


def merged_score(score: int, kind: str, weights: tuple[int, int, int]) -> int:
    delta_s, delta_b = merge_delta(kind)
    singleton, block, _ = weights
    return score + singleton * delta_s + block * delta_b


def iter_junction_branches(
    certificate: Path = Path("data/published_18_11_certificate.txt.gz"),
) -> Iterator[JunctionBranch]:
    cases = parse_certificate(read_certificate(certificate).decode())
    for case in cases:
        initial_s, initial_b, _ = object_counts(case.states[0])
        for step, (current, following) in enumerate(
            zip(case.states, case.states[1:]),
            1,
        ):
            prefix, suffix = split_cut(current)
            if (
                endpoint_kind(prefix[0]) == "named"
                and endpoint_kind(suffix[0]) == "named"
            ):
                continue
            if classify_transition(current, following) != "flip_only":
                raise ValueError(
                    f"{case.name}@{step} sensitive junction already contracts"
                )

            following_s, following_b, _ = object_counts(following)
            delta_s = following_s - initial_s
            delta_b = following_b - initial_b
            published_before = potential_score(
                delta_s,
                delta_b,
                step,
                PUBLISHED,
            )
            target_before = potential_score(
                delta_s,
                delta_b,
                step,
                NEAR_TARGET,
            )
            transition_id = f"{case.name}@{step}"

            for top in endpoint_choices(prefix):
                if top.source_kind == "empty_suffix":
                    raise ValueError(f"{transition_id} has no physical top endpoint")
                for below in endpoint_choices(suffix):
                    if below.source_kind == "empty_suffix":
                        yield JunctionBranch(
                            transition_id=transition_id,
                            top=top,
                            below=below,
                            outcome="no_junction",
                            merge_kind=None,
                            published_score_after=published_before,
                            target_score_after=target_before,
                            published_route="archive_continue",
                            target_route="archive_continue",
                        )
                        continue

                    labels_known = top.label is not None and below.label is not None
                    labels_merge = bool(
                        labels_known
                        and abs(ord(top.label) - ord(below.label)) == 1
                    )
                    outcomes = (
                        ("accidental_merge",)
                        if labels_merge
                        else (
                            ("no_merge",)
                            if labels_known
                            else ("no_merge", "accidental_merge")
                        )
                    )
                    for outcome in outcomes:
                        if outcome == "no_merge":
                            yield JunctionBranch(
                                transition_id=transition_id,
                                top=top,
                                below=below,
                                outcome=outcome,
                                merge_kind=None,
                                published_score_after=published_before,
                                target_score_after=target_before,
                                published_route="archive_continue",
                                target_route="archive_continue",
                            )
                            continue

                        kind = "".join(sorted((top.shape, below.shape)))
                        published_after = merged_score(
                            published_before,
                            kind,
                            PUBLISHED,
                        )
                        target_after = merged_score(
                            target_before,
                            kind,
                            NEAR_TARGET,
                        )
                        yield JunctionBranch(
                            transition_id=transition_id,
                            top=top,
                            below=below,
                            outcome=outcome,
                            merge_kind=kind,
                            published_score_after=published_after,
                            target_score_after=target_after,
                            published_route=(
                                "immediate_redispatch"
                                if published_after <= 0
                                else "carry_merge"
                            ),
                            target_route=(
                                "immediate_redispatch"
                                if target_after <= 0
                                else "carry_merge"
                            ),
                        )


def collect_spectator_junction_audit(
    certificate: Path = Path("data/published_18_11_certificate.txt.gz"),
) -> SpectatorJunctionAudit:
    outcomes: Counter[str] = Counter()
    shapes: Counter[str] = Counter()
    published_routes: Counter[str] = Counter()
    target_routes: Counter[str] = Counter()
    sensitive_transitions: set[str] = set()
    endpoint_pairs: set[tuple[str, str, str]] = set()
    target_carry_transitions: set[str] = set()
    target_carry_signatures: set[tuple[str, str, int]] = set()
    published_maximum_debt = target_maximum_debt = 0
    forced_merges = optional_merges = 0
    failures: list[tuple] = []

    for branch in iter_junction_branches(certificate):
        sensitive_transitions.add(branch.transition_id)
        endpoint_pairs.add(
            (branch.transition_id, branch.top.choice_id, branch.below.choice_id)
        )
        outcomes[branch.outcome] += 1
        if branch.outcome != "accidental_merge":
            continue
        assert branch.merge_kind is not None
        shapes[branch.merge_kind] += 1
        labels_known = branch.top.label is not None and branch.below.label is not None
        if labels_known:
            forced_merges += 1
        else:
            optional_merges += 1
        published_routes[branch.published_route] += 1
        target_routes[branch.target_route] += 1
        if branch.published_route == "carry_merge":
            published_maximum_debt = max(
                published_maximum_debt,
                branch.published_score_after,
            )
        if branch.target_route == "carry_merge":
            target_maximum_debt = max(
                target_maximum_debt,
                branch.target_score_after,
            )
            target_carry_transitions.add(branch.transition_id)
            target_carry_signatures.add(
                (
                    branch.transition_id,
                    branch.merge_kind,
                    branch.target_score_after,
                )
            )

    result = SpectatorJunctionAudit(
        sensitive_transition_count=len(sensitive_transitions),
        endpoint_pair_count=len(endpoint_pairs),
        branch_count=sum(outcomes.values()),
        no_junction_count=outcomes["no_junction"],
        no_merge_count=outcomes["no_merge"],
        accidental_merge_count=outcomes["accidental_merge"],
        forced_merge_count=forced_merges,
        optional_merge_count=optional_merges,
        merge_shape_counts=tuple(sorted(shapes.items())),
        published_immediate_redispatch_count=published_routes[
            "immediate_redispatch"
        ],
        published_carry_count=published_routes["carry_merge"],
        published_maximum_carry_debt=published_maximum_debt,
        target_immediate_redispatch_count=target_routes[
            "immediate_redispatch"
        ],
        target_carry_count=target_routes["carry_merge"],
        target_maximum_carry_debt=target_maximum_debt,
        target_carry_transition_ids=tuple(sorted(target_carry_transitions)),
        target_carry_signatures=tuple(sorted(target_carry_signatures)),
        spectator_stability_proved=False,
        failures=tuple(failures),
    )
    if not result.accounting_complete:
        failures.append(("accounting identities failed",))
        result = replace(result, failures=tuple(failures))
    return result


def render(audit: SpectatorJunctionAudit, verbose: bool = False) -> None:
    print(f"spectator-sensitive transitions: {audit.sensitive_transition_count}")
    print(f"endpoint-shape pairs: {audit.endpoint_pair_count}")
    print(f"concrete junction branches: {audit.branch_count}")
    print(f"no-junction branches: {audit.no_junction_count}")
    print(f"nonmerge branches: {audit.no_merge_count}")
    print(f"accidental-merge branches: {audit.accidental_merge_count}")
    print(f"forced named merges: {audit.forced_merge_count}")
    print(f"optional hidden-endpoint merges: {audit.optional_merge_count}")
    print(
        "merge shapes: "
        + ", ".join(f"{kind}={count}" for kind, count in audit.merge_shape_counts)
    )
    print(
        "published 18/11 merge routes: "
        f"immediate={audit.published_immediate_redispatch_count}, "
        f"carry={audit.published_carry_count}, "
        f"max-debt={audit.published_maximum_carry_debt}/11"
    )
    print(
        "near-target merge routes: "
        f"immediate={audit.target_immediate_redispatch_count}, "
        f"carry={audit.target_carry_count}, "
        f"max-debt={audit.target_maximum_carry_debt}/1100"
    )
    print(
        "near-target carry transitions: "
        f"{len(audit.target_carry_transition_ids)}"
    )
    print(
        "near-target carry signatures: "
        f"{len(audit.target_carry_signatures)}"
    )
    print(
        "spectator junction accounting complete: "
        f"{str(audit.accounting_complete).lower()}"
    )
    print(
        "spectator stability proved: "
        f"{str(audit.spectator_stability_proved).lower()}"
    )
    print(f"unresolved accounting obligations: {len(audit.failures)}")
    if verbose:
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
    audit = collect_spectator_junction_audit(args.certificate)
    render(audit, args.verbose)
    return 0 if audit.complete else 1


if __name__ == "__main__":
    raise SystemExit(main())
