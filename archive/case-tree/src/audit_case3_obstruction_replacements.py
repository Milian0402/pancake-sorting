#!/usr/bin/env python3
"""Prove two-flip replacements for the exact case-3 ratio obstructions.

The nine-root-case quotient isolates two visibly exact P2 self-loops.  Each
source admits the same structural maneuver: reverse through the named ``~T``
run, then reverse one object farther through the following elastic gap.  The
second landing joins ``~T`` to ``S~C``, removing one block in two flips.

The first cut lands beside an elastic gap.  If that gap is empty, its next
named endpoint is not a target neighbor of the landing singleton.  If it is
positive, the landing may create one accidental bond with its first spectator
run.  The second cut contains that whole gap, so it never splits the bond.
Every accidental merge has nonnegative published and near-record credit, and
there is no later cut.  This proves arbitrary-spectator stability for the two
replacement macros.
"""

from __future__ import annotations

import argparse
from dataclasses import asdict, dataclass
from pathlib import Path

from audit_near_record_p2 import CONTROL, TARGET, replay
from verify_published_certificate import parse_certificate, read_certificate


REPLACEMENTS = {
    "3-3a-o": (10, 11),
    "3-3h-j": (8, 9),
}
EXPECTED_FINAL_STATES = {
    "3-3a-o": "_ B _ H~ _ J~ _ ~A I _ ~T~S~C _",
    "3-3h-j": "_ B _ H~ _ J~A I _ ~T~S~C _",
}


@dataclass(frozen=True, slots=True)
class ReplacementProof:
    leaf_name: str
    source_state: str
    cuts: tuple[int, int]
    final_state: str
    delta_blocks: int
    delta_singletons: int
    flips: int
    published_surplus: int
    exposure: int
    near_record_gain: int
    first_junction_gap_branches: tuple[str, ...]
    cut_gap_forced_positive: bool
    first_accidental_merge_survives: bool
    planned_second_merge: str
    extra_merge_target_drops: tuple[int, ...]
    spectator_stable: bool


@dataclass(frozen=True, slots=True)
class Case3ReplacementAudit:
    replacements: tuple[ReplacementProof, ...]
    replacement_count: int
    total_flips: int
    minimum_published_surplus: int
    minimum_near_record_gain: int
    maximum_exposure_to_surplus_ratio: str
    arbitrary_spectators_proved: bool
    failures: tuple[tuple, ...]

    @property
    def complete(self) -> bool:
        return (
            not self.failures
            and self.replacement_count == 2
            and self.total_flips == 4
            and self.minimum_published_surplus == 2
            and self.minimum_near_record_gain == 195
            and self.maximum_exposure_to_surplus_ratio == "5/2"
            and self.arbitrary_spectators_proved
        )


def merge_drop(weights: tuple[int, int, int], kind: str) -> int:
    singleton, block, _flip = weights
    return {
        "SS": 2 * singleton - block,
        "SB": singleton,
        "BB": block,
    }[kind]


def collect_case3_replacement_audit(
    certificate: Path = Path("data/published_18_11_certificate.txt.gz"),
) -> Case3ReplacementAudit:
    cases = {
        case.name: case
        for case in parse_certificate(read_certificate(certificate).decode("ascii"))
    }
    proofs: list[ReplacementProof] = []
    failures: list[tuple, ...] = []
    extra_target_drops = tuple(merge_drop(TARGET, kind) for kind in ("SS", "SB", "BB"))
    extra_control_drops = tuple(merge_drop(CONTROL, kind) for kind in ("SS", "SB", "BB"))
    if min(extra_target_drops) <= 0 or min(extra_control_drops) <= 0:
        failures.append(("merge score dominance", extra_target_drops, extra_control_drops))

    for leaf_name, cuts in REPLACEMENTS.items():
        case = cases[leaf_name]
        result = replay(case.states[0], cuts, TARGET)
        control = replay(case.states[0], cuts, CONTROL)
        final_state = " ".join(result.final_state)
        if final_state != EXPECTED_FINAL_STATES[leaf_name]:
            failures.append((leaf_name, "final state", final_state))
        if (result.delta_blocks, result.delta_singletons, result.flips) != (-1, 0, 2):
            failures.append((leaf_name, "target vector", asdict(result)))
        if control.gain != 2:
            failures.append((leaf_name, "published surplus", control.gain))

        # The first cut is followed by an elastic gap.  The second cut is one
        # symbolic object farther, so it contains the entire gap and any bond
        # made at its upper boundary.  No third cut can split that bond.
        objects = tuple(case.states[0].replace("|", " ").split())
        first_boundary_is_gap = objects[cuts[0]] == "_"
        gap_forced_positive = (
            first_boundary_is_gap
            and objects[cuts[0] - 1].endswith("T")
            and objects[cuts[0] + 1].startswith("S")
        )
        carried_merge_survives = gap_forced_positive and cuts[1] == cuts[0] + 1
        spectator_stable = (
            carried_merge_survives
            and min(extra_target_drops) > 0
            and min(extra_control_drops) > 0
        )
        if not spectator_stable:
            failures.append((leaf_name, "spectator stability"))
        proofs.append(
            ReplacementProof(
                leaf_name=leaf_name,
                source_state=case.states[0],
                cuts=cuts,
                final_state=final_state,
                delta_blocks=result.delta_blocks,
                delta_singletons=result.delta_singletons,
                flips=result.flips,
                published_surplus=control.gain,
                exposure=-result.delta_singletons - 5 * result.delta_blocks,
                near_record_gain=result.gain,
                first_junction_gap_branches=(
                    "positive_nonmerge",
                    "positive_singleton_merge",
                    "positive_block_merge",
                ),
                cut_gap_forced_positive=gap_forced_positive,
                first_accidental_merge_survives=carried_merge_survives,
                planned_second_merge="~T joins S~C",
                extra_merge_target_drops=extra_target_drops,
                spectator_stable=spectator_stable,
            )
        )

    ratios = [
        (proof.exposure, proof.published_surplus) for proof in proofs
    ]
    maximum_ratio = max(ratios, default=(0, 1))
    return Case3ReplacementAudit(
        replacements=tuple(proofs),
        replacement_count=len(proofs),
        total_flips=sum(proof.flips for proof in proofs),
        minimum_published_surplus=min(
            (proof.published_surplus for proof in proofs), default=0
        ),
        minimum_near_record_gain=min(
            (proof.near_record_gain for proof in proofs), default=0
        ),
        maximum_exposure_to_surplus_ratio=f"{maximum_ratio[0]}/{maximum_ratio[1]}",
        arbitrary_spectators_proved=all(proof.spectator_stable for proof in proofs),
        failures=tuple(failures),
    )


def render(audit: Case3ReplacementAudit, verbose: bool = False) -> None:
    print(f"exact case-3 obstruction leaves: {audit.replacement_count}")
    for proof in audit.replacements:
        print(
            f"{proof.leaf_name}: cuts={','.join(map(str, proof.cuts))}; "
            f"vector=({proof.delta_blocks},{proof.delta_singletons},{proof.flips}); "
            f"L={proof.published_surplus}; R={proof.exposure}; "
            f"target_gain={proof.near_record_gain}; spectator_stable="
            f"{str(proof.spectator_stable).lower()}"
        )
    print(f"minimum published surplus: {audit.minimum_published_surplus}")
    print(f"minimum near-record gain: {audit.minimum_near_record_gain}")
    print(
        "maximum exposure/surplus ratio: "
        f"{audit.maximum_exposure_to_surplus_ratio}"
    )
    print(
        "arbitrary spectators proved: "
        f"{str(audit.arbitrary_spectators_proved).lower()}"
    )
    print(f"unresolved replacement obligations: {len(audit.failures)}")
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
    audit = collect_case3_replacement_audit(args.certificate)
    render(audit, args.verbose)
    return 0 if audit.complete else 1


if __name__ == "__main__":
    raise SystemExit(main())
