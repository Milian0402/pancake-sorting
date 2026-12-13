#!/usr/bin/env python3
"""Extract every tight splice from the published 18/11 tree.

The 18/11 coefficient is pinned by the zero-slack vectors

    P1 = (Delta B, Delta S, flips) = ( 1, -5, 6)
    P2 = (Delta B, Delta S, flips) = (-2, -1, 6).

The archive also contains six twelve-flip tight macros with vectors P1+P2 and
2P2.  This tool expands every primitive transition in all 558 tight leaves and
records the exact boundary states and prefix/suffix vectors at each splice. A
new option can then replace a prefix or suffix without losing the verified
fallback accounting.

The output is discovery infrastructure, not a proof that an arbitrary splice is
physically available. Any replacement still needs a sound symbolic embedding,
complete adversarial outcomes and a terminating outer controller.
"""
from __future__ import annotations

import argparse
import csv
import json
from collections import Counter, defaultdict
from dataclasses import asdict, dataclass
from pathlib import Path
from typing import Any

from compile_published_controller import compile_controller

P1 = (1, -5, 6)
P2 = (-2, -1, 6)
P1_P2 = (-1, -6, 12)
TWO_P2 = (-4, -2, 12)
FAMILIES = {
    "P1": P1,
    "P2": P2,
    "P1+P2": P1_P2,
    "2P2": TWO_P2,
}


@dataclass(frozen=True, slots=True)
class SpliceRow:
    family: str
    leaf_id: str
    leaf_name: str
    step: int
    transition_id: str
    transition_class: str
    source_boundary_id: str
    target_boundary_id: str
    source_state: str
    target_state: str
    continuation_kind: str
    continuation_transition_id: str | None
    successor_controller_id: str | None
    prefix_delta_blocks: int
    prefix_delta_singletons: int
    prefix_flips: int
    prefix_score_numerator: int
    suffix_delta_blocks: int
    suffix_delta_singletons: int
    suffix_flips: int
    suffix_score_numerator: int
    prefix_debt_numerator: int
    suffix_debt_numerator: int
    replacement_suffix_strict_target: int
    replacement_prefix_strict_target: int


def vector_of(leaf: dict[str, Any]) -> tuple[int, int, int]:
    return (
        int(leaf["delta_blocks"]),
        int(leaf["delta_singletons"]),
        int(leaf["flips"]),
    )


def family_of(leaf: dict[str, Any]) -> str | None:
    vector = vector_of(leaf)
    for family, expected in FAMILIES.items():
        if vector == expected:
            return family
    return None


def extract_splices(bundle: dict[str, Any]) -> tuple[SpliceRow, ...]:
    leaves = {leaf["node_id"]: leaf for leaf in bundle["leaves"]}
    rows: list[SpliceRow] = []

    for transition in bundle["transitions"]:
        leaf = leaves[transition["leaf_id"]]
        family = family_of(leaf)
        if family is None:
            continue
        if leaf["score_numerator"] != 0:
            raise ValueError(f"{family} leaf {leaf['node_id']} is not zero-slack")

        prefix_b = int(transition["cumulative_delta_blocks"])
        prefix_s = int(transition["cumulative_delta_singletons"])
        prefix_f = int(transition["step"])
        prefix_score = int(transition["cumulative_score_numerator"])

        suffix_b = int(leaf["delta_blocks"]) - prefix_b
        suffix_s = int(leaf["delta_singletons"]) - prefix_s
        suffix_f = int(leaf["flips"]) - prefix_f
        suffix_score = int(leaf["score_numerator"]) - prefix_score

        recomputed_suffix_score = 24 * suffix_b + 18 * suffix_s + 11 * suffix_f
        if recomputed_suffix_score != suffix_score:
            raise ValueError(
                f"{transition['transition_id']}: suffix score does not telescope"
            )

        rows.append(
            SpliceRow(
                family=family,
                leaf_id=leaf["node_id"],
                leaf_name=leaf["name"],
                step=prefix_f,
                transition_id=transition["transition_id"],
                transition_class=transition["transition_class"],
                source_boundary_id=f"{transition['transition_id']}:before",
                target_boundary_id=f"{transition['transition_id']}:after",
                source_state=transition["source_state"],
                target_state=transition["target_state"],
                continuation_kind=(
                    "verified_leaf_suffix"
                    if prefix_f < int(leaf["flips"])
                    else "unresolved_outer_dispatch"
                ),
                continuation_transition_id=(
                    f"{leaf['node_id']}@{prefix_f + 1}"
                    if prefix_f < int(leaf["flips"])
                    else None
                ),
                successor_controller_id=None,
                prefix_delta_blocks=prefix_b,
                prefix_delta_singletons=prefix_s,
                prefix_flips=prefix_f,
                prefix_score_numerator=prefix_score,
                suffix_delta_blocks=suffix_b,
                suffix_delta_singletons=suffix_s,
                suffix_flips=suffix_f,
                suffix_score_numerator=suffix_score,
                prefix_debt_numerator=max(0, prefix_score),
                suffix_debt_numerator=max(0, suffix_score),
                replacement_suffix_strict_target=suffix_score - 1,
                replacement_prefix_strict_target=prefix_score - 1,
            )
        )

    return tuple(sorted(rows, key=lambda row: (row.family, row.leaf_id, row.step)))


def summarize(
    bundle: dict[str, Any],
    rows: tuple[SpliceRow, ...],
) -> dict[str, Any]:
    leaves = {leaf["node_id"]: leaf for leaf in bundle["leaves"]}
    family_leaf_ids: dict[str, set[str]] = defaultdict(set)
    family_rows: dict[str, list[SpliceRow]] = defaultdict(list)
    for row in rows:
        family_leaf_ids[row.family].add(row.leaf_id)
        family_rows[row.family].append(row)

    families: dict[str, Any] = {}
    for family in FAMILIES:
        selected = family_rows[family]
        signatures = Counter(
            (
                row.step,
                row.transition_class,
                row.prefix_delta_blocks,
                row.prefix_delta_singletons,
                row.prefix_score_numerator,
                row.suffix_delta_blocks,
                row.suffix_delta_singletons,
                row.suffix_score_numerator,
            )
            for row in selected
        )
        maximum_prefix_debt = max(
            (row.prefix_debt_numerator for row in selected),
            default=0,
        )
        maximum_suffix_debt = max(
            (row.suffix_debt_numerator for row in selected),
            default=0,
        )
        zero_debt_boundaries = sum(
            row.prefix_score_numerator == 0 for row in selected
        )
        families[family] = {
            "vector": {
                "delta_blocks": FAMILIES[family][0],
                "delta_singletons": FAMILIES[family][1],
                "flips": FAMILIES[family][2],
            },
            "leaf_count": len(family_leaf_ids[family]),
            "transition_count": len(selected),
            "unique_splice_signatures": len(signatures),
            "zero_debt_prefix_boundaries": zero_debt_boundaries,
            "maximum_prefix_debt_numerator": maximum_prefix_debt,
            "maximum_suffix_debt_numerator": maximum_suffix_debt,
            "signature_census": [
                {
                    "step": signature[0],
                    "transition_class": signature[1],
                    "prefix_delta_blocks": signature[2],
                    "prefix_delta_singletons": signature[3],
                    "prefix_score_numerator": signature[4],
                    "suffix_delta_blocks": signature[5],
                    "suffix_delta_singletons": signature[6],
                    "suffix_score_numerator": signature[7],
                    "count": count,
                }
                for signature, count in sorted(signatures.items())
            ],
        }

    for family, vector in FAMILIES.items():
        leaf_count = families[family]["leaf_count"]
        expected_count = int(bundle["critical_vectors"][family]["count"])
        if leaf_count != expected_count:
            raise ValueError(
                f"{family} leaf census disagrees with the controller bundle"
            )
        if families[family]["transition_count"] != leaf_count * vector[2]:
            raise ValueError(
                f"{family} transition census does not match its macro length"
            )

    tight_leaf_count = sum(
        family["leaf_count"] for family in families.values()
    )
    if tight_leaf_count != int(bundle["counts"]["zero_slack_leaves"]):
        raise ValueError("tight frontier does not cover every zero-slack leaf")
    expected_rows = int(bundle["splice_catalog"]["tight_transition_count"])
    if len(rows) != expected_rows:
        raise ValueError("tight frontier does not cover every tight transition")

    return {
        "status": "complete tight 18/11 splice frontier extracted",
        "score": "24*DeltaB + 18*DeltaS + 11*flips",
        "binding_cycle": {
            "composition": "2*P1 + P2",
            "delta_blocks": 0,
            "delta_singletons": -11,
            "flips": 18,
            "score_numerator": 0,
            "strict_improvement_requirement": (
                "a repeatable replacement must make the cycle score <= -1"
            ),
        },
        "families": families,
        "tight_leaf_count": tight_leaf_count,
        "total_rows": len(rows),
        "boundary_semantics": {
            "exact_symbolic_states_embedded": True,
            "verified_internal_continuations": sum(
                row.continuation_kind == "verified_leaf_suffix" for row in rows
            ),
            "unresolved_outer_dispatch_exits": sum(
                row.continuation_kind == "unresolved_outer_dispatch"
                for row in rows
            ),
            "successor_controller_ids_embedded": False,
        },
        "runtime_warning": (
            "splice rows are accounting interfaces; physical availability and "
            "all adversarial outcomes remain proof obligations"
        ),
        "leaf_score_check": {
            family: all(
                leaves[leaf_id]["score_numerator"] == 0
                for leaf_id in family_leaf_ids[family]
            )
            for family in FAMILIES
        },
    }


def write_tsv(rows: tuple[SpliceRow, ...], path: Path) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    fieldnames = list(asdict(rows[0])) if rows else list(SpliceRow.__annotations__)
    with path.open("w", encoding="utf-8", newline="") as handle:
        writer = csv.DictWriter(
            handle,
            fieldnames=fieldnames,
            delimiter="\t",
            lineterminator="\n",
        )
        writer.writeheader()
        for row in rows:
            writer.writerow(asdict(row))


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument(
        "certificate",
        type=Path,
        nargs="?",
        default=Path("data/published_18_11_certificate.txt.gz"),
    )
    parser.add_argument("--json-out", type=Path)
    parser.add_argument("--tsv-out", type=Path)
    args = parser.parse_args()

    bundle = compile_controller(args.certificate)
    rows = extract_splices(bundle)
    report = summarize(bundle, rows)
    rendered = json.dumps(report, indent=2, sort_keys=True) + "\n"
    print(rendered, end="")

    if args.json_out is not None:
        args.json_out.parent.mkdir(parents=True, exist_ok=True)
        args.json_out.write_text(rendered, encoding="utf-8")
    if args.tsv_out is not None:
        write_tsv(rows, args.tsv_out)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
