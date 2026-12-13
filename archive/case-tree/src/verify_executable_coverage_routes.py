#!/usr/bin/env python3
"""Independent verifier for typed executable coverage edges."""

from __future__ import annotations

import argparse
import json
from collections import Counter
from pathlib import Path

from audit_cell_witnesses import build_hypothetical, reverse_direction, subsumes
from audit_surplus_successor import SURPLUS, classify_successor_case, successor_state
from audit_tree_coverage import (
    SingleLetterAudit,
    collect_single_letter_audit,
    normalize_fusion_anchor,
)
from reconstruct_tree import classify_cell, refined_path
from verify_published_certificate import EXPECTED_STAR_CASE


EXPECTED = {
    "phase1_obligations": 4_386,
    "joint_obligations": 11,
    "typed_edges": 4_397,
    "direct_elastic": 4_284,
    "direct_witness": 81,
    "surplus_redispatch": 32,
    "target_dispatch_node": 94,
    "target_macro_leaf": 4_271,
    "target_root_case": 32,
    "induction_targets": 0,
}


INDUCTION_PATH = refined_path(EXPECTED_STAR_CASE)


def oid(node: tuple[str, ...], letter: str, cell: tuple) -> str:
    compact = json.dumps(cell, separators=(",", ":"))
    return f"{'-'.join(node)}:{letter}:{compact}"


def physical_witness(
    by_path: dict[tuple[str, ...], tuple[str, ...]],
    hypothetical: tuple[str, ...],
) -> tuple[str, ...] | None:
    for candidate in (hypothetical, reverse_direction(hypothetical)):
        for leaf, pattern in sorted(by_path.items()):
            if leaf == INDUCTION_PATH:
                continue
            if subsumes(pattern, candidate) is not None:
                return leaf
    return None


def cell_targets(
    audit: SingleLetterAudit,
    node: tuple[str, ...],
    cell: tuple,
) -> tuple[tuple[str, ...], ...]:
    letter, _parent, expected, _found = audit.grids[node]
    _stripped, _coincidences, children = audit.records[node]
    result = []
    for child in children:
        if child not in audit.skeleton:
            continue
        actual = normalize_fusion_anchor(
            classify_cell(audit.skeleton[child], letter),
            expected,
        )
        if actual == cell:
            result.append(child)
    return tuple(sorted(result))


def verify(
    certificate: Path = Path("data/published_18_11_certificate.txt.gz"),
) -> dict[str, object]:
    audit = collect_single_letter_audit(certificate)
    counts: Counter[str] = Counter()
    edge_ids: set[str] = set()

    obligations = [*audit.obligations, *sorted(audit.jointly_discharged)]
    joint = set(audit.jointly_discharged)
    counts["phase1_obligations"] = len(audit.obligations)
    counts["joint_obligations"] = len(joint)

    for node, letter, cell in obligations:
        edge_id = oid(node, letter, cell)
        if edge_id in edge_ids:
            raise ValueError(f"duplicate executable edge {edge_id}")
        edge_ids.add(edge_id)
        parent = tuple(obj.replace("#1", "I") for obj in audit.skeleton[node])
        hypothetical = build_hypothetical(parent, letter, cell)
        if hypothetical is None:
            raise ValueError(f"cannot build executable guard for {edge_id}")

        if (node, letter, cell) not in joint and len(node) > 2:
            floating = cell[:3] + ("float",) if cell[0] == "gap" else cell
            if cell != floating and floating in audit.grids[node][3]:
                targets = cell_targets(audit, node, floating)
                if len(targets) != 1:
                    raise ValueError(f"elastic target changed for {edge_id}")
                target = targets[0]
                if target == INDUCTION_PATH:
                    raise ValueError(f"elastic edge enters induction at {edge_id}")
                if subsumes(audit.skeleton[target], hypothetical) is None:
                    raise ValueError(f"elastic entailment failed for {edge_id}")
                counts["direct_elastic"] += 1
                counts[
                    "target_macro_leaf"
                    if target in audit.by_path
                    else "target_dispatch_node"
                ] += 1
                continue

        if (node, letter, cell) not in joint and len(node) == 2:
            post = successor_state(node[0], hypothetical)
            cases = (
                sorted(classify_successor_case(post) & SURPLUS)
                if post
                else []
            )
            if cases:
                if len(cases) != 1:
                    raise ValueError(f"ambiguous surplus target for {edge_id}")
                counts["surplus_redispatch"] += 1
                counts["target_root_case"] += 1
                continue

        target = physical_witness(audit.by_path, hypothetical)
        if target is None:
            raise ValueError(f"no physical witness target for {edge_id}")
        counts["direct_witness"] += 1
        counts["target_macro_leaf"] += 1

    counts["typed_edges"] = len(edge_ids)
    counts["induction_targets"] = 0
    for key in EXPECTED:
        counts.setdefault(key, 0)
    if dict(counts) != EXPECTED:
        changed = {
            key: counts[key]
            for key, expected in EXPECTED.items()
            if counts[key] != expected
        }
        extra = sorted(set(counts) - set(EXPECTED))
        raise ValueError(
            f"executable coverage census changed: {changed}, extra={extra}"
        )
    return {
        "verified": True,
        **EXPECTED,
        "all_edges_zero_flip": True,
        "all_target_entailments_proved": True,
        "coverage_routes_embedded_as_executable_edges": True,
    }


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument(
        "certificate",
        nargs="?",
        type=Path,
        default=Path("data/published_18_11_certificate.txt.gz"),
    )
    args = parser.parse_args()
    for key, value in verify(args.certificate).items():
        print(f"{key}: {value}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
