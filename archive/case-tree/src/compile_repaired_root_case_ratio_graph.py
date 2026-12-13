#!/usr/bin/env python3
"""Compile the nine-case quotient after repairing its two exact P2 loops.

The full graph stays conservative at hidden targets.  A separately emitted
exact-target frontier contains only visibly entailed targets, so its successful
ratio certificate is evidence about the remaining frontier, not yet a general
bound.
"""

from __future__ import annotations

import argparse
import json
from collections import Counter
from pathlib import Path
from typing import Any

from audit_case3_obstruction_replacements import collect_case3_replacement_audit
from compile_published_controller import compile_controller
from compile_root_case_ratio_graph import (
    ROOT_CASES,
    RootCaseRatioEdge,
    exposure,
    possible_target_cases,
    published_surplus,
    write_tsv,
)
from record_cycle_model import PolicyEdge
from verify_near_record_facet import analyze_facet_ratio_graph


EXPECTED_EDGES = 18_280
EXPECTED_TIGHT_EDGES = 4_484
EXPECTED_EXACT_FRONTIER_EDGES = 274
EXPECTED_BASIS_EDGE_COUNTS = {
    "block_top_overapprox": 162,
    "hidden_top_overapprox": 17_775,
    "replacement_hidden_top": 18,
    "singleton_top_overapprox": 51,
    "visible_exact": 274,
}


def compile_repaired_graph(
    bundle: dict[str, Any],
    certificate: Path = Path("data/published_18_11_certificate.txt.gz"),
) -> tuple[RootCaseRatioEdge, ...]:
    audit = collect_case3_replacement_audit(certificate)
    if not audit.complete:
        raise ValueError(f"case-3 replacements became incomplete: {audit.failures}")
    replacements = {row.leaf_name: row for row in audit.replacements}
    rows: list[RootCaseRatioEdge] = []
    physical_leaves = 0
    for leaf in bundle["leaves"]:
        if leaf["kind"] == "induction":
            continue
        if leaf["kind"] != "physical":
            raise ValueError(f"unknown leaf kind at {leaf['node_id']}")
        physical_leaves += 1
        replacement_proof = replacements.get(leaf["name"])
        if replacement_proof is None:
            targets, basis, proved = possible_target_cases(leaf["final_state"])
            final_state = leaf["final_state"]
            delta_blocks = int(leaf["delta_blocks"])
            delta_singletons = int(leaf["delta_singletons"])
            flips = int(leaf["flips"])
            surplus = published_surplus(leaf)
            edge_exposure = exposure(leaf)
            action = f"published-leaf:{leaf['node_id']}"
        else:
            targets = ROOT_CASES
            basis = "replacement_hidden_top"
            proved = False
            final_state = replacement_proof.final_state
            delta_blocks = replacement_proof.delta_blocks
            delta_singletons = replacement_proof.delta_singletons
            flips = replacement_proof.flips
            surplus = replacement_proof.published_surplus
            edge_exposure = replacement_proof.exposure
            action = (
                "case3-two-flip-replacement:"
                + ",".join(map(str, replacement_proof.cuts))
            )
        for target_case in targets:
            rows.append(
                RootCaseRatioEdge(
                    source=f"case-{leaf['section']}",
                    target=f"case-{target_case}",
                    action=action,
                    outcome_id=f"{leaf['node_id']}->case-{target_case}",
                    leaf_name=leaf["name"],
                    initial_state=leaf["initial_state"],
                    final_state=final_state,
                    target_basis=basis,
                    target_entailment_proved=proved,
                    exact_obstruction=False,
                    delta_blocks=delta_blocks,
                    delta_singletons=delta_singletons,
                    flips=flips,
                    published_surplus=surplus,
                    exposure=edge_exposure,
                )
            )
    if physical_leaves != 2_295:
        raise ValueError(f"physical leaf census changed: {physical_leaves}")
    result = tuple(sorted(rows, key=lambda row: row.outcome_id))
    verify_rows(result)
    return result


def verify_rows(rows: tuple[RootCaseRatioEdge, ...]) -> None:
    if len(rows) != EXPECTED_EDGES:
        raise ValueError(f"repaired edge census changed: {len(rows)}")
    if len({row.outcome_id for row in rows}) != len(rows):
        raise ValueError("duplicate repaired outcome IDs")
    if any(row.published_surplus < 0 for row in rows):
        raise ValueError("repaired graph violates the published baseline")
    if any(row.exact_obstruction for row in rows):
        raise ValueError("an exact zero-surplus obstruction survived repair")
    tight = sum(row.published_surplus == 0 for row in rows)
    if tight != EXPECTED_TIGHT_EDGES:
        raise ValueError(f"repaired tight edge census changed: {tight}")
    basis = Counter(row.target_basis for row in rows)
    if dict(sorted(basis.items())) != EXPECTED_BASIS_EDGE_COUNTS:
        raise ValueError(f"repaired target-basis census changed: {dict(basis)}")
    replacements = [
        row for row in rows if row.target_basis == "replacement_hidden_top"
    ]
    if len(replacements) != 18 or {
        row.leaf_name for row in replacements
    } != {"3-3a-o", "3-3h-j"}:
        raise ValueError("replacement edge set changed")
    if any(
        (
            row.delta_blocks,
            row.delta_singletons,
            row.flips,
            row.published_surplus,
            row.exposure,
        )
        != (-1, 0, 2, 2, 5)
        for row in replacements
    ):
        raise ValueError("replacement vector changed")
    if len(exact_target_frontier(rows)) != EXPECTED_EXACT_FRONTIER_EDGES:
        raise ValueError("exact-target frontier census changed")


def exact_target_frontier(
    rows: tuple[RootCaseRatioEdge, ...],
) -> tuple[RootCaseRatioEdge, ...]:
    return tuple(row for row in rows if row.target_entailment_proved)


def analyze_rows(rows: tuple[RootCaseRatioEdge, ...]) -> dict[str, Any]:
    edges = [
        PolicyEdge(
            index,
            row.source,
            row.target,
            row.action,
            row.delta_singletons,
            row.delta_blocks,
            row.flips,
        )
        for index, row in enumerate(rows)
    ]
    vertices = {value for edge in edges for value in (edge.source, edge.target)}
    return analyze_facet_ratio_graph(vertices, edges)


def summarize(rows: tuple[RootCaseRatioEdge, ...]) -> dict[str, Any]:
    exact = exact_target_frontier(rows)
    full_report = analyze_rows(rows)
    exact_report = analyze_rows(exact)
    if full_report["status"] != "rejected: zero-surplus positive-exposure cycle":
        raise ValueError("full repaired quotient obstruction changed")
    if (
        not exact_report["proof_ready"]
        or exact_report["maximum_positive_cycle_ratio"] != "8"
    ):
        raise ValueError("exact-target frontier ratio changed")
    return {
        "status": (
            "exact visible P2 loops repaired; hidden-target quotient still open"
        ),
        "states": 9,
        "physical_leaves": 2_295,
        "full_edges": len(rows),
        "full_graph_status": full_report["status"],
        "full_graph_obstruction": full_report[
            "zero_surplus_positive_exposure_cycle"
        ],
        "replacement_leaves": ["3-3a-o", "3-3h-j"],
        "replacement_vector": {
            "delta_blocks": -1,
            "delta_singletons": 0,
            "flips": 2,
            "published_surplus": 2,
            "exposure": 5,
        },
        "exact_target_frontier_edges": len(exact),
        "exact_target_frontier_status": exact_report["status"],
        "exact_target_frontier_maximum_ratio": exact_report[
            "maximum_positive_cycle_ratio"
        ],
        "exact_target_frontier_minimum_stable_m": exact_report[
            "minimum_stable_integer_m"
        ],
        "exact_target_frontier_coefficient": exact_report[
            "coefficient_at_minimum_stable_m"
        ],
        "unproved_target_edges": len(rows) - len(exact),
        "proof_boundary": (
            "the exact-target frontier is not a complete controller; every "
            "hidden target must be refined before its ratio is a bound"
        ),
    }


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument(
        "certificate",
        type=Path,
        nargs="?",
        default=Path("data/published_18_11_certificate.txt.gz"),
    )
    parser.add_argument("--graph-out", type=Path)
    parser.add_argument("--exact-subgraph-out", type=Path)
    parser.add_argument("--summary-out", type=Path)
    args = parser.parse_args()
    rows = compile_repaired_graph(compile_controller(args.certificate), args.certificate)
    rendered = json.dumps(summarize(rows), indent=2, sort_keys=True) + "\n"
    print(rendered, end="")
    if args.graph_out is not None:
        write_tsv(rows, args.graph_out)
    if args.exact_subgraph_out is not None:
        write_tsv(exact_target_frontier(rows), args.exact_subgraph_out)
    if args.summary_out is not None:
        args.summary_out.parent.mkdir(parents=True, exist_ok=True)
        args.summary_out.write_text(rendered, encoding="utf-8")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
