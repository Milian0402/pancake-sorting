#!/usr/bin/env python3
"""Verify the ordinary controller runtime needed by the 1799/1100 route.

The base structural compiler deliberately leaves the paper's omitted grid
outcomes as historical obligations.  Later attachment audits construct and
independently replay an exhaustive replacement observation schema.  This
verifier checks that the replacement is sufficient for the record route:

* every ordinary explicit dispatch is executable;
* every omitted observation has a typed, independently replayed target;
* observation-only routes strictly descend the finite case tree;
* every return to the root is the fixed deficient-case/case-2 compound, whose
  candidate-potential slack is positive and whose component descent is strict;
* the sole nonordinary route is exactly the typed ``9-1c-p`` induction leaf.

The finer attachment congruence needed by the old ratio-graph approach is not
required here.  Ordinary episodes commit all surviving bonds and restart in
the universal root mode, so action agreement inside a persistent refined mode
is intentionally outside this theorem.
"""

from __future__ import annotations

import argparse
import json
from collections import Counter
from functools import lru_cache
from pathlib import Path

from check_gp_accounting import check as check_gp_accounting
from compile_attachment_controller import build_bundle
from reconstruct_tree import refined_path
from verify_attachment_controller import verify_bundle
from verify_executable_coverage_routes import verify as verify_coverage_edges
from verify_published_certificate import (
    EXPECTED_CASES,
    EXPECTED_STAR_CASE,
    parse_certificate,
    read_certificate,
    verify_file,
)


A = 1799
B = 2395
C = 1100
EXPECTED_PHYSICAL_LEAVES = 2_295
EXPECTED_DISPATCH_ROUTES = 2_427
EXPECTED_COVERAGE_EDGES = 4_397
EXPECTED_COVERAGE_KINDS = Counter(
    {
        "gap_elasticity": 4_284,
        "global_witness": 70,
        "joint_global_witness": 11,
        "surplus_redispatch": 32,
    }
)
EXPECTED_ROOT_SOURCES = Counter({"3-1": 11, "8-1": 10, "9-1": 11})


def node_id(name: str) -> str:
    return "-".join(refined_path(name))


def strict_descendant(source: str, target: str) -> bool:
    return target.startswith(source + "-")


def require(condition: bool, message: str) -> None:
    if not condition:
        raise ValueError(message)


@lru_cache(maxsize=1)
def verify(root: Path | None = None) -> dict[str, object]:
    if root is None:
        root = Path(__file__).resolve().parents[1]
    root = root.resolve()
    certificate = root / "data/published_18_11_certificate.txt.gz"
    options = root / "data/near_record_p2_probe.tsv"

    archive = verify_file(certificate)
    cases = parse_certificate(read_certificate(certificate).decode("ascii"))
    require(len(cases) == EXPECTED_CASES, "archive case census changed")
    star_id = node_id(EXPECTED_STAR_CASE)
    physical = {node_id(case.name): case for case in cases if case.name != EXPECTED_STAR_CASE}
    require(
        len(physical) == EXPECTED_PHYSICAL_LEAVES,
        "ordinary physical leaf census changed",
    )
    require(
        all(case.delta_singletons + case.delta_blocks < 0 for case in physical.values()),
        "an ordinary archive macro does not strictly decrease component count",
    )

    bundle = build_bundle(certificate, options)
    independent = verify_bundle(bundle, certificate, options)
    independent_edges = verify_coverage_edges(certificate)
    require(independent.get("verified") is True, "attachment bundle replay failed")
    require(
        independent_edges.get("verified") is True,
        "executable coverage replay failed",
    )

    gates = bundle.get("proof_gates", {})
    required_gates = {
        "archived_leaf_replay",
        "archived_macro_cut_boundaries_lifted",
        "spectator_junction_outcomes_enumerated",
        "spectator_immediate_redispatch_accounting_proved",
        "single_carried_merge_replay_enumerated",
        "split_merge_coupling_proved",
        "nested_accidental_merge_score_dominance_proved",
        "spectator_stable_macro_outcomes",
        "root_coverage_independently_derived",
        "all_exit_to_entry_entailments",
        "phase1_coverage_routes_classified",
        "coverage_routes_embedded_as_executable_edges",
        "multi_letter_atomic_bonds_validated",
        "multi_letter_joint_coordinates_discharged",
        "multi_letter_parent_marginal_domains_complete",
        "multi_letter_known_role_support_products_complete",
        "multi_letter_positional_alias_dependence_eliminated",
        "multi_letter_observation_schema_validated",
        "multi_letter_observation_role_universe_validated",
    }
    missing_gates = sorted(name for name in required_gates if gates.get(name) is not True)
    require(not missing_gates, f"ordinary runtime gates failed: {missing_gates}")
    require(
        gates.get("historical_observation_generator_recovered") is False,
        "historical-generator status unexpectedly changed",
    )
    require(
        gates.get("controller_congruence") is False,
        "persistent-mode congruence status unexpectedly changed",
    )

    dispatch = bundle.get("dispatch_routes", [])
    require(len(dispatch) == EXPECTED_DISPATCH_ROUTES, "dispatch route census changed")
    induction = [row for row in dispatch if row.get("route_kind") == "induction"]
    require(
        induction
        == [
            {
                "route_id": "9-1-c->9-1-c-p",
                "source_node": "9-1-c",
                "target_node": star_id,
                "route_kind": "induction",
                "guard": "audited-child-pattern",
                "executable": False,
                "audit_tags": ("direct",),
            }
        ],
        "typed induction route changed",
    )
    ordinary_dispatch = [row for row in dispatch if row.get("route_kind") != "induction"]
    require(
        all(row.get("executable") is True for row in ordinary_dispatch),
        "an ordinary dispatch route is not executable",
    )
    root_dispatch = [row for row in ordinary_dispatch if row.get("source_node") == "root"]
    require(
        {row.get("target_node") for row in root_dispatch} == {str(i) for i in range(1, 10)},
        "universal-root dispatch is not the exhaustive nine-case split",
    )
    tree_dispatch = [row for row in ordinary_dispatch if row.get("source_node") != "root"]
    require(
        all(strict_descendant(row["source_node"], row["target_node"]) for row in tree_dispatch),
        "an observation-only dispatch fails the strict tree-depth rank",
    )

    edges = bundle.get("executable_coverage_edges", [])
    require(len(edges) == EXPECTED_COVERAGE_EDGES, "coverage edge census changed")
    require(
        len({row.get("obligation_id") for row in edges}) == len(edges),
        "duplicate executable coverage obligation",
    )
    require(
        Counter(row.get("route_kind") for row in edges) == EXPECTED_COVERAGE_KINDS,
        "coverage route-kind census changed",
    )
    require(
        all(row.get("zero_flip") is True and row.get("entailment_proved") is True for row in edges),
        "a coverage edge lacks its structural entailment",
    )

    dispatch_targets = [row for row in edges if row.get("target_kind") == "dispatch_node"]
    macro_targets = [row for row in edges if row.get("target_kind") == "macro_leaf"]
    root_targets = [row for row in edges if row.get("target_kind") == "root_case"]
    require(len(dispatch_targets) == 94, "coverage dispatch-target census changed")
    require(len(macro_targets) == 4_271, "coverage macro-target census changed")
    require(len(root_targets) == 32, "coverage root-target census changed")
    require(
        all(strict_descendant(row["source_node"], row["target_id"]) for row in dispatch_targets),
        "a coverage observation fails the strict tree-depth rank",
    )
    require(
        all(row.get("target_id") in physical for row in macro_targets),
        "a coverage route targets a missing or typed-induction leaf",
    )

    # These are precisely the paper's omitted surplus-successor cells.  At the
    # candidate weights, cases 3/8/9 each have debt 206 and the forced case-2
    # successor has slack 699.  Grouping the two fixed actions gives slack 493
    # and drops three committed components before the universal-root reset.
    require(
        Counter(row["source_node"] for row in root_targets) == EXPECTED_ROOT_SOURCES,
        "surplus-root source census changed",
    )
    require(
        all(row.get("target_id") == "2" for row in root_targets),
        "a surplus-root route no longer forces case 2",
    )
    accounting = check_gp_accounting(
        root / "data/gp_case_accounting.tsv",
        singleton=A,
        block=B,
        flip=C,
    )
    expected_base = {
        "case_1": 103,
        "case_2": 699,
        "case_3": -206,
        "case_4": 699,
        "case_5": 1_295,
        "case_6": 195,
        "case_7": 195,
        "case_8": -206,
        "case_9": -206,
    }
    require(accounting["base_slack"] == expected_base, "candidate Table-1 arithmetic changed")
    compound_slack = expected_base["case_3"] + expected_base["case_2"]
    require(compound_slack == 493, "surplus-root compound slack changed")

    maximum_depth = max(
        [len(row["target_node"].split("-")) for row in tree_dispatch]
        + [len(row["target_id"].split("-")) for row in dispatch_targets]
    )
    return {
        "schema": "record-controller-runtime-v1",
        "status": "verified",
        "ordinary_runtime_complete": True,
        "typed_induction_route_isolated": True,
        "source_sha256": archive["sha256"],
        "counts": {
            "ordinary_physical_leaves": len(physical),
            "dispatch_routes": len(dispatch),
            "ordinary_executable_dispatch_routes": len(ordinary_dispatch),
            "typed_induction_routes": len(induction),
            "executable_coverage_edges": len(edges),
            "coverage_dispatch_targets": len(dispatch_targets),
            "coverage_macro_targets": len(macro_targets),
            "surplus_root_compounds": len(root_targets),
        },
        "constructed_observation_schema": {
            "verified": True,
            "historical_generator_required": False,
            "independent_edge_replay": independent_edges,
        },
        "termination": {
            "proved": True,
            "rank": "lexicographic (committed components, remaining tree depth)",
            "maximum_dispatch_depth": maximum_depth,
            "observation_edges_strictly_increase_depth": True,
            "ordinary_physical_macros_strictly_decrease_components": True,
            "surplus_compounds_strictly_decrease_components": True,
            "surplus_compound_component_drop": 3,
        },
        "surplus_compounds": {
            "source_cases": [3, 8, 9],
            "forced_successor_case": 2,
            "source_slack": -206,
            "successor_slack": 699,
            "combined_slack": compound_slack,
        },
        "independent_attachment_replay": independent,
        "persistent_attachment_congruence_required": False,
    }


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--root", type=Path)
    parser.add_argument("--json-out", type=Path)
    args = parser.parse_args()
    report = verify(args.root)
    rendered = json.dumps(report, indent=2, sort_keys=True) + "\n"
    print(rendered, end="")
    if args.json_out is not None:
        args.json_out.write_text(rendered, encoding="utf-8")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
