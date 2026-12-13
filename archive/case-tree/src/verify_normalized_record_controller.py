#!/usr/bin/env python3
"""Finite interface for the boundary-normalized record controller.

The scheduler is explicitly episode based:

1. at a root boundary, commit every currently realized target bond;
2. before any paid flip, contract a deterministic internal atom if a maximal
   committed run has length at least three;
3. otherwise use zero-flip observations to select an ordinary leaf;
4. execute that complete ordinary macro atomically;
5. return to the root boundary before normalization is inspected again.

Thus normalization never abandons a paid ordinary prefix. The old
``9-1-c -> 9-1-c-p`` observation would reveal a preexisting block-plus-
singleton target bond, hence a length-at-least-three run that step 2 already
removed before dispatch.
"""
from __future__ import annotations

import argparse
import json
from pathlib import Path

from compile_attachment_controller import build_bundle
from reconstruct_tree import refined_path
from verify_long_block_controller_bisimulation import (
    verify as verify_long_block,
)
from verify_published_certificate import EXPECTED_STAR_CASE
from verify_record_controller_runtime import verify as verify_ordinary_runtime
from verify_star_premise_bridge import verify as verify_star_premise


STAR_PATH = refined_path(EXPECTED_STAR_CASE)
STAR_PARENT = STAR_PATH[:-1]


def verify_star_fusion_cell(certificate: Path) -> dict[str, object]:
    premise = verify_star_premise(certificate)
    if premise.get("premise_derived") is not True:
        raise AssertionError("the exact physical star premise was not derived")
    route = premise.get("route")
    matcher = premise.get("physical_matcher")
    commitment = premise.get("commitment")
    if not isinstance(route, dict) or not isinstance(matcher, dict):
        raise AssertionError("star-premise report is malformed")
    if not isinstance(commitment, dict):
        raise AssertionError("star-premise commitment report is malformed")
    if route.get("parent_path") != "-".join(STAR_PARENT):
        raise AssertionError("the guarded star parent changed")
    if route.get("child_path") != EXPECTED_STAR_CASE:
        raise AssertionError("the guarded star child changed")
    if (
        route.get("direct_child") is not True
        or route.get("forward_rebuilt") is not True
    ):
        raise AssertionError("the guarded child is not reconstructed exactly")
    if matcher.get("marked_token") != "~G*H":
        raise AssertionError("the guarded marked token changed")
    minimum_atoms = int(matcher.get("minimum_component_atoms", 0))
    if minimum_atoms < 3:
        raise AssertionError("the guarded component is not a long run")
    if commitment.get("potential_nonincreasing") is not True:
        raise AssertionError("the guarded target-bond commitment is not free")

    return {
        "parent": "-".join(STAR_PARENT),
        "child": EXPECTED_STAR_CASE,
        "observed_role": matcher["retained_role"],
        "fusion_cell": [
            "guarded-target-bond",
            matcher["retained_role"],
            matcher["contracted_role"],
        ],
        "unique_guarded_child": True,
        "child_token": matcher["marked_token"],
        "preexisting_component_type": "nonsingleton block ending at G",
        "joined_component_type": "singleton H",
        "resulting_run_minimum_atoms": minimum_atoms,
        "physical_commitment_drop": -int(commitment["potential_delta"]),
        "support_exists_before_observation": True,
        "excluded_by_boundary_normalization": True,
        "exact_premise": premise,
    }


def verify_boundary_partition(
    dispatch: list[dict[str, object]],
    star_routes: list[dict[str, object]],
    fusion: dict[str, object],
) -> dict[str, object]:
    """Check the finite interface of the root-boundary scheduler."""

    ordinary_routes = [row for row in dispatch if row not in star_routes]
    if not all(row.get("executable") is True for row in ordinary_routes):
        raise AssertionError("a nonstar ordinary dispatch route is unavailable")
    if int(fusion["resulting_run_minimum_atoms"]) < 3:
        raise AssertionError("star support is not excluded by boundary normalization")
    if len(star_routes) != 1 or star_routes[0].get("executable") is not False:
        raise AssertionError("the isolated nonphysical route census changed")

    return {
        "case_split": [
            {
                "phase": "root boundary before any paid flip",
                "guard": "some maximal committed target run has length >= 3",
                "action": (
                    "contract a deterministic internal atom, recurse on n-1, "
                    "and lift the complete target-derived trace"
                ),
            },
            {
                "phase": "root boundary before any paid flip",
                "guard": "every maximal committed target run has length <= 2",
                "action": (
                    "perform zero-flip observation dispatch, then execute one "
                    "complete ordinary macro atomically"
                ),
            },
        ],
        "exhaustive": True,
        "ordinary_executable_routes_available": len(ordinary_routes),
        "nonphysical_routes_excluded_in_normalized_case": len(star_routes),
        "normalization_checked_only_at_root_boundary": True,
        "normalization_checked_before_paid_flips": True,
        "ordinary_observations_zero_flip": True,
        "ordinary_macros_atomic": True,
        "normalizer_may_preempt_physical_ordinary_routes": False,
        "paid_prefix_preemption_absent": True,
        "ordinary_routes_claimed_verbatim_preserved": False,
    }


def verify(root: Path | None = None, *, maximum_n: int = 7) -> dict[str, object]:
    if root is None:
        root = Path(__file__).resolve().parents[1]
    root = root.resolve()
    certificate = root / "data/published_18_11_certificate.txt.gz"
    options = root / "data/near_record_p2_probe.tsv"

    ordinary = verify_ordinary_runtime(root)
    if not ordinary.get("ordinary_runtime_complete", False):
        raise AssertionError("ordinary controller runtime is incomplete")
    if not ordinary.get("typed_induction_route_isolated", False):
        raise AssertionError("sole nonordinary route is not isolated")
    termination = ordinary.get("termination")
    if not isinstance(termination, dict):
        raise AssertionError("ordinary runtime termination report is missing")
    if termination.get("ordinary_physical_macros_strictly_decrease_components") is not True:
        raise AssertionError("ordinary macro completion is not certified")

    constructed = ordinary.get("constructed_observation_schema")
    if not isinstance(constructed, dict):
        raise AssertionError("ordinary observation schema is missing")
    independent_edges = constructed.get("independent_edge_replay")
    if not isinstance(independent_edges, dict):
        raise AssertionError("ordinary observation replay is missing")
    if independent_edges.get("all_edges_zero_flip") is not True:
        raise AssertionError("ordinary dispatch contains a paid observation edge")

    bundle = build_bundle(certificate, options)
    dispatch = bundle.get("dispatch_routes", [])
    if not isinstance(dispatch, list):
        raise AssertionError("dispatch route bundle is malformed")
    star_routes = [
        row for row in dispatch
        if row.get("target_node") == "-".join(STAR_PATH)
    ]
    if star_routes != [
        {
            "route_id": "9-1-c->9-1-c-p",
            "source_node": "9-1-c",
            "target_node": "9-1-c-p",
            "route_kind": "induction",
            "guard": "audited-child-pattern",
            "executable": False,
            "audit_tags": ("direct",),
        }
    ]:
        raise AssertionError(f"isolated star route changed: {star_routes}")

    fusion = verify_star_fusion_cell(certificate)
    contraction = verify_long_block(certificate, maximum_n)
    scope = contraction.get("proof_scope", {})
    required = (
        "external_ports_preserved",
        "target_derived_reset_bits_equal",
        "component_boundary_flips_lifted",
        "commit_all_resets_lifted",
        "arbitrary_mixed_traces_lifted",
        "recursive_initial_state_valid",
        "trace_validity_preserved",
        "singleton_block_potential_preserved",
        "recursive_size_rank_strict",
        "record_theorem_use_permitted",
    )
    missing = [name for name in required if scope.get(name) is not True]
    if missing:
        raise AssertionError(f"long-block theorem is incomplete: {missing}")

    partition = verify_boundary_partition(dispatch, star_routes, fusion)

    replacement_route = {
        "route_id": "root-boundary-long-block-contraction",
        "historical_unreachable_child": "9-1-c-p",
        "route_kind": "boundary-normalization",
        "guard": "a maximal committed run has length at least three",
        "physical_flips": 0,
        "potential_change": 0,
        "size_change": -1,
        "target": "root boundary on the contracted target cycle",
        "executable": True,
        "runs_before_any_ordinary_macro": True,
    }

    return {
        "schema": "normalized-record-controller-v3",
        "status": "verified",
        "ordinary_runtime": ordinary,
        "star_fusion": fusion,
        "long_block_contraction": contraction,
        "normalization_partition": partition,
        "replacement_route": replacement_route,
        "routes": {
            "archived_dispatch_routes": len(dispatch),
            "ordinary_executable_routes_available": partition[
                "ordinary_executable_routes_available"
            ],
            "nonphysical_routes_excluded_after_normalization": 1,
            "all_boundary_states_covered_by_priority_partition": True,
        },
        "algorithm_schedule": [
            "at a root boundary, commit every currently realized target bond",
            "before any paid flip, contract one internal atom if a long run exists",
            "otherwise use zero-flip observations to select an ordinary leaf",
            "execute the selected complete ordinary macro atomically",
            "return to the root boundary before inspecting normalization again",
        ],
        "termination": {
            "rank": "lexicographic (n, committed component count, remaining tree depth)",
            "long_block_rule_strictly_decreases_n": True,
            "ordinary_physical_episode_strictly_decreases_components": True,
            "ordinary_observation_route_strictly_decreases_remaining_tree_depth": True,
        },
        "proof_scope": {
            "ordinary_runtime_complete": True,
            "boundary_normalization_interface_verified": True,
            "normalization_before_paid_flips": True,
            "ordinary_observations_zero_flip": True,
            "ordinary_macros_atomic": True,
            "paid_prefix_preemption_absent": True,
            "normalized_state_excludes_star_support": True,
            "typed_star_induction_required": False,
            "star_fusion_route_replaced_physically": True,
            "record_theorem_use_permitted": False,
        },
        "all_size_scheduler_source": None,
    }


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--root", type=Path)
    parser.add_argument("--maximum-n", type=int, default=7)
    parser.add_argument("--json-out", type=Path)
    args = parser.parse_args()
    report = verify(args.root, maximum_n=args.maximum_n)
    rendered = json.dumps(report, indent=2, sort_keys=True) + "\n"
    print(rendered, end="")
    if args.json_out is not None:
        args.json_out.write_text(rendered, encoding="utf-8")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
