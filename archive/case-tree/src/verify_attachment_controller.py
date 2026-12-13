#!/usr/bin/env python3
"""Integrity-check an attachment-controller workspace bundle.

This verifier does not import the workspace compiler, but it does reuse the
repository's semantic audit helpers and structural compiler. It regenerates
every tight exit, gap assignment and semantic row from the archived inputs,
then checks exact contents, censuses and fail-closed proof gates. It is an
artifact-integrity verifier, not an independent derivation of the semantics.
"""
from __future__ import annotations

import argparse
import csv
import json
from collections import Counter, defaultdict
from dataclasses import asdict
from itertools import product
from pathlib import Path
from typing import Any

from audit_cell_witnesses import (
    build_hypothetical,
    discharge_deep_single_letter,
    find_leaf_witness_proof,
    reverse_direction,
    subsumes,
)
from audit_full_coverage import collect_product_grid_audit
from audit_joint_products import collect_joint_product_audit
from audit_known_role_supports import collect_known_role_support_audit
from audit_observation_role_universe import (
    collect_observation_role_universe_audit,
)
from audit_surplus_successor import (
    SURPLUS,
    classify_successor_case,
    successor_state,
)
from audit_tree_coverage import collect_single_letter_audit
from compile_published_controller import compile_controller
from reconstruct_tree import refined_path
from verify_concrete_cut_lifting import verify as verify_concrete_cut_lifting
from verify_executable_coverage_routes import (
    verify as verify_executable_coverage_routes,
)
from verify_carried_merge_replay import verify as verify_carried_merge_replay
from verify_near_record_p2 import verify_file as verify_near_record_options
from verify_root_case_classifier import verify as verify_root_case_classifier
from verify_spectator_junctions import verify as verify_spectator_junctions
from verify_split_merge_repairs import verify as verify_split_merge_repairs
from verify_published_certificate import (
    EXPECTED_SHA256,
    EXPECTED_STAR_CASE,
    parse_certificate,
    read_certificate,
    verify_file as verify_certificate,
)

EXPECTED_COUNTS = {
    "tight_exits": 558,
    "gap_assignments": 44_288,
    "maximum_gaps_per_exit": 9,
    "dispatch_routes": 2_427,
    "root_dispatch_routes": 9,
    "explicit_child_routes": 2_418,
    "top_reveal_outcomes": 1_540,
    "top_reveal_exact_root_entailments": 1_540,
    "root_classifier_permutations_checked": 409_104,
    "root_classifier_nonterminal_stacks": 409_026,
    "executable_root_dispatch_routes": 9,
    "phase1_coverage_obligations": 4_386,
    "joint_class_routes": 11,
    "executable_coverage_edges": 4_397,
    "executable_coverage_dispatch_targets": 94,
    "executable_coverage_macro_targets": 4_271,
    "executable_coverage_root_targets": 32,
    "multi_letter_nodes": 31,
    "higher_dimensional_nodes": 10,
    "legacy_pairwise_product_routes": 352,
    "legacy_product_routes_outside_children": 15,
    "joint_product_support_strata": 36,
    "joint_product_coordinates": 614,
    "joint_product_realizations": 633,
    "joint_product_incompatible": 40,
    "joint_product_routes": 574,
    "joint_product_unresolved": 0,
    "joint_product_unresolved_by_node": {},
    "joint_product_route_kinds": {
        "child": 526,
        "mixed": 28,
        "witness": 20,
    },
    "known_role_support_nodes": 29,
    "known_role_support_alias_nodes": 7,
    "known_role_support_roles": 72,
    "known_role_support_subsets": 232,
    "known_role_support_coordinates": 2_670,
    "known_role_support_realizations": 5_353,
    "known_role_support_incompatible": 260,
    "known_role_support_routes": 2_410,
    "known_role_support_unresolved": 0,
    "known_role_support_route_kinds": {
        "child": 1_631,
        "mixed": 77,
        "witness": 702,
    },
    "observation_role_nodes": 128,
    "observation_role_templates": 171,
    "observation_role_components": 155,
    "observation_role_anchored_components": 128,
    "observation_role_free_components": 27,
    "observation_role_constructors": 171,
    "archived_macro_cut_boundaries": 15_915,
    "fully_named_macro_junctions": 11_217,
    "spectator_sensitive_macro_junctions": 4_698,
    "spectator_junction_branches": 67_136,
    "near_target_immediate_merge_redispatches": 16_326,
    "near_target_carried_merge_branches": 15_307,
    "near_target_carried_merge_transitions": 3_701,
    "near_target_carried_merge_signatures": 6_112,
    "archive_suffix_safe_carried_merges": 14_231,
    "archive_suffix_paying_carried_merges": 14_231,
    "later_cut_split_obstructions": 1_076,
    "later_cut_split_transitions": 607,
    "later_cut_split_signatures": 913,
    "split_early_redispatch_repairs": 905,
    "split_and_resume_repairs": 150,
    "split_archived_deficit_returns": 21,
    "split_archived_deficit_signatures": 17,
    "local_bond_coupling_cases": 4_376,
    "retained_options": 8,
}
EXPECTED_COVERAGE_KINDS = {
    "gap_elasticity": 4_284,
    "surplus": 32,
    "witness": 70,
}
EXPECTED_PRODUCT_KINDS = {
    "child": 320,
    "dependent": 2,
    "symmetry": 15,
    "witness": 15,
}
EXPECTED_DISPATCH_TAGS = {
    "coincidence_class": 19,
    "direct": 2_347,
    "gap_coincidence": 9,
    "rename": 47,
    "root_case": 9,
}
EXPECTED_PARTITIONS = {
    "macro_family": 4,
    "family_plus_visible_case": 7,
    "family_case_attachment": 19,
    "family_full_shape": 239,
    "family_endpoint_shape": 418,
    "family_exact_final_state": 502,
}
EXPECTED_CYCLE_COORDINATES = {
    "L=0,R=0": 250,
    "L=0,R=11": 307,
    "L=0,R=22": 1,
}
FAMILIES = {
    (1, -5, 6): "P1",
    (-2, -1, 6): "P2",
    (-1, -6, 12): "P1+P2",
    (-4, -2, 12): "2P2",
}
TRUE_GATES = {
    "archived_leaf_replay",
    "archived_macro_cut_boundaries_lifted",
    "spectator_junction_outcomes_enumerated",
    "spectator_immediate_redispatch_accounting_proved",
    "single_carried_merge_replay_enumerated",
    "split_merge_coupling_proved",
    "nested_accidental_merge_score_dominance_proved",
    "spectator_stable_macro_outcomes",
    "root_nine_case_lemma_imported",
    "root_coverage_independently_derived",
    "all_exit_to_entry_entailments",
    "phase1_coverage_routes_classified",
    "coverage_routes_embedded_as_executable_edges",
    "empty_positive_gap_expansion_complete",
    "retained_option_replay",
    "legacy_two_role_product_projection_recorded",
    "multi_letter_atomic_bonds_validated",
    "multi_letter_joint_coordinates_discharged",
    "multi_letter_parent_marginal_domains_complete",
    "multi_letter_known_role_support_products_complete",
    "multi_letter_positional_alias_dependence_eliminated",
    "multi_letter_joint_products_complete",
    "multi_letter_observation_schema_validated",
    "multi_letter_observation_role_universe_validated",
}
FALSE_GATES = {
    "historical_observation_generator_recovered",
    "controller_congruence",
    "induction_and_concrete_cut_lifting",
    "zero_flip_termination_rank",
    "ratio_graph_eligible",
}


class AttachmentBundleError(ValueError):
    """Raised when the semantic bundle is incomplete or inconsistent."""


def state_objects(state: str) -> tuple[str, ...]:
    return tuple(token for token in state.replace("|", " ").split() if token)


def node_id(name: str) -> str:
    return "-".join(refined_path(name))


def endpoint_kind(obj: str) -> str:
    if obj == "_":
        return "G"
    if "~" not in obj and "*" not in obj:
        return "S"
    left_named = obj[0].isupper()
    right_named = obj[-1].isupper()
    if left_named and right_named:
        return "LR"
    if left_named:
        return "L"
    if right_named:
        return "R"
    return "A"


def visible_case(state: str) -> str:
    cases = sorted(classify_successor_case(state_objects(state)))
    if len(cases) > 1:
        raise AttachmentBundleError(f"ambiguous visible evidence: {cases}")
    return cases[0] if cases else ""


def direct_attachment(state: str) -> str:
    objects = state_objects(state)
    pairs = [
        f"{endpoint_kind(left)}>{endpoint_kind(right)}"
        for left, right in zip(objects, objects[1:])
        if left != "_" and right != "_"
    ]
    if len(pairs) > 1:
        raise AttachmentBundleError(f"multiple direct attachments: {state}")
    return pairs[0] if pairs else "none"


def orientation_word(state: str) -> str:
    result = [
        kind
        for obj in state_objects(state)
        if (kind := endpoint_kind(obj)) in {"L", "R", "LR"}
    ]
    return ",".join(result) if result else "none"


def exact_exit(case: Any) -> dict[str, Any]:
    vector = (case.delta_blocks, case.delta_singletons, case.flips)
    family = FAMILIES.get(vector)
    if family is None:
        raise AttachmentBundleError(f"unknown tight family {case.name}: {vector}")
    objects = state_objects(case.states[-1])
    cycle_l = -(
        24 * case.delta_blocks + 18 * case.delta_singletons + 11 * case.flips
    )
    cycle_r = -case.delta_singletons - 5 * case.delta_blocks
    return {
        "exit_id": node_id(case.name),
        "leaf_name": case.name,
        "family": family,
        "section": refined_path(case.name)[0],
        "delta_blocks": case.delta_blocks,
        "delta_singletons": case.delta_singletons,
        "flips": case.flips,
        "published_surplus": -case.score_numerator,
        "exposure": cycle_r,
        "cycle_L": cycle_l,
        "cycle_R": cycle_r,
        "initial_state": case.states[0],
        "final_state": case.states[-1],
        "gap_count": objects.count("_"),
        "top_visibility": "anonymous_gap" if objects[0] == "_" else "singleton",
        "visible_root_case_evidence": visible_case(case.states[-1]),
        "direct_attachment": direct_attachment(case.states[-1]),
        "named_orientation_word": orientation_word(case.states[-1]),
        "shape_signature": "".join(
            "G" if obj == "_" else "B" if "~" in obj or "*" in obj else "S"
            for obj in objects
        ),
        "endpoint_signature": ",".join(endpoint_kind(obj) for obj in objects),
        "successor_kind": "proved_root_classifier_redispatch",
        "conservative_root_cases": "classified-at-runtime",
        "controller_edge_proved": True,
        "ratio_graph_eligible": False,
    }


def exact_gap_assignments(exit_row: dict[str, Any]) -> dict[str, dict[str, Any]]:
    objects = state_objects(exit_row["final_state"])
    gap_indices = [index for index, obj in enumerate(objects) if obj == "_"]
    result = {}
    for bits in product("EP", repeat=len(gap_indices)):
        assignment = dict(zip(gap_indices, bits))
        bit_text = "".join(bits)
        assignment_id = f"{exit_row['exit_id']}:{bit_text or '-'}"
        result[assignment_id] = {
            "assignment_id": assignment_id,
            "exit_id": exit_row["exit_id"],
            "gap_bits": bit_text,
            "resolved_shape": " ".join(
                "+" if obj == "_" else obj
                for index, obj in enumerate(objects)
                if obj != "_" or assignment[index] == "P"
            ),
            "leading_gap": (
                assignment.get(0, "none") if objects[0] == "_" else "none"
            ),
        }
    return result


def exact_top_outcomes(exit_row: dict[str, Any]) -> dict[str, dict[str, Any]]:
    exit_id = exit_row["exit_id"]
    objects = list(state_objects(exit_row["final_state"]))
    if objects[0] != "_":
        return {
            f"{exit_id}:anchored": {
                "outcome_id": f"{exit_id}:anchored",
                "exit_id": exit_id,
                "kind": "already_anchored",
                "guard": "visible top singleton",
                "target_pattern": " ".join(objects),
                "target_mode": "root",
                "root_classifier_proved": True,
                "exact_outer_mode_proved": True,
            }
        }
    remainder = objects[1:]
    suffix = " ".join(remainder)
    return {
        f"{exit_id}:gap-empty": {
            "outcome_id": f"{exit_id}:gap-empty",
            "exit_id": exit_id,
            "kind": "gap_empty",
            "guard": "leading elastic gap contains zero runs",
            "target_pattern": suffix,
            "target_mode": "root",
            "root_classifier_proved": True,
            "exact_outer_mode_proved": True,
        },
        f"{exit_id}:fresh-singleton": {
            "outcome_id": f"{exit_id}:fresh-singleton",
            "exit_id": exit_id,
            "kind": "fresh_singleton_top",
            "guard": "leading elastic gap starts with a singleton run",
            "target_pattern": "@S _ " + suffix,
            "target_mode": "root",
            "root_classifier_proved": True,
            "exact_outer_mode_proved": True,
        },
        f"{exit_id}:fresh-block": {
            "outcome_id": f"{exit_id}:fresh-block",
            "exit_id": exit_id,
            "kind": "fresh_block_top",
            "guard": "leading elastic gap starts with a nonsingleton run",
            "target_pattern": "@L~@R _ " + suffix,
            "target_mode": "root",
            "root_classifier_proved": True,
            "exact_outer_mode_proved": True,
        },
    }


def indexed(rows: list[dict[str, Any]], field: str) -> dict[str, dict[str, Any]]:
    result = {}
    for row in rows:
        key = row.get(field)
        if not isinstance(key, str) or not key:
            raise AttachmentBundleError(f"invalid {field}: {key!r}")
        if key in result:
            raise AttachmentBundleError(f"duplicate {field}: {key}")
        result[key] = row
    return result


def require_equal(label: str, actual: Any, expected: Any) -> None:
    if actual != expected:
        raise AttachmentBundleError(f"{label} changed: {actual!r} != {expected!r}")


def obligation_id(node: tuple[str, ...], letter: str, cell: tuple) -> str:
    return f"{'-'.join(node)}:{letter}:{json.dumps(cell, separators=(',', ':'))}"


def expected_dispatch_routes(controller: dict[str, Any]) -> list[dict[str, Any]]:
    induction_ids = {
        leaf["node_id"]
        for leaf in controller["leaves"]
        if leaf["kind"] == "induction"
    }
    rows = [
        {
            "route_id": f"root->{child}",
            "source_node": "root",
            "target_node": child,
            "route_kind": "root_case",
            "audit_tags": ["root_case"],
            "guard": f"GP-case-{child}",
            "executable": True,
        }
        for child in controller["root"]["children"]
    ]
    for node in controller["dispatch"]:
        aside = set(node["aside_children"])
        renamed = set(node["renamed_children"])
        coincidences = set(node["coincidence_children"])
        for child in node["children"]:
            tags = [
                tag
                for tag, members in (
                    ("coincidence_class", aside),
                    ("rename", renamed),
                    ("gap_coincidence", coincidences),
                )
                if child in members
            ]
            if child in induction_ids:
                route_kind = "induction"
            elif child in aside:
                route_kind = "coincidence_class"
            elif child in renamed:
                route_kind = "rename"
            elif child in coincidences:
                route_kind = "gap_coincidence"
            else:
                route_kind = "direct"
            rows.append(
                {
                    "route_id": f"{node['node_id']}->{child}",
                    "source_node": node["node_id"],
                    "target_node": child,
                    "route_kind": route_kind,
                    "audit_tags": tags or ["direct"],
                    "guard": "audited-child-pattern",
                    "executable": child not in induction_ids,
                }
            )
    return rows


def expected_coverage_routes(
    certificate: Path,
) -> tuple[list[dict[str, Any]], list[dict[str, Any]]]:
    """Regenerate coverage rows without importing the workspace compiler."""
    grid = collect_single_letter_audit(certificate)
    deep = discharge_deep_single_letter(grid)
    if deep.unresolved:
        raise AttachmentBundleError("deep coverage became unresolved")
    rows: list[dict[str, Any]] = []
    for node, letter, cell in deep.elastic:
        floating = cell[:3] + ("float",) if cell[0] == "gap" else cell
        rows.append(
            {
                "obligation_id": obligation_id(node, letter, cell),
                "layer": "deep_single_letter",
                "source_node": "-".join(node),
                "observed": letter,
                "cell": json.dumps(cell, separators=(",", ":")),
                "route_kind": "gap_elasticity",
                "target": "same-node:floating-cell",
                "evidence": json.dumps(floating, separators=(",", ":")),
                "letter_mapping": {},
                "executable": False,
            }
        )
    for node, letter, cell, direction, leaf in deep.witnessed:
        parent = tuple(obj.replace("#1", "I") for obj in grid.skeleton[node])
        hypothetical = build_hypothetical(parent, letter, cell)
        proof = hypothetical and find_leaf_witness_proof(grid.by_path, hypothetical)
        if proof is None or proof[:2] != (direction, leaf):
            raise AttachmentBundleError("deep witness proof changed")
        rows.append(
            {
                "obligation_id": obligation_id(node, letter, cell),
                "layer": "deep_single_letter",
                "source_node": "-".join(node),
                "observed": letter,
                "cell": json.dumps(cell, separators=(",", ":")),
                "route_kind": "witness",
                "target": "-".join(leaf),
                "evidence": direction,
                "letter_mapping": proof[2],
                "executable": False,
            }
        )

    digit_obligations = [
        obligation for obligation in grid.obligations if len(obligation[0]) == 2
    ]
    discharged: dict[tuple, dict[str, Any]] = {}
    pending = []
    for node, letter, cell in digit_obligations:
        parent = tuple(obj.replace("#1", "I") for obj in grid.skeleton[node])
        hypothetical = build_hypothetical(parent, letter, cell)
        obligation = (node, letter, cell)
        if hypothetical is None:
            pending.append(obligation)
            continue
        post = successor_state(node[0], hypothetical)
        cases = sorted(classify_successor_case(post) & SURPLUS) if post else []
        if cases:
            discharged[obligation] = {
                "obligation_id": obligation_id(node, letter, cell),
                "layer": "successor_digit",
                "source_node": "-".join(node),
                "observed": letter,
                "cell": json.dumps(cell, separators=(",", ":")),
                "route_kind": "surplus",
                "target": "root-case:" + ",".join(cases),
                "evidence": "baseline debt covered, then continue at " + " ".join(post),
                "letter_mapping": {},
                "executable": False,
            }
            continue
        witness = find_leaf_witness_proof(grid.by_path, hypothetical)
        if witness is not None:
            direction, leaf, mapping = witness
            discharged[obligation] = {
                "obligation_id": obligation_id(node, letter, cell),
                "layer": "successor_digit",
                "source_node": "-".join(node),
                "observed": letter,
                "cell": json.dumps(cell, separators=(",", ":")),
                "route_kind": "witness",
                "target": "-".join(leaf),
                "evidence": direction,
                "letter_mapping": mapping,
                "executable": False,
            }
            continue
        pending.append(obligation)

    jointly = {
        obligation
        for obligation in grid.jointly_discharged
        if len(obligation[0]) == 2
    }
    for node, letter, cell in pending:
        floating = cell[:3] + ("float",) if cell[0] == "gap" else cell
        floating_obligation = (node, letter, floating)
        if not (
            floating in grid.grids[node][3]
            or floating_obligation in jointly
            or floating_obligation in discharged
        ):
            raise AttachmentBundleError("digit coverage became unresolved")
        discharged[(node, letter, cell)] = {
            "obligation_id": obligation_id(node, letter, cell),
            "layer": "successor_digit",
            "source_node": "-".join(node),
            "observed": letter,
            "cell": json.dumps(cell, separators=(",", ":")),
            "route_kind": "gap_elasticity",
            "target": "same-node:floating-cell",
            "evidence": json.dumps(floating, separators=(",", ":")),
            "letter_mapping": {},
            "executable": False,
        }
    rows.extend(discharged.values())
    rows.sort(key=lambda row: row["obligation_id"])

    joint_rows = [
        {
            "obligation_id": obligation_id(node, letter, cell),
            "layer": "joint_digit_class",
            "source_node": "-".join(node),
            "observed": letter,
            "cell": json.dumps(cell, separators=(",", ":")),
            "route_kind": "joint_class",
            "target": "sibling-digit-group",
            "evidence": "cell occurs under at least one sibling digit class",
            "letter_mapping": {},
            "executable": False,
        }
        for node, letter, cell in sorted(grid.jointly_discharged)
    ]
    return rows, joint_rows


def verify_bundle(
    bundle: dict[str, Any],
    certificate: Path,
    near_record_options: Path,
) -> dict[str, Any]:
    # Normalize tuples from in-process compiler calls to the JSON schema that
    # the command-line verifier receives.
    bundle = json.loads(json.dumps(bundle))
    archive = verify_certificate(certificate)
    cut_lift_report = verify_concrete_cut_lifting(certificate)
    spectator_report = verify_spectator_junctions(certificate)
    carried_replay_report = verify_carried_merge_replay(certificate)
    split_repair_report = verify_split_merge_repairs(certificate)
    executable_coverage_report = verify_executable_coverage_routes(certificate)
    root_case_report = verify_root_case_classifier()
    controller = compile_controller(certificate)
    require_equal("schema version", bundle.get("schema_version"), 1)
    require_equal("source SHA-256", bundle.get("source", {}).get("sha256"), EXPECTED_SHA256)

    cases = parse_certificate(read_certificate(certificate).decode("ascii"))
    expected_exits = {
        row["exit_id"]: row
        for case in cases
        if case.score_numerator == 0
        for row in (exact_exit(case),)
    }
    actual_exits = indexed(bundle.get("tight_exits", []), "exit_id")
    require_equal("tight exit ID set", set(actual_exits), set(expected_exits))
    for exit_id, expected in expected_exits.items():
        require_equal(f"tight exit {exit_id}", actual_exits[exit_id], expected)

    expected_assignments = {}
    expected_top = {}
    for exit_row in expected_exits.values():
        expected_assignments.update(exact_gap_assignments(exit_row))
        expected_top.update(exact_top_outcomes(exit_row))
    actual_assignments = indexed(bundle.get("gap_assignments", []), "assignment_id")
    require_equal("gap assignment ID set", set(actual_assignments), set(expected_assignments))
    for assignment_id, expected in expected_assignments.items():
        require_equal(
            f"gap assignment {assignment_id}",
            actual_assignments[assignment_id],
            expected,
        )
    actual_top = indexed(bundle.get("top_reveal_outcomes", []), "outcome_id")
    require_equal("top outcome ID set", set(actual_top), set(expected_top))
    for outcome_id, expected in expected_top.items():
        require_equal(f"top outcome {outcome_id}", actual_top[outcome_id], expected)

    expected_root_classifier = {
        "minimum_size": root_case_report["minimum_size"],
        "maximum_size": root_case_report["maximum_size"],
        "permutation_count": root_case_report["permutations"],
        "terminal_count": root_case_report["terminal"],
        "nonterminal_count": root_case_report["nonterminal"],
        "case_counts": [
            [case, root_case_report[f"case_{case}"]]
            for case in range(1, 10)
        ],
        "all_cases_reached": True,
        "classification_total": True,
        "classification_unique": True,
        "source_decision_tree_encoded": True,
        "failures": [],
    }
    require_equal(
        "root case classifier",
        bundle.get("root_case_classifier"),
        expected_root_classifier,
    )

    counts = bundle.get("counts", {})
    for field, expected in EXPECTED_COUNTS.items():
        require_equal(f"count {field}", counts.get(field), expected)
    require_equal(
        "coverage route kinds",
        counts.get("coverage_route_kinds"),
        EXPECTED_COVERAGE_KINDS,
    )
    require_equal(
        "product route kinds",
        counts.get("legacy_product_route_kinds"),
        EXPECTED_PRODUCT_KINDS,
    )
    require_equal(
        "dispatch audit tags",
        counts.get("dispatch_audit_tags"),
        EXPECTED_DISPATCH_TAGS,
    )
    require_equal(
        "candidate partition census",
        counts.get("candidate_partition_modes"),
        EXPECTED_PARTITIONS,
    )
    require_equal(
        "tight cycle coordinates",
        counts.get("tight_cycle_coordinates"),
        EXPECTED_CYCLE_COORDINATES,
    )

    coverage = indexed(bundle.get("coverage_routes", []), "obligation_id")
    expected_coverage, expected_joint = expected_coverage_routes(certificate)
    expected_coverage_by_id = indexed(expected_coverage, "obligation_id")
    require_equal("coverage row count", len(coverage), 4_386)
    require_equal(
        "coverage row kinds",
        dict(sorted(Counter(row["route_kind"] for row in coverage.values()).items())),
        EXPECTED_COVERAGE_KINDS,
    )
    if any(row.get("executable") is not False for row in coverage.values()):
        raise AttachmentBundleError("a classified coverage route is marked executable")
    if any(
        (row["route_kind"] == "witness") != bool(row.get("letter_mapping"))
        for row in coverage.values()
    ):
        raise AttachmentBundleError("coverage witness mappings are incomplete")
    require_equal("coverage route contents", coverage, expected_coverage_by_id)

    joint = indexed(bundle.get("joint_class_routes", []), "obligation_id")
    expected_joint_by_id = indexed(expected_joint, "obligation_id")
    require_equal("joint-class row count", len(joint), 11)
    if any(row.get("executable") is not False for row in joint.values()):
        raise AttachmentBundleError("a joint-class route is marked executable")
    if any(row.get("letter_mapping") != {} for row in joint.values()):
        raise AttachmentBundleError("a joint-class route has a spurious witness map")
    require_equal("joint-class route contents", joint, expected_joint_by_id)

    executable_edges = indexed(
        bundle.get("executable_coverage_edges", []),
        "obligation_id",
    )
    classified = {**coverage, **joint}
    require_equal(
        "executable coverage edge IDs",
        set(executable_edges),
        set(classified),
    )
    grid = collect_single_letter_audit(certificate)
    nodes_by_id = {
        "-".join(path): path for path in grid.skeleton
    }
    induction_id = "-".join(refined_path(EXPECTED_STAR_CASE))
    route_kinds = {
        "gap_elasticity": "gap_elasticity",
        "witness": "global_witness",
        "surplus": "surplus_redispatch",
        "joint_class": "joint_global_witness",
    }
    for edge_id, row in executable_edges.items():
        source = classified[edge_id]
        require_equal(
            f"executable edge {edge_id} source",
            row["source_node"],
            source["source_node"],
        )
        require_equal(
            f"executable edge {edge_id} route kind",
            row["route_kind"],
            route_kinds[source["route_kind"]],
        )
        if row.get("zero_flip") is not True:
            raise AttachmentBundleError(f"coverage edge {edge_id} is not zero-flip")
        if row.get("entailment_proved") is not True:
            raise AttachmentBundleError(
                f"coverage edge {edge_id} lacks an entailment proof"
            )
        target_id = row["target_id"]
        target_kind = row["target_kind"]
        if target_id == induction_id:
            raise AttachmentBundleError(
                f"coverage edge {edge_id} enters the induction leaf"
            )
        if target_kind == "root_case":
            require_equal(
                f"coverage edge {edge_id} root target",
                source["target"],
                f"root-case:{target_id}",
            )
            if row.get("letter_mapping") != []:
                raise AttachmentBundleError(
                    f"root redispatch {edge_id} has a letter mapping"
                )
            continue
        if target_id not in nodes_by_id:
            raise AttachmentBundleError(
                f"coverage edge {edge_id} has missing target {target_id}"
            )
        target = nodes_by_id[target_id]
        expected_kind = "macro_leaf" if target in grid.by_path else "dispatch_node"
        require_equal(
            f"coverage edge {edge_id} target kind",
            target_kind,
            expected_kind,
        )
        source_node = tuple(source["source_node"].split("-"))
        parent = tuple(
            obj.replace("#1", "I") for obj in grid.skeleton[source_node]
        )
        hypothetical = build_hypothetical(
            parent,
            source["observed"],
            tuple(json.loads(source["cell"])),
        )
        if hypothetical is None:
            raise AttachmentBundleError(
                f"coverage edge {edge_id} has no concrete guard"
            )
        candidate = (
            reverse_direction(hypothetical)
            if row["guard"].startswith("reversed")
            else hypothetical
        )
        mapping = subsumes(grid.skeleton[target], candidate)
        if mapping is None:
            raise AttachmentBundleError(
                f"coverage edge {edge_id} target does not entail its guard"
            )
        require_equal(
            f"coverage edge {edge_id} letter mapping",
            row.get("letter_mapping"),
            [list(item) for item in sorted(mapping.items())],
        )

    products = indexed(bundle.get("legacy_product_routes", []), "route_id")
    expected_products = indexed(
        json.loads(
            json.dumps(
                [asdict(row) for row in collect_product_grid_audit(certificate).routes]
            )
        ),
        "route_id",
    )
    require_equal("product row count", len(products), 352)
    require_equal(
        "product row kinds",
        dict(sorted(Counter(row["route_kind"] for row in products.values()).items())),
        EXPECTED_PRODUCT_KINDS,
    )
    if any(row.get("executable") is not False for row in products.values()):
        raise AttachmentBundleError("a legacy product route is marked executable")
    if any(
        (row["route_kind"] == "witness") != bool(row.get("letter_mapping"))
        for row in products.values()
    ):
        raise AttachmentBundleError("legacy product witness mappings are incomplete")
    require_equal("legacy product route contents", products, expected_products)

    joint_products = indexed(bundle.get("joint_product_routes", []), "route_id")
    regenerated_joint_audit = collect_joint_product_audit(certificate)
    expected_joint_products = indexed(
        json.loads(
            json.dumps([asdict(row) for row in regenerated_joint_audit.routes])
        ),
        "route_id",
    )
    require_equal("joint product row count", len(joint_products), 574)
    require_equal(
        "joint product route kinds",
        dict(
            sorted(
                Counter(
                    row["route_kind"] for row in joint_products.values()
                ).items()
            )
        ),
        EXPECTED_COUNTS["joint_product_route_kinds"],
    )
    if any(row.get("executable") is not False for row in joint_products.values()):
        raise AttachmentBundleError("a joint product route is marked executable")
    require_equal(
        "joint product route contents",
        joint_products,
        expected_joint_products,
    )

    known_supports = indexed(
        bundle.get("known_role_support_routes", []),
        "route_id",
    )
    regenerated_known_support_audit = collect_known_role_support_audit(
        certificate
    )
    expected_known_supports = indexed(
        json.loads(
            json.dumps(
                [
                    asdict(row)
                    for row in regenerated_known_support_audit.routes
                ]
            )
        ),
        "route_id",
    )
    require_equal("known-role support row count", len(known_supports), 2_410)
    require_equal(
        "known-role support route kinds",
        dict(
            sorted(
                Counter(
                    row["route_kind"] for row in known_supports.values()
                ).items()
            )
        ),
        EXPECTED_COUNTS["known_role_support_route_kinds"],
    )
    if any(
        row.get("executable") is not False
        for row in known_supports.values()
    ):
        raise AttachmentBundleError(
            "a known-role support route is marked executable"
        )
    require_equal(
        "known-role support route contents",
        known_supports,
        expected_known_supports,
    )

    regenerated_role_universe = collect_observation_role_universe_audit(
        certificate,
        support_audit=regenerated_known_support_audit,
    )
    if not regenerated_role_universe.complete:
        raise AttachmentBundleError(
            "constructed observation-role universe is incomplete"
        )
    expected_constructors = json.loads(
        json.dumps(
            [asdict(row) for row in regenerated_role_universe.constructors]
        )
    )
    require_equal(
        "observation role constructor contents",
        bundle.get("observation_role_constructors", []),
        expected_constructors,
    )

    dispatch = indexed(bundle.get("dispatch_routes", []), "route_id")
    expected_dispatch = indexed(expected_dispatch_routes(controller), "route_id")
    require_equal("dispatch row count", len(dispatch), 2_427)
    actual_dispatch_tags = Counter(
        tag for row in dispatch.values() for tag in row.get("audit_tags", [])
    )
    require_equal(
        "dispatch row audit tags",
        dict(sorted(actual_dispatch_tags.items())),
        EXPECTED_DISPATCH_TAGS,
    )
    paths = [refined_path(case.name) for case in cases]
    children: dict[tuple[str, ...], set[tuple[str, ...]]] = defaultdict(set)
    for path in paths:
        for depth in range(1, len(path)):
            children[path[:depth]].add(path[: depth + 1])
    expected_dispatch_ids = {f"root->{case}" for case in "123456789"}
    expected_dispatch_ids.update(
        f"{'-'.join(parent)}->{'-'.join(child)}"
        for parent, child_paths in children.items()
        for child in child_paths
    )
    require_equal("dispatch route ID set", set(dispatch), expected_dispatch_ids)
    require_equal("dispatch route contents", dispatch, expected_dispatch)
    root_routes = [row for row in dispatch.values() if row["source_node"] == "root"]
    if len(root_routes) != 9 or any(
        row.get("executable") is not True for row in root_routes
    ):
        raise AttachmentBundleError(
            "root routes must remain executable under the proved classifier"
        )
    induction = dispatch.get("9-1-c->9-1-c-p")
    if induction is None or induction.get("route_kind") != "induction":
        raise AttachmentBundleError("typed induction route missing")
    if induction.get("executable") is not False:
        raise AttachmentBundleError("induction route incorrectly marked executable")

    try:
        verify_near_record_options(near_record_options)
    except (AssertionError, ValueError) as error:
        raise AttachmentBundleError(
            f"retained option replay failed: {error}"
        ) from error
    with near_record_options.open(newline="") as handle:
        cracked = [
            row
            for row in csv.DictReader(handle, delimiter="\t")
            if row["status"] == "cracked"
        ]
    expected_options = {}
    for row in cracked:
        vector = (
            int(row["delta_blocks"]),
            int(row["delta_singletons"]),
            int(row["depth"]),
        )
        kinds = {(-2, -1, 5): "ready_P2", (-1, -3, 7): "Q7"}
        if vector not in kinds:
            raise AttachmentBundleError(f"unexpected retained option vector: {vector}")
        kind = kinds[vector]
        option_id = f"{kind}:{row['name']}"
        expected_options[option_id] = {
            "option_id": option_id,
            "entry_leaf": row["name"],
            "kind": kind,
            "flips": int(row["depth"]),
            "cuts": row["cuts"],
            "delta_blocks": int(row["delta_blocks"]),
            "delta_singletons": int(row["delta_singletons"]),
            "replay_verified": True,
            "successor_entailment_proved": False,
        }
    options = indexed(bundle.get("retained_options", []), "option_id")
    require_equal("retained option IDs", set(options), set(expected_options))
    for option_id, expected in expected_options.items():
        require_equal(f"retained option {option_id}", options[option_id], expected)

    gates = bundle.get("proof_gates", {})
    require_equal("proof gate names", set(gates), TRUE_GATES | FALSE_GATES)
    for gate in TRUE_GATES:
        require_equal(f"proof gate {gate}", gates[gate], True)
    for gate in FALSE_GATES:
        require_equal(f"proof gate {gate}", gates[gate], False)

    family_counts = Counter(row["family"] for row in actual_exits.values())
    top_counts = Counter(row["top_visibility"] for row in actual_exits.values())
    cycle_counts = Counter(
        (row["cycle_L"], row["cycle_R"]) for row in actual_exits.values()
    )
    require_equal(
        "tight family census",
        family_counts,
        Counter({"P2": 302, "P1": 250, "P1+P2": 5, "2P2": 1}),
    )
    require_equal(
        "top visibility census",
        top_counts,
        Counter({"anonymous_gap": 491, "singleton": 67}),
    )
    require_equal(
        "cycle coordinate census",
        cycle_counts,
        Counter({(0, 11): 307, (0, 0): 250, (0, 22): 1}),
    )
    def partition_count(fields: tuple[str, ...]) -> int:
        return len(
            {
                tuple(row[field] for field in fields)
                for row in actual_exits.values()
            }
        )

    actual_partitions = {
        "macro_family": partition_count(("family",)),
        "family_plus_visible_case": partition_count(
            ("family", "visible_root_case_evidence")
        ),
        "family_case_attachment": partition_count(
            ("family", "visible_root_case_evidence", "direct_attachment")
        ),
        "family_full_shape": partition_count(("family", "shape_signature")),
        "family_endpoint_shape": partition_count(
            ("family", "endpoint_signature")
        ),
        "family_exact_final_state": partition_count(("family", "final_state")),
    }
    require_equal("regenerated partition census", actual_partitions, EXPECTED_PARTITIONS)

    return {
        "verified": True,
        "source_sha256": archive["sha256"],
        "tight_exits": len(actual_exits),
        "gap_assignments": len(actual_assignments),
        "semantic_routes": len(dispatch) + len(coverage) + len(joint),
        "executable_coverage_edges": executable_coverage_report[
            "typed_edges"
        ],
        "legacy_product_projections": len(products),
        "joint_product_routes": len(joint_products),
        "known_role_support_routes": len(known_supports),
        "observation_role_constructors": len(expected_constructors),
        "archived_macro_cut_boundaries": cut_lift_report[
            "maximal_run_boundary_cuts"
        ],
        "spectator_junction_branches": spectator_report["branches"],
        "near_target_carried_merge_branches": spectator_report[
            "target_carry"
        ],
        "archive_suffix_paying_carried_merges": carried_replay_report[
            "archive_suffix_pays"
        ],
        "later_cut_split_obstructions": carried_replay_report[
            "split_obstructions"
        ],
        "split_early_redispatch_repairs": split_repair_report[
            "early_redispatch"
        ],
        "split_and_resume_repairs": split_repair_report["split_resume"],
        "split_archived_deficit_returns": split_repair_report["residual"],
        "local_bond_coupling_cases": split_repair_report[
            "local_coupling_cases"
        ],
        "top_reveal_outcomes": len(actual_top),
        "top_reveal_exact_root_entailments": sum(
            row["exact_outer_mode_proved"] for row in actual_top.values()
        ),
        "root_classifier_permutations_checked": root_case_report[
            "permutations"
        ],
        "ratio_graph_eligible": False,
    }


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("bundle", type=Path)
    parser.add_argument(
        "--certificate",
        type=Path,
        default=Path("data/published_18_11_certificate.txt.gz"),
    )
    parser.add_argument(
        "--near-record-options",
        type=Path,
        default=Path("data/near_record_p2_probe.tsv"),
    )
    args = parser.parse_args()
    bundle = json.loads(args.bundle.read_text(encoding="utf-8"))
    report = verify_bundle(bundle, args.certificate, args.near_record_options)
    print(json.dumps(report, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
