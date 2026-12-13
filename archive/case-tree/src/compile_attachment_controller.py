#!/usr/bin/env python3
"""Compile the attachment-renewal workspace.

This is the fail-closed bridge between the audited published controller and an
attachment-aware recurrent quotient.  It spans every tight macro exit, every
empty/positive interpretation of its elastic gaps, the complete phase-1
coverage-obligation corpus, and every retained near-record option.

The historical first-two-role projection is preserved for comparison. Separate
bounded audits form the observed all-role products, a conservative product over
every known raw-role subset, and a constructed maximal-run-endpoint observation
language. They remain fail-closed on any unresolved coordinate or role type.

The output is deliberately not a ratio graph.  A ratio graph becomes eligible
only after the remaining exit-to-entry entailments, controller congruence,
induction, and termination gates are proved.
"""
from __future__ import annotations

import argparse
import csv
import json
from collections import Counter
from dataclasses import asdict, dataclass
from itertools import product
from pathlib import Path
from typing import Any, Iterable

from audit_cell_witnesses import (
    build_hypothetical,
    discharge_deep_single_letter,
    find_leaf_witness_proof,
)
from audit_carried_merge_replay import collect_carried_merge_replay_audit
from audit_concrete_cut_lifting import collect_cut_lift_audit
from audit_executable_coverage_routes import collect_executable_coverage_audit
from audit_full_coverage import collect_product_grid_audit
from audit_joint_products import collect_joint_product_audit
from audit_known_role_supports import collect_known_role_support_audit
from audit_observation_marginals import collect_observation_marginal_audit
from audit_observation_role_universe import (
    collect_observation_role_universe_audit,
)
from audit_root_case_classifier import collect_root_case_audit
from audit_spectator_junctions import collect_spectator_junction_audit
from audit_split_merge_repairs import collect_split_repair_audit
from audit_surplus_successor import (
    SURPLUS,
    classify_successor_case,
    successor_state,
)
from audit_tree_coverage import collect_single_letter_audit
from compile_published_controller import compile_controller
from verify_near_record_p2 import verify_file as verify_near_record_options

P1 = (1, -5, 6)
P2 = (-2, -1, 6)
P1_P2 = (-1, -6, 12)
TWO_P2 = (-4, -2, 12)
FAMILIES = {
    P1: "P1",
    P2: "P2",
    P1_P2: "P1+P2",
    TWO_P2: "2P2",
}

EXPECTED_TIGHT_EXITS = 558
EXPECTED_GAP_ASSIGNMENTS = 44_288
EXPECTED_MAXIMUM_GAPS = 9
EXPECTED_PHASE1_OBLIGATIONS = 4_386
EXPECTED_EXPLICIT_CHILD_ROUTES = 2_418
EXPECTED_ROOT_ROUTES = 9
EXPECTED_JOINT_CLASS_ROUTES = 11
EXPECTED_PRODUCT_ROUTES = 352
EXPECTED_PRODUCT_ROUTE_KINDS = {
    "child": 320,
    "dependent": 2,
    "symmetry": 15,
    "witness": 15,
}
EXPECTED_JOINT_PRODUCT_STRATA = 36
EXPECTED_JOINT_PRODUCT_COORDINATES = 614
EXPECTED_JOINT_PRODUCT_REALIZATIONS = 633
EXPECTED_JOINT_PRODUCT_INCOMPATIBLE = 40
EXPECTED_JOINT_PRODUCT_ROUTES = 574
EXPECTED_JOINT_PRODUCT_UNRESOLVED = 0
EXPECTED_JOINT_PRODUCT_UNRESOLVED_BY_NODE: dict[str, int] = {}
EXPECTED_JOINT_PRODUCT_ROUTE_KINDS = {
    "child": 526,
    "mixed": 28,
    "witness": 20,
}
EXPECTED_KNOWN_SUPPORT_CENSUS = {
    "nodes": 29,
    "alias_nodes": 7,
    "roles": 72,
    "supports": 232,
    "coordinates": 2_670,
    "realizations": 5_353,
    "incompatible": 260,
    "routes": 2_410,
    "unresolved": 0,
    "route_kinds": {"child": 1_631, "mixed": 77, "witness": 702},
}
EXPECTED_TOP_REVEAL_OUTCOMES = 1_540
EXPECTED_DEEP_ELASTIC = 4_284
EXPECTED_DEEP_WITNESS = 28
EXPECTED_DIGIT_ROUTES = {"surplus": 32, "witness": 42}
EXPECTED_READY_OPTIONS = 6
EXPECTED_Q7_OPTIONS = 2
ROOT_CASES = tuple(str(index) for index in range(1, 10))


@dataclass(frozen=True, slots=True)
class TightExit:
    exit_id: str
    leaf_name: str
    family: str
    section: str
    delta_blocks: int
    delta_singletons: int
    flips: int
    published_surplus: int
    exposure: int
    cycle_L: int
    cycle_R: int
    initial_state: str
    final_state: str
    gap_count: int
    top_visibility: str
    visible_root_case_evidence: str
    direct_attachment: str
    named_orientation_word: str
    shape_signature: str
    endpoint_signature: str
    successor_kind: str
    conservative_root_cases: str
    controller_edge_proved: bool
    ratio_graph_eligible: bool


@dataclass(frozen=True, slots=True)
class GapAssignment:
    assignment_id: str
    exit_id: str
    gap_bits: str
    resolved_shape: str
    leading_gap: str


@dataclass(frozen=True, slots=True)
class CoverageRoute:
    obligation_id: str
    layer: str
    source_node: str
    observed: str
    cell: str
    route_kind: str
    target: str
    evidence: str
    letter_mapping: dict[str, str]
    executable: bool


@dataclass(frozen=True, slots=True)
class DispatchRoute:
    route_id: str
    source_node: str
    target_node: str
    route_kind: str
    audit_tags: tuple[str, ...]
    guard: str
    executable: bool


@dataclass(frozen=True, slots=True)
class TopRevealOutcome:
    outcome_id: str
    exit_id: str
    kind: str
    guard: str
    target_pattern: str
    target_mode: str
    root_classifier_proved: bool
    exact_outer_mode_proved: bool


@dataclass(frozen=True, slots=True)
class RetainedOption:
    option_id: str
    entry_leaf: str
    kind: str
    flips: int
    cuts: str
    delta_blocks: int
    delta_singletons: int
    replay_verified: bool
    successor_entailment_proved: bool


def state_objects(state: str) -> tuple[str, ...]:
    return tuple(item for item in state.replace("|", " ").split() if item)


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
        raise ValueError(f"ambiguous visible root-case evidence: {cases}")
    return cases[0] if cases else ""


def direct_attachment(state: str) -> str:
    objects = state_objects(state)
    pairs = [
        f"{endpoint_kind(left)}>{endpoint_kind(right)}"
        for left, right in zip(objects, objects[1:])
        if left != "_" and right != "_"
    ]
    if len(pairs) > 1:
        raise ValueError(f"tight exit has multiple direct attachments: {state}")
    return pairs[0] if pairs else "none"


def named_orientation_word(state: str) -> str:
    orientations = [
        kind
        for obj in state_objects(state)
        if (kind := endpoint_kind(obj)) in {"L", "R", "LR"}
    ]
    return ",".join(orientations) if orientations else "none"


def shape_signature(state: str) -> str:
    return "".join(
        "G" if obj == "_" else "B" if "~" in obj or "*" in obj else "S"
        for obj in state_objects(state)
    )


def endpoint_signature(state: str) -> str:
    return ",".join(endpoint_kind(obj) for obj in state_objects(state))


def tight_exits(bundle: dict[str, Any]) -> tuple[TightExit, ...]:
    rows: list[TightExit] = []
    for leaf in bundle["leaves"]:
        if int(leaf["score_numerator"]) != 0:
            continue
        vector = (
            int(leaf["delta_blocks"]),
            int(leaf["delta_singletons"]),
            int(leaf["flips"]),
        )
        family = FAMILIES.get(vector)
        if family is None:
            raise ValueError(f"unknown tight vector at {leaf['node_id']}: {vector}")
        objects = state_objects(leaf["final_state"])
        evidence = visible_case(leaf["final_state"])
        cycle_l = -(24 * vector[0] + 18 * vector[1] + 11 * vector[2])
        cycle_r = -vector[1] - 5 * vector[0]
        rows.append(
            TightExit(
                exit_id=leaf["node_id"],
                leaf_name=leaf["name"],
                family=family,
                section=leaf["section"],
                delta_blocks=vector[0],
                delta_singletons=vector[1],
                flips=vector[2],
                published_surplus=0,
                exposure=cycle_r,
                cycle_L=cycle_l,
                cycle_R=cycle_r,
                initial_state=leaf["initial_state"],
                final_state=leaf["final_state"],
                gap_count=objects.count("_"),
                top_visibility=("anonymous_gap" if objects[0] == "_" else "singleton"),
                visible_root_case_evidence=evidence,
                direct_attachment=direct_attachment(leaf["final_state"]),
                named_orientation_word=named_orientation_word(leaf["final_state"]),
                shape_signature=shape_signature(leaf["final_state"]),
                endpoint_signature=endpoint_signature(leaf["final_state"]),
                successor_kind="proved_root_classifier_redispatch",
                conservative_root_cases="classified-at-runtime",
                controller_edge_proved=True,
                ratio_graph_eligible=False,
            )
        )
    result = tuple(sorted(rows, key=lambda row: row.exit_id))
    if len(result) != EXPECTED_TIGHT_EXITS:
        raise ValueError(f"tight exit census changed: {len(result)}")
    return result


def expand_gaps(exits: Iterable[TightExit]) -> tuple[GapAssignment, ...]:
    rows: list[GapAssignment] = []
    for exit_row in exits:
        objects = state_objects(exit_row.final_state)
        gaps = [index for index, obj in enumerate(objects) if obj == "_"]
        for bits in product("EP", repeat=len(gaps)):
            assignment = dict(zip(gaps, bits))
            resolved = [
                "+" if obj == "_" else obj
                for index, obj in enumerate(objects)
                if obj != "_" or assignment[index] == "P"
            ]
            bit_text = "".join(bits)
            rows.append(
                GapAssignment(
                    assignment_id=f"{exit_row.exit_id}:{bit_text or '-'}",
                    exit_id=exit_row.exit_id,
                    gap_bits=bit_text,
                    resolved_shape=" ".join(resolved),
                    leading_gap=(
                        assignment.get(0, "none") if objects[0] == "_" else "none"
                    ),
                )
            )
    result = tuple(rows)
    if len(result) != EXPECTED_GAP_ASSIGNMENTS:
        raise ValueError(f"gap assignment census changed: {len(result)}")
    return result


def dispatch_routes(bundle: dict[str, Any]) -> tuple[DispatchRoute, ...]:
    induction_ids = {
        leaf["node_id"] for leaf in bundle["leaves"] if leaf["kind"] == "induction"
    }
    rows = [
        DispatchRoute(
            route_id=f"root->{child}",
            source_node="root",
            target_node=child,
            route_kind="root_case",
            audit_tags=("root_case",),
            guard=f"GP-case-{child}",
            executable=True,
        )
        for child in bundle["root"]["children"]
    ]
    for node in bundle["dispatch"]:
        aside = set(node["aside_children"])
        renamed = set(node["renamed_children"])
        coincidences = set(node["coincidence_children"])
        for child in node["children"]:
            tags = tuple(
                tag
                for tag, members in (
                    ("coincidence_class", aside),
                    ("rename", renamed),
                    ("gap_coincidence", coincidences),
                )
                if child in members
            )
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
                DispatchRoute(
                    route_id=f"{node['node_id']}->{child}",
                    source_node=node["node_id"],
                    target_node=child,
                    route_kind=route_kind,
                    audit_tags=tags or ("direct",),
                    guard="audited-child-pattern",
                    executable=child not in induction_ids,
                )
            )
    result = tuple(rows)
    explicit = [row for row in result if row.source_node != "root"]
    if len(explicit) != EXPECTED_EXPLICIT_CHILD_ROUTES:
        raise ValueError(f"explicit child route census changed: {len(explicit)}")
    roots = [row for row in result if row.source_node == "root"]
    if len(roots) != EXPECTED_ROOT_ROUTES:
        raise ValueError(f"root route census changed: {len(roots)}")
    return result


def top_reveal_outcomes(exits: Iterable[TightExit]) -> tuple[TopRevealOutcome, ...]:
    rows: list[TopRevealOutcome] = []
    for exit_row in exits:
        objects = list(state_objects(exit_row.final_state))
        if objects[0] != "_":
            rows.append(
                TopRevealOutcome(
                    outcome_id=f"{exit_row.exit_id}:anchored",
                    exit_id=exit_row.exit_id,
                    kind="already_anchored",
                    guard="visible top singleton",
                    target_pattern=" ".join(objects),
                    target_mode="root",
                    root_classifier_proved=True,
                    exact_outer_mode_proved=True,
                )
            )
            continue
        remainder = objects[1:]
        rows.extend(
            (
                TopRevealOutcome(
                    outcome_id=f"{exit_row.exit_id}:gap-empty",
                    exit_id=exit_row.exit_id,
                    kind="gap_empty",
                    guard="leading elastic gap contains zero runs",
                    target_pattern=" ".join(remainder),
                    target_mode="root",
                    root_classifier_proved=True,
                    exact_outer_mode_proved=True,
                ),
                TopRevealOutcome(
                    outcome_id=f"{exit_row.exit_id}:fresh-singleton",
                    exit_id=exit_row.exit_id,
                    kind="fresh_singleton_top",
                    guard="leading elastic gap starts with a singleton run",
                    target_pattern="@S _ " + " ".join(remainder),
                    target_mode="root",
                    root_classifier_proved=True,
                    exact_outer_mode_proved=True,
                ),
                TopRevealOutcome(
                    outcome_id=f"{exit_row.exit_id}:fresh-block",
                    exit_id=exit_row.exit_id,
                    kind="fresh_block_top",
                    guard="leading elastic gap starts with a nonsingleton run",
                    target_pattern="@L~@R _ " + " ".join(remainder),
                    target_mode="root",
                    root_classifier_proved=True,
                    exact_outer_mode_proved=True,
                ),
            )
        )
    result = tuple(rows)
    if len(result) != EXPECTED_TOP_REVEAL_OUTCOMES:
        raise ValueError(f"top-reveal outcome census changed: {len(result)}")
    return result


def _obligation_id(node: tuple[str, ...], letter: str, cell: tuple) -> str:
    compact = json.dumps(cell, separators=(",", ":"))
    return f"{'-'.join(node)}:{letter}:{compact}"


def coverage_routes(certificate: Path) -> tuple[CoverageRoute, ...]:
    grid = collect_single_letter_audit(certificate)
    deep = discharge_deep_single_letter(grid)
    if deep.unresolved:
        raise ValueError(f"deep coverage has unresolved obligations: {deep.unresolved[:3]}")

    rows: list[CoverageRoute] = []
    for node, letter, cell in deep.elastic:
        floating = cell[:3] + ("float",) if cell[0] == "gap" else cell
        rows.append(
            CoverageRoute(
                obligation_id=_obligation_id(node, letter, cell),
                layer="deep_single_letter",
                source_node="-".join(node),
                observed=letter,
                cell=json.dumps(cell, separators=(",", ":")),
                route_kind="gap_elasticity",
                target="same-node:floating-cell",
                evidence=json.dumps(floating, separators=(",", ":")),
                letter_mapping={},
                executable=False,
            )
        )
    for node, letter, cell, direction, leaf in deep.witnessed:
        parent = tuple(obj.replace("#1", "I") for obj in grid.skeleton[node])
        hypothetical = build_hypothetical(parent, letter, cell)
        proof = hypothetical and find_leaf_witness_proof(grid.by_path, hypothetical)
        if proof is None or proof[:2] != (direction, leaf):
            raise ValueError(f"deep witness proof changed: {(node, letter, cell)}")
        mapping = proof[2]
        rows.append(
            CoverageRoute(
                obligation_id=_obligation_id(node, letter, cell),
                layer="deep_single_letter",
                source_node="-".join(node),
                observed=letter,
                cell=json.dumps(cell, separators=(",", ":")),
                route_kind="witness",
                target="-".join(leaf),
                evidence=direction,
                letter_mapping=mapping,
                executable=False,
            )
        )

    digit_obligations = [
        obligation for obligation in grid.obligations if len(obligation[0]) == 2
    ]
    discharged: dict[tuple, CoverageRoute] = {}
    pending: list[tuple] = []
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
            discharged[obligation] = CoverageRoute(
                obligation_id=_obligation_id(node, letter, cell),
                layer="successor_digit",
                source_node="-".join(node),
                observed=letter,
                cell=json.dumps(cell, separators=(",", ":")),
                route_kind="surplus",
                target="root-case:" + ",".join(cases),
                evidence=(
                    "baseline debt covered, then continue at " + " ".join(post)
                ),
                letter_mapping={},
                executable=False,
            )
            continue
        witness = find_leaf_witness_proof(grid.by_path, hypothetical)
        if witness is not None:
            direction, leaf, mapping = witness
            discharged[obligation] = CoverageRoute(
                obligation_id=_obligation_id(node, letter, cell),
                layer="successor_digit",
                source_node="-".join(node),
                observed=letter,
                cell=json.dumps(cell, separators=(",", ":")),
                route_kind="witness",
                target="-".join(leaf),
                evidence=direction,
                letter_mapping=mapping,
                executable=False,
            )
            continue
        pending.append(obligation)

    jointly = {
        obligation for obligation in grid.jointly_discharged if len(obligation[0]) == 2
    }
    for node, letter, cell in pending:
        floating = cell[:3] + ("float",) if cell[0] == "gap" else cell
        floating_obligation = (node, letter, floating)
        if not (
            floating in grid.grids[node][3]
            or floating_obligation in jointly
            or floating_obligation in discharged
        ):
            raise ValueError(f"unresolved digit obligation: {(node, letter, cell)}")
        discharged[(node, letter, cell)] = CoverageRoute(
            obligation_id=_obligation_id(node, letter, cell),
            layer="successor_digit",
            source_node="-".join(node),
            observed=letter,
            cell=json.dumps(cell, separators=(",", ":")),
            route_kind="gap_elasticity",
            target="same-node:floating-cell",
            evidence=json.dumps(floating, separators=(",", ":")),
            letter_mapping={},
            executable=False,
        )
    rows.extend(discharged.values())

    result = tuple(sorted(rows, key=lambda row: row.obligation_id))
    if len(result) != EXPECTED_PHASE1_OBLIGATIONS:
        raise ValueError(f"coverage route census changed: {len(result)}")
    return result


def joint_class_routes(certificate: Path) -> tuple[CoverageRoute, ...]:
    grid = collect_single_letter_audit(certificate)
    rows = [
        CoverageRoute(
            obligation_id=_obligation_id(node, letter, cell),
            layer="joint_digit_class",
            source_node="-".join(node),
            observed=letter,
            cell=json.dumps(cell, separators=(",", ":")),
            route_kind="joint_class",
            target="sibling-digit-group",
            evidence="cell occurs under at least one sibling digit class",
            letter_mapping={},
            executable=False,
        )
        for node, letter, cell in sorted(grid.jointly_discharged)
    ]
    result = tuple(rows)
    if len(result) != EXPECTED_JOINT_CLASS_ROUTES:
        raise ValueError(f"joint-class route census changed: {len(result)}")
    return result


def retained_options(near_record_path: Path) -> tuple[RetainedOption, ...]:
    try:
        verify_near_record_options(near_record_path)
    except (AssertionError, ValueError) as error:
        raise ValueError(f"retained option replay failed: {error}") from error
    options: list[RetainedOption] = []
    with near_record_path.open(newline="") as handle:
        for row in csv.DictReader(handle, delimiter="\t"):
            if row["status"] != "cracked":
                continue
            flips = int(row["depth"])
            vector = (
                int(row["delta_blocks"]),
                int(row["delta_singletons"]),
                flips,
            )
            kinds = {(-2, -1, 5): "ready_P2", (-1, -3, 7): "Q7"}
            if vector not in kinds:
                raise ValueError(f"unexpected retained option vector: {vector}")
            kind = kinds[vector]
            options.append(
                RetainedOption(
                    option_id=f"{kind}:{row['name']}",
                    entry_leaf=row["name"],
                    kind=kind,
                    flips=flips,
                    cuts=row["cuts"],
                    delta_blocks=int(row["delta_blocks"]),
                    delta_singletons=int(row["delta_singletons"]),
                    replay_verified=True,
                    successor_entailment_proved=False,
                )
            )
    result = tuple(sorted(options, key=lambda row: row.option_id))
    counts = Counter(row.kind for row in result)
    if counts != Counter({"ready_P2": EXPECTED_READY_OPTIONS, "Q7": EXPECTED_Q7_OPTIONS}):
        raise ValueError(f"retained option census changed: {dict(counts)}")
    return result


def partition_census(exits: Iterable[TightExit]) -> dict[str, int]:
    rows = tuple(exits)

    def count(fields: tuple[str, ...]) -> int:
        return len({tuple(getattr(row, field) for field in fields) for row in rows})

    return {
        "macro_family": count(("family",)),
        "family_plus_visible_case": count(("family", "visible_root_case_evidence")),
        "family_case_attachment": count(
            ("family", "visible_root_case_evidence", "direct_attachment")
        ),
        "family_full_shape": count(("family", "shape_signature")),
        "family_endpoint_shape": count(("family", "endpoint_signature")),
        "family_exact_final_state": count(("family", "final_state")),
    }


def build_bundle(
    certificate: Path,
    near_record_path: Path,
) -> dict[str, Any]:
    controller = compile_controller(certificate)
    exits = tight_exits(controller)
    assignments = expand_gaps(exits)
    explicit_routes = dispatch_routes(controller)
    top_outcomes = top_reveal_outcomes(exits)
    root_case_audit = collect_root_case_audit()
    coverage = coverage_routes(certificate)
    joint = joint_class_routes(certificate)
    executable_coverage_audit = collect_executable_coverage_audit(certificate)
    options = retained_options(near_record_path)
    product_audit = collect_product_grid_audit(
        certificate=certificate,
    )
    tree_audit = collect_single_letter_audit(certificate)
    joint_product_audit = collect_joint_product_audit(certificate)
    marginal_audit = collect_observation_marginal_audit(
        certificate,
        tree_audit=tree_audit,
    )
    known_support_audit = collect_known_role_support_audit(
        certificate,
        tree_audit=tree_audit,
    )
    role_universe_audit = collect_observation_role_universe_audit(
        certificate,
        tree_audit=tree_audit,
        support_audit=known_support_audit,
    )
    cut_lift_audit = collect_cut_lift_audit(certificate)
    spectator_audit = collect_spectator_junction_audit(certificate)
    carried_replay_audit = collect_carried_merge_replay_audit(certificate)
    split_repair_audit = collect_split_repair_audit(certificate)
    if product_audit.unresolved:
        raise ValueError(
            f"product grid has unresolved routes: {product_audit.unresolved[:3]}"
        )
    if not executable_coverage_audit.complete:
        raise ValueError(
            "typed executable coverage edges became incomplete: "
            f"{executable_coverage_audit.failures[:3]}"
        )
    if not root_case_audit.complete:
        raise ValueError(
            "independent root case classifier became incomplete: "
            f"{root_case_audit.failures[:3]}"
        )
    product_counts = Counter(route.route_kind for route in product_audit.routes)
    dispatch_tag_counts = Counter(
        tag for route in explicit_routes for tag in route.audit_tags
    )
    if len(product_audit.routes) != EXPECTED_PRODUCT_ROUTES:
        raise ValueError(
            f"product route census changed: {len(product_audit.routes)}"
        )
    if dict(sorted(product_counts.items())) != EXPECTED_PRODUCT_ROUTE_KINDS:
        raise ValueError(f"product route kinds changed: {dict(product_counts)}")
    joint_product_unresolved_by_node = dict(
        sorted(
            Counter(
                "-".join(failure[0])
                for failure in joint_product_audit.unresolved
            ).items()
        )
    )
    joint_product_route_kinds = dict(
        sorted(
            Counter(
                route.route_kind for route in joint_product_audit.routes
            ).items()
        )
    )
    joint_product_census = {
        "strata": joint_product_audit.stratum_count,
        "coordinates": joint_product_audit.coordinate_count,
        "realizations": joint_product_audit.realization_count,
        "incompatible": joint_product_audit.incompatible_count,
        "routes": len(joint_product_audit.routes),
        "unresolved": len(joint_product_audit.unresolved),
        "unresolved_by_node": joint_product_unresolved_by_node,
        "route_kinds": joint_product_route_kinds,
    }
    expected_joint_product_census = {
        "strata": EXPECTED_JOINT_PRODUCT_STRATA,
        "coordinates": EXPECTED_JOINT_PRODUCT_COORDINATES,
        "realizations": EXPECTED_JOINT_PRODUCT_REALIZATIONS,
        "incompatible": EXPECTED_JOINT_PRODUCT_INCOMPATIBLE,
        "routes": EXPECTED_JOINT_PRODUCT_ROUTES,
        "unresolved": EXPECTED_JOINT_PRODUCT_UNRESOLVED,
        "unresolved_by_node": EXPECTED_JOINT_PRODUCT_UNRESOLVED_BY_NODE,
        "route_kinds": EXPECTED_JOINT_PRODUCT_ROUTE_KINDS,
    }
    if joint_product_census != expected_joint_product_census:
        raise ValueError(
            "joint product census changed: "
            f"{joint_product_census}"
        )
    known_support_census = {
        "nodes": known_support_audit.node_count,
        "alias_nodes": known_support_audit.alias_overapprox_node_count,
        "roles": known_support_audit.raw_role_count,
        "supports": known_support_audit.support_count,
        "coordinates": known_support_audit.coordinate_count,
        "realizations": known_support_audit.realization_count,
        "incompatible": known_support_audit.incompatible_count,
        "routes": len(known_support_audit.routes),
        "unresolved": len(known_support_audit.unresolved),
        "route_kinds": dict(
            sorted(
                Counter(
                    row.route_kind for row in known_support_audit.routes
                ).items()
            )
        ),
    }
    if known_support_census != EXPECTED_KNOWN_SUPPORT_CENSUS:
        raise ValueError(
            "known-role support census changed: "
            f"{known_support_census}"
        )
    if not marginal_audit.complete:
        raise ValueError(
            "parent-derived marginal audit became incomplete: "
            f"{marginal_audit.unresolved[:3]}"
        )
    if not role_universe_audit.complete:
        raise ValueError(
            "constructed observation-role universe became incomplete: "
            f"{role_universe_audit.failures[:3]}"
        )
    if not cut_lift_audit.complete:
        raise ValueError(
            "archived concrete cut lifting became incomplete: "
            f"{cut_lift_audit.failures[:3]}"
        )
    if not spectator_audit.accounting_complete:
        raise ValueError(
            "spectator junction accounting became incomplete: "
            f"{spectator_audit.failures[:3]}"
        )
    if not carried_replay_audit.single_merge_replay_census_complete:
        raise ValueError(
            "carried merge replay census became incomplete: "
            f"{carried_replay_audit.failures[:3]}"
        )
    if not split_repair_audit.census_complete:
        raise ValueError(
            "split erasure and nested merge coupling became incomplete: "
            f"{split_repair_audit.failures[:3]}"
        )
    observation_schema_validated = (
        joint_product_audit.atomic_bonds_validated
        and joint_product_audit.coordinates_complete
        and marginal_audit.complete
        and known_support_audit.complete
        and role_universe_audit.complete
    )

    coverage_counts = Counter(row.route_kind for row in coverage)
    deep_counts = Counter(
        row.route_kind for row in coverage if row.layer == "deep_single_letter"
    )
    digit_counts = Counter(
        row.route_kind for row in coverage if row.layer == "successor_digit"
    )
    cycle_coordinate_counts = Counter((row.cycle_L, row.cycle_R) for row in exits)
    maximum_gaps = max(row.gap_count for row in exits)
    if maximum_gaps != EXPECTED_MAXIMUM_GAPS:
        raise ValueError(f"maximum gap count changed: {maximum_gaps}")
    if deep_counts != Counter(
        {"gap_elasticity": EXPECTED_DEEP_ELASTIC, "witness": EXPECTED_DEEP_WITNESS}
    ):
        raise ValueError(f"deep route census changed: {dict(deep_counts)}")
    if dict(digit_counts) != EXPECTED_DIGIT_ROUTES:
        raise ValueError(f"digit route census changed: {dict(digit_counts)}")

    return {
        "schema_version": 1,
        "status": (
            "attachment-renewal workspace compiled; constructed observation "
            "schema, archived macro cuts, spectator replay and typed coverage "
            "edges closed; universal root redispatch proved; refined "
            "attachment congruence still open"
        ),
        "source": controller["source"],
        "theorem_target": (
            "complete finite attachment congruence; derive the exact maximum "
            "cycle ratio instead of assuming rank 99"
        ),
        "counts": {
            "tight_exits": len(exits),
            "gap_assignments": len(assignments),
            "maximum_gaps_per_exit": maximum_gaps,
            "dispatch_routes": len(explicit_routes),
            "root_dispatch_routes": sum(
                route.source_node == "root" for route in explicit_routes
            ),
            "explicit_child_routes": sum(
                route.source_node != "root" for route in explicit_routes
            ),
            "dispatch_audit_tags": dict(sorted(dispatch_tag_counts.items())),
            "top_reveal_outcomes": len(top_outcomes),
            "top_reveal_exact_root_entailments": sum(
                row.exact_outer_mode_proved for row in top_outcomes
            ),
            "root_classifier_permutations_checked": (
                root_case_audit.permutation_count
            ),
            "root_classifier_nonterminal_stacks": (
                root_case_audit.nonterminal_count
            ),
            "executable_root_dispatch_routes": sum(
                row.source_node == "root" and row.executable
                for row in explicit_routes
            ),
            "phase1_coverage_obligations": len(coverage),
            "joint_class_routes": len(joint),
            "executable_coverage_edges": len(executable_coverage_audit.edges),
            "executable_coverage_dispatch_targets": dict(
                executable_coverage_audit.target_kind_counts
            ).get("dispatch_node", 0),
            "executable_coverage_macro_targets": dict(
                executable_coverage_audit.target_kind_counts
            ).get("macro_leaf", 0),
            "executable_coverage_root_targets": dict(
                executable_coverage_audit.target_kind_counts
            ).get("root_case", 0),
            "multi_letter_nodes": product_audit.multi_node_count,
            "higher_dimensional_nodes": (
                product_audit.higher_dimensional_node_count
            ),
            "legacy_pairwise_product_routes": len(product_audit.routes),
            "legacy_product_route_kinds": dict(sorted(product_counts.items())),
            "legacy_product_routes_outside_children": (
                product_audit.outside_child_discharges
            ),
            "joint_product_support_strata": joint_product_audit.stratum_count,
            "joint_product_coordinates": joint_product_audit.coordinate_count,
            "joint_product_realizations": joint_product_audit.realization_count,
            "joint_product_incompatible": joint_product_audit.incompatible_count,
            "joint_product_routes": len(joint_product_audit.routes),
            "joint_product_unresolved": len(joint_product_audit.unresolved),
            "joint_product_unresolved_by_node": (
                joint_product_unresolved_by_node
            ),
            "joint_product_route_kinds": joint_product_route_kinds,
            "known_role_support_nodes": known_support_audit.node_count,
            "known_role_support_alias_nodes": (
                known_support_audit.alias_overapprox_node_count
            ),
            "known_role_support_roles": known_support_audit.raw_role_count,
            "known_role_support_subsets": known_support_audit.support_count,
            "known_role_support_coordinates": (
                known_support_audit.coordinate_count
            ),
            "known_role_support_realizations": (
                known_support_audit.realization_count
            ),
            "known_role_support_incompatible": (
                known_support_audit.incompatible_count
            ),
            "known_role_support_routes": len(known_support_audit.routes),
            "known_role_support_unresolved": len(known_support_audit.unresolved),
            "known_role_support_route_kinds": known_support_census["route_kinds"],
            "observation_role_nodes": role_universe_audit.node_count,
            "observation_role_templates": role_universe_audit.role_count,
            "observation_role_components": role_universe_audit.component_count,
            "observation_role_anchored_components": (
                role_universe_audit.anchored_component_count
            ),
            "observation_role_free_components": (
                role_universe_audit.free_component_count
            ),
            "observation_role_constructors": len(
                role_universe_audit.constructors
            ),
            "archived_macro_cut_boundaries": (
                cut_lift_audit.object_boundary_count
            ),
            "fully_named_macro_junctions": (
                cut_lift_audit.fully_named_junction_count
            ),
            "spectator_sensitive_macro_junctions": (
                cut_lift_audit.spectator_sensitive_junction_count
            ),
            "spectator_junction_branches": spectator_audit.branch_count,
            "near_target_immediate_merge_redispatches": (
                spectator_audit.target_immediate_redispatch_count
            ),
            "near_target_carried_merge_branches": (
                spectator_audit.target_carry_count
            ),
            "near_target_carried_merge_transitions": len(
                spectator_audit.target_carry_transition_ids
            ),
            "near_target_carried_merge_signatures": len(
                spectator_audit.target_carry_signatures
            ),
            "archive_suffix_safe_carried_merges": (
                carried_replay_audit.archive_suffix_safe_count
            ),
            "archive_suffix_paying_carried_merges": (
                carried_replay_audit.archive_suffix_paying_count
            ),
            "later_cut_split_obstructions": (
                carried_replay_audit.split_obstruction_count
            ),
            "later_cut_split_transitions": (
                carried_replay_audit.split_initiating_transition_count
            ),
            "later_cut_split_signatures": carried_replay_audit.split_signature_count,
            "split_early_redispatch_repairs": (
                split_repair_audit.early_redispatch_count
            ),
            "split_and_resume_repairs": split_repair_audit.split_resume_count,
            "split_archived_deficit_returns": split_repair_audit.residual_split_count,
            "split_archived_deficit_signatures": (
                split_repair_audit.residual_signature_count
            ),
            "local_bond_coupling_cases": (
                split_repair_audit.local_bond_coupling_cases
            ),
            "coverage_route_kinds": dict(sorted(coverage_counts.items())),
            "retained_options": len(options),
            "candidate_partition_modes": partition_census(exits),
            "tight_cycle_coordinates": {
                f"L={cycle_l},R={cycle_r}": count
                for (cycle_l, cycle_r), count in sorted(cycle_coordinate_counts.items())
            },
        },
        "proof_gates": {
            "archived_leaf_replay": True,
            "archived_macro_cut_boundaries_lifted": cut_lift_audit.complete,
            "spectator_junction_outcomes_enumerated": (
                spectator_audit.accounting_complete
            ),
            "spectator_immediate_redispatch_accounting_proved": (
                spectator_audit.accounting_complete
            ),
            "single_carried_merge_replay_enumerated": (
                carried_replay_audit.single_merge_replay_census_complete
            ),
            "split_merge_coupling_proved": split_repair_audit.census_complete,
            "nested_accidental_merge_score_dominance_proved": (
                split_repair_audit.nested_merge_score_dominance_proved
            ),
            "root_nine_case_lemma_imported": True,
            "root_coverage_independently_derived": root_case_audit.complete,
            "phase1_coverage_routes_classified": True,
            "empty_positive_gap_expansion_complete": True,
            "retained_option_replay": True,
            "legacy_two_role_product_projection_recorded": True,
            "multi_letter_atomic_bonds_validated": (
                joint_product_audit.atomic_bonds_validated
            ),
            "multi_letter_joint_coordinates_discharged": (
                joint_product_audit.coordinates_complete
            ),
            "multi_letter_observation_schema_validated": (
                observation_schema_validated
            ),
            "multi_letter_parent_marginal_domains_complete": True,
            "multi_letter_known_role_support_products_complete": (
                known_support_audit.complete
            ),
            "multi_letter_positional_alias_dependence_eliminated": (
                known_support_audit.positional_alias_dependence_eliminated
            ),
            "multi_letter_observation_role_universe_validated": (
                role_universe_audit.role_universe_validated
            ),
            "historical_observation_generator_recovered": (
                role_universe_audit.historical_generator_recovered
            ),
            "coverage_routes_embedded_as_executable_edges": (
                executable_coverage_audit.complete
            ),
            "spectator_stable_macro_outcomes": (
                split_repair_audit.spectator_macro_physical_replay_proved
                and split_repair_audit.spectator_macro_score_dominance_proved
            ),
            "all_exit_to_entry_entailments": all(
                row.exact_outer_mode_proved for row in top_outcomes
            ),
            "controller_congruence": False,
            "multi_letter_joint_products_complete": (
                joint_product_audit.atomic_bonds_validated
                and joint_product_audit.coordinates_complete
            ),
            "induction_and_concrete_cut_lifting": False,
            "zero_flip_termination_rank": False,
            "ratio_graph_eligible": False,
        },
        "blocking_obligations": [
            "prove action and successor agreement inside every proposed mode",
            "verify the induction leaf and a well-founded zero-flip rank",
        ],
        "tight_exits": [asdict(row) for row in exits],
        "gap_assignments": [asdict(row) for row in assignments],
        "dispatch_routes": [asdict(row) for row in explicit_routes],
        "top_reveal_outcomes": [asdict(row) for row in top_outcomes],
        "root_case_classifier": asdict(root_case_audit),
        "coverage_routes": [asdict(row) for row in coverage],
        "joint_class_routes": [asdict(row) for row in joint],
        "executable_coverage_edges": [
            asdict(row) for row in executable_coverage_audit.edges
        ],
        "legacy_product_routes": [asdict(row) for row in product_audit.routes],
        "joint_product_routes": [
            asdict(row) for row in joint_product_audit.routes
        ],
        "known_role_support_routes": [
            asdict(row) for row in known_support_audit.routes
        ],
        "observation_role_constructors": [
            asdict(row) for row in role_universe_audit.constructors
        ],
        "retained_options": [asdict(row) for row in options],
    }


def summary(bundle: dict[str, Any]) -> dict[str, Any]:
    return {
        "status": bundle["status"],
        "theorem_target": bundle["theorem_target"],
        "counts": bundle["counts"],
        "proof_gates": bundle["proof_gates"],
        "blocking_obligations": bundle["blocking_obligations"],
    }


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument(
        "certificate",
        type=Path,
        nargs="?",
        default=Path("data/published_18_11_certificate.txt.gz"),
    )
    parser.add_argument(
        "--near-record-options",
        type=Path,
        default=Path("data/near_record_p2_probe.tsv"),
    )
    parser.add_argument("--bundle-out", type=Path)
    parser.add_argument("--summary-out", type=Path)
    args = parser.parse_args()

    bundle = build_bundle(args.certificate, args.near_record_options)
    report = summary(bundle)
    rendered = json.dumps(report, indent=2, sort_keys=True) + "\n"
    print(rendered, end="")
    if args.bundle_out is not None:
        args.bundle_out.parent.mkdir(parents=True, exist_ok=True)
        args.bundle_out.write_text(
            json.dumps(bundle, indent=2, sort_keys=True) + "\n",
            encoding="utf-8",
        )
    if args.summary_out is not None:
        args.summary_out.parent.mkdir(parents=True, exist_ok=True)
        args.summary_out.write_text(rendered, encoding="utf-8")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
