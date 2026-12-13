#!/usr/bin/env python3
"""Compile the Chitturi-et-al. 18/11 archive into a controller skeleton.

The repository verifies the archived leaf macros, reconstructs their tree
structure, and supplies a checked maximal-run-endpoint observation language.
This compiler joins the explicit archived pieces into one
machine-readable, fail-closed structural bundle:

* one synthetic root dispatching to the nine Gates-Papadimitriou cases;
* every reconstructed zero-flip refinement node;
* 2,295 physical macro leaves;
* all 15,915 verified primitive transitions as splice records; and
* the unique typed induction leaf, kept distinct from physical actions.

The historical proof also uses implicit surplus-successor and grid-discharge
arguments that are not explicit leaf edges. The coverage audit classifies all
of those obligations and closes the constructed observation schema. Those
routes still need concrete cut and successor edges. This bundle records that
boundary. It is neither a complete action DAG nor a concrete-permutation
runtime.
"""
from __future__ import annotations

import argparse
import json
from collections import Counter, defaultdict
from dataclasses import asdict, dataclass
from pathlib import Path
from typing import Any

from audit_carried_merge_replay import collect_carried_merge_replay_audit
from audit_concrete_cut_lifting import collect_cut_lift_audit
from audit_joint_products import collect_joint_product_audit
from audit_known_role_supports import collect_known_role_support_audit
from audit_observation_marginals import collect_observation_marginal_audit
from audit_observation_role_universe import (
    collect_observation_role_universe_audit,
)
from audit_spectator_junctions import collect_spectator_junction_audit
from audit_split_merge_repairs import collect_split_repair_audit
from audit_tree_coverage import collect_single_letter_audit
from reconstruct_tree import (
    collapse_gaps,
    objects,
    reduce_node_audited,
    refined_path,
)
from verify_published_certificate import (
    EXPECTED_CASES,
    EXPECTED_LINES,
    EXPECTED_SHA256,
    EXPECTED_SIZE,
    EXPECTED_STAR_CASE,
    EXPECTED_TRANSITIONS,
    classify_transition,
    object_counts,
    parse_certificate,
    read_certificate,
    verify_case,
    verify_file,
)

SCHEMA_VERSION = 3
EXPECTED_INTERNAL_NODES = 131
EXPECTED_PHYSICAL_LEAVES = EXPECTED_CASES - 1
EXPECTED_SECTION_ROOTS = tuple(str(value) for value in range(1, 10))
EXPECTED_ZERO_SLACK = 558
EXPECTED_MAXIMUM_MACRO_FLIPS = 12


class ControllerCompileError(ValueError):
    """Raised when the archived skeleton cannot be compiled fail-closed."""


@dataclass(frozen=True, slots=True)
class CompiledTransition:
    transition_id: str
    leaf_id: str
    leaf_name: str
    step: int
    source_state: str
    target_state: str
    cut_character_offset: int
    transition_class: str
    delta_blocks: int
    delta_singletons: int
    score_numerator: int
    cumulative_delta_blocks: int
    cumulative_delta_singletons: int
    cumulative_score_numerator: int


@dataclass(frozen=True, slots=True)
class CompiledLeaf:
    node_id: str
    name: str
    path: tuple[str, ...]
    parent: str
    section: str
    kind: str
    delta_blocks: int
    delta_singletons: int
    gain_blocks: int
    gain_singletons: int
    flips: int
    score_numerator: int
    scaled_surplus: int
    maximum_prefix_deficit_numerator: int
    initial_state: str
    final_state: str
    cut_character_offsets: tuple[int, ...]
    states: tuple[str, ...]


@dataclass(frozen=True, slots=True)
class CompiledDispatch:
    node_id: str
    path: tuple[str, ...]
    parent: str
    children: tuple[str, ...]
    skeleton: tuple[str, ...]
    observed_letters: tuple[str, ...]
    coincidence_children: tuple[str, ...]
    renamed_children: tuple[str, ...]
    aside_children: tuple[str, ...]


def node_id(path: tuple[str, ...]) -> str:
    return "root" if not path else "-".join(path)


def compact_state(state: str) -> str:
    return "".join(state.split())


def cut_offsets(states: tuple[str, ...]) -> tuple[int, ...]:
    result = []
    for state in states[:-1]:
        compact = compact_state(state)
        if compact.count("|") != 1:
            raise ControllerCompileError(
                f"expected one cut in nonfinal state {state!r}"
            )
        result.append(compact.index("|"))
    return tuple(result)


def compile_transitions(
    case: Any,
    path: tuple[str, ...],
) -> tuple[CompiledTransition, ...]:
    """Compile every physical step and independently telescope its vector."""
    if case.name == EXPECTED_STAR_CASE:
        if case.flips != 0:
            raise ControllerCompileError("the induction leaf cannot contain flips")
        return ()

    offsets = cut_offsets(case.states)
    if len(offsets) != case.flips:
        raise ControllerCompileError(
            f"{case.name}: {len(offsets)} cut offsets for {case.flips} flips"
        )

    leaf_id = node_id(path)
    cumulative_blocks = 0
    cumulative_singletons = 0
    cumulative_score = 0
    rows: list[CompiledTransition] = []

    for step, (source, target, offset) in enumerate(
        zip(case.states, case.states[1:], offsets),
        1,
    ):
        source_s, source_b, source_stars = object_counts(source)
        target_s, target_b, target_stars = object_counts(target)
        if source_stars != target_stars:
            raise ControllerCompileError(
                f"{case.name}, step {step}: induction marker changed"
            )

        delta_blocks = target_b - source_b
        delta_singletons = target_s - source_s
        score_numerator = (
            24 * delta_blocks
            + 18 * delta_singletons
            + 11
        )
        cumulative_blocks += delta_blocks
        cumulative_singletons += delta_singletons
        cumulative_score += score_numerator

        rows.append(
            CompiledTransition(
                transition_id=f"{leaf_id}@{step}",
                leaf_id=leaf_id,
                leaf_name=case.name,
                step=step,
                source_state=source,
                target_state=target,
                cut_character_offset=offset,
                transition_class=classify_transition(source, target),
                delta_blocks=delta_blocks,
                delta_singletons=delta_singletons,
                score_numerator=score_numerator,
                cumulative_delta_blocks=cumulative_blocks,
                cumulative_delta_singletons=cumulative_singletons,
                cumulative_score_numerator=cumulative_score,
            )
        )

    if len(rows) != case.flips:
        raise ControllerCompileError(
            f"{case.name}: compiled {len(rows)} steps for {case.flips} flips"
        )
    if cumulative_blocks != case.delta_blocks:
        raise ControllerCompileError(
            f"{case.name}: transition delta B {cumulative_blocks} "
            f"!= leaf delta B {case.delta_blocks}"
        )
    if cumulative_singletons != case.delta_singletons:
        raise ControllerCompileError(
            f"{case.name}: transition delta S {cumulative_singletons} "
            f"!= leaf delta S {case.delta_singletons}"
        )
    if cumulative_score != case.score_numerator:
        raise ControllerCompileError(
            f"{case.name}: transition score {cumulative_score} "
            f"!= leaf score {case.score_numerator}"
        )
    return tuple(rows)


def compile_leaf(
    case: Any,
    path: tuple[str, ...],
    transitions: tuple[CompiledTransition, ...],
) -> CompiledLeaf:
    verify_case(case)
    kind = "induction" if case.name == EXPECTED_STAR_CASE else "physical"
    if kind == "induction":
        if case.flips != 0 or transitions:
            raise ControllerCompileError(
                "the induction leaf cannot contain physical transitions"
            )
    elif case.flips <= 0:
        raise ControllerCompileError(f"physical leaf {case.name} has no flips")

    offsets = tuple(row.cut_character_offset for row in transitions)
    if len(offsets) != case.flips:
        raise ControllerCompileError(
            f"{case.name}: {len(offsets)} cut offsets for {case.flips} flips"
        )
    maximum_prefix_deficit = max(
        (row.cumulative_score_numerator for row in transitions),
        default=0,
    )
    maximum_prefix_deficit = max(0, maximum_prefix_deficit)

    return CompiledLeaf(
        node_id=node_id(path),
        name=case.name,
        path=path,
        parent=node_id(path[:-1]),
        section=path[0],
        kind=kind,
        delta_blocks=case.delta_blocks,
        delta_singletons=case.delta_singletons,
        gain_blocks=-case.delta_blocks,
        gain_singletons=-case.delta_singletons,
        flips=case.flips,
        score_numerator=case.score_numerator,
        scaled_surplus=-case.score_numerator,
        maximum_prefix_deficit_numerator=maximum_prefix_deficit,
        initial_state=case.states[0],
        final_state=case.states[-1],
        cut_character_offsets=offsets,
        states=case.states,
    )


def compile_controller(certificate_path: Path) -> dict[str, Any]:
    archive_report = verify_file(certificate_path)
    raw = read_certificate(certificate_path)
    if len(raw) != EXPECTED_SIZE:
        raise ControllerCompileError("certificate size changed")
    text = raw.decode("ascii")
    if len(text.splitlines()) != EXPECTED_LINES:
        raise ControllerCompileError("certificate line count changed")

    cases = parse_certificate(text)
    if len(cases) != EXPECTED_CASES:
        raise ControllerCompileError("certificate case count changed")

    by_path: dict[tuple[str, ...], Any] = {}
    skeletons: dict[tuple[str, ...], tuple[str, ...]] = {}
    compiled_leaves: list[CompiledLeaf] = []
    compiled_transitions: list[CompiledTransition] = []
    for case in cases:
        path = refined_path(case.name)
        if path in by_path:
            raise ControllerCompileError(f"duplicate refined path {path}")
        by_path[path] = case
        skeletons[path] = collapse_gaps(objects(case.states[0]))
        transitions = compile_transitions(case, path)
        compiled_transitions.extend(transitions)
        compiled_leaves.append(compile_leaf(case, path, transitions))

    children: dict[tuple[str, ...], set[tuple[str, ...]]] = defaultdict(set)
    for path in by_path:
        children[()].add(path[:1])
        for depth in range(1, len(path)):
            children[path[:depth]].add(path[: depth + 1])

    internal = sorted(
        (path for path in children if path),
        key=lambda path: (-len(path), path),
    )
    if len(internal) != EXPECTED_INTERNAL_NODES:
        raise ControllerCompileError(
            f"internal node count {len(internal)} != {EXPECTED_INTERNAL_NODES}"
        )

    dispatch_rows: list[CompiledDispatch] = []
    for path in internal:
        child_paths = tuple(sorted(children[path]))
        missing = [child for child in child_paths if child not in skeletons]
        if missing:
            raise ControllerCompileError(
                f"{node_id(path)} has unreconstructed children {missing}"
            )
        result = reduce_node_audited(
            {child: skeletons[child] for child in child_paths}
        )
        if len(result) != 5:
            raise ControllerCompileError(
                "reduce_node_audited returned an unexpected schema"
            )
        parent_skeleton, observed, coincidences, renamed, aside = result
        if parent_skeleton is None:
            raise ControllerCompileError(
                f"failed to reconstruct {node_id(path)}: {observed}"
            )
        skeletons[path] = tuple(parent_skeleton)
        dispatch_rows.append(
            CompiledDispatch(
                node_id=node_id(path),
                path=path,
                parent=node_id(path[:-1]),
                children=tuple(node_id(child) for child in child_paths),
                skeleton=tuple(parent_skeleton),
                observed_letters=tuple(observed),
                coincidence_children=tuple(
                    node_id(child) for child in coincidences
                ),
                renamed_children=tuple(node_id(child) for child in renamed),
                aside_children=tuple(node_id(child) for child in aside),
            )
        )

    section_roots = tuple(sorted(node_id(path) for path in children[()]))
    if section_roots != EXPECTED_SECTION_ROOTS:
        raise ControllerCompileError(
            f"section roots {section_roots} != {EXPECTED_SECTION_ROOTS}"
        )

    leaf_names = {leaf.node_id for leaf in compiled_leaves}
    node_names = {row.node_id for row in dispatch_rows}
    expected_parent_names = node_names | {"root"}
    for leaf in compiled_leaves:
        if leaf.parent not in expected_parent_names:
            raise ControllerCompileError(
                f"leaf {leaf.name} has missing parent {leaf.parent}"
            )
    for row in dispatch_rows:
        for child in row.children:
            if child not in node_names and child not in leaf_names:
                raise ControllerCompileError(
                    f"dispatch {row.node_id} has missing child {child}"
                )

    physical = [leaf for leaf in compiled_leaves if leaf.kind == "physical"]
    induction = [leaf for leaf in compiled_leaves if leaf.kind == "induction"]
    if len(physical) != EXPECTED_PHYSICAL_LEAVES or len(induction) != 1:
        raise ControllerCompileError("physical/induction leaf census changed")

    transition_count = len(compiled_transitions)
    maximum_flips = max(leaf.flips for leaf in compiled_leaves)
    zero_slack = sum(leaf.score_numerator == 0 for leaf in compiled_leaves)
    strict_surplus = sum(leaf.score_numerator < 0 for leaf in compiled_leaves)
    if transition_count != EXPECTED_TRANSITIONS:
        raise ControllerCompileError("compiled transition count changed")
    if maximum_flips != EXPECTED_MAXIMUM_MACRO_FLIPS:
        raise ControllerCompileError("maximum macro length changed")
    if zero_slack != EXPECTED_ZERO_SLACK:
        raise ControllerCompileError("zero-slack census changed")

    sections = Counter(leaf.section for leaf in compiled_leaves)
    vectors = Counter(
        (leaf.delta_blocks, leaf.delta_singletons, leaf.flips)
        for leaf in compiled_leaves
    )
    p1 = vectors[(1, -5, 6)]
    p2 = vectors[(-2, -1, 6)]
    p1_p2 = vectors[(-1, -6, 12)]
    two_p2 = vectors[(-4, -2, 12)]

    maximum_dispatch_depth = max(len(row.path) for row in dispatch_rows)
    coincidence_edges = sum(len(row.coincidence_children) for row in dispatch_rows)
    renamed_edges = sum(len(row.renamed_children) for row in dispatch_rows)
    aside_edges = sum(len(row.aside_children) for row in dispatch_rows)
    transient_deficit_transitions = sum(
        row.score_numerator > 0 for row in compiled_transitions
    )
    maximum_internal_debt = max(
        (row.cumulative_score_numerator for row in compiled_transitions),
        default=0,
    )
    maximum_internal_debt = max(0, maximum_internal_debt)
    tree_audit = collect_single_letter_audit(certificate_path)
    joint_product_audit = collect_joint_product_audit(certificate_path)
    marginal_audit = collect_observation_marginal_audit(
        certificate_path,
        tree_audit=tree_audit,
    )
    known_support_audit = collect_known_role_support_audit(
        certificate_path,
        tree_audit=tree_audit,
    )
    role_universe_audit = collect_observation_role_universe_audit(
        certificate_path,
        tree_audit=tree_audit,
        support_audit=known_support_audit,
    )
    cut_lift_audit = collect_cut_lift_audit(certificate_path)
    spectator_audit = collect_spectator_junction_audit(certificate_path)
    carried_replay_audit = collect_carried_merge_replay_audit(certificate_path)
    split_repair_audit = collect_split_repair_audit(certificate_path)
    observation_schema_validated = (
        joint_product_audit.atomic_bonds_validated
        and joint_product_audit.coordinates_complete
        and marginal_audit.complete
        and known_support_audit.complete
        and role_universe_audit.complete
    )
    if not observation_schema_validated:
        raise ControllerCompileError(
            "constructed observation schema became incomplete"
        )
    if not cut_lift_audit.complete:
        raise ControllerCompileError(
            "archived concrete cut lifting became incomplete"
        )
    if not spectator_audit.accounting_complete:
        raise ControllerCompileError(
            "spectator junction accounting became incomplete"
        )
    if not carried_replay_audit.single_merge_replay_census_complete:
        raise ControllerCompileError(
            "carried merge replay census became incomplete"
        )
    if not split_repair_audit.census_complete:
        raise ControllerCompileError(
            "split erasure and nested merge coupling became incomplete"
        )

    bundle = {
        "schema_version": SCHEMA_VERSION,
        "algorithm": {
            "name": "Chitturi et al. leaf-verified controller skeleton",
            "general_upper_bound": "18n/11 + O(1)",
            "model": "ordinary prefix reversals",
            "status": (
                "compiled explicit leaf/dispatch skeleton; implicit coverage "
                "exits and concrete runtime pending"
            ),
            "root_cases": list(section_roots),
        },
        "source": {
            "certificate": str(certificate_path),
            "sha256": EXPECTED_SHA256,
            "archive_report": archive_report,
        },
        "counts": {
            "synthetic_roots": 1,
            "section_roots": len(section_roots),
            "internal_dispatch_nodes": len(dispatch_rows),
            "physical_macro_leaves": len(physical),
            "induction_leaves": len(induction),
            "total_leaves": len(compiled_leaves),
            "physical_transitions": transition_count,
            "maximum_macro_flips": maximum_flips,
            "zero_slack_leaves": zero_slack,
            "strict_surplus_leaves": strict_surplus,
            "maximum_dispatch_depth": maximum_dispatch_depth,
            "coincidence_edges": coincidence_edges,
            "renamed_edges": renamed_edges,
            "aside_edges": aside_edges,
            "transient_deficit_transitions": transient_deficit_transitions,
            "maximum_internal_debt_numerator": maximum_internal_debt,
        },
        "critical_vectors": {
            "P1": {
                "vector": {
                    "delta_blocks": 1,
                    "delta_singletons": -5,
                    "flips": 6,
                },
                "count": p1,
            },
            "P2": {
                "vector": {
                    "delta_blocks": -2,
                    "delta_singletons": -1,
                    "flips": 6,
                },
                "count": p2,
            },
            "P1+P2": {
                "vector": {
                    "delta_blocks": -1,
                    "delta_singletons": -6,
                    "flips": 12,
                },
                "count": p1_p2,
            },
            "2P2": {
                "vector": {
                    "delta_blocks": -4,
                    "delta_singletons": -2,
                    "flips": 12,
                },
                "count": two_p2,
            },
        },
        "section_leaf_counts": dict(sorted(sections.items())),
        "splice_catalog": {
            "transition_count": transition_count,
            "tight_macro_count": zero_slack,
            "tight_transition_count": sum(
                leaf.flips for leaf in compiled_leaves
                if leaf.score_numerator == 0
            ),
            "transition_id_format": "<refined-leaf-id>@<1-based-step>",
            "score_numerator": (
                "24*DeltaB + 18*DeltaS + 11 for one physical flip"
            ),
            "positive_cumulative_score": (
                "temporary macro debt; only a verified suffix or internal "
                "credit may discharge it"
            ),
            "safe_use": (
                "splice only through a sound symbolic embedding and preserve "
                "all later adversarial outcomes"
            ),
        },
        "coverage_contract": {
            "leaf_arithmetic_embedded": True,
            "tree_reconstruction_embedded": True,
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
            "spectator_stable_macro_outcomes": (
                split_repair_audit.spectator_macro_physical_replay_proved
                and split_repair_audit.spectator_macro_score_dominance_proved
            ),
            "canonical_audited_reconstruction": "reduce_node_audited",
            "surplus_successor_exits_embedded": False,
            "grid_discharge_exits_embedded": False,
            "multi_letter_joint_products_complete": (
                joint_product_audit.atomic_bonds_validated
                and joint_product_audit.coordinates_complete
            ),
            "multi_letter_atomic_bonds_validated": (
                joint_product_audit.atomic_bonds_validated
            ),
            "multi_letter_joint_coordinates_discharged": (
                joint_product_audit.coordinates_complete
            ),
            "multi_letter_parent_marginal_domains_complete": (
                marginal_audit.complete
            ),
            "multi_letter_known_role_support_products_complete": (
                known_support_audit.complete
            ),
            "multi_letter_positional_alias_dependence_eliminated": (
                known_support_audit.positional_alias_dependence_eliminated
            ),
            "multi_letter_observation_role_universe_validated": (
                role_universe_audit.role_universe_validated
            ),
            "multi_letter_observation_schema_validated": (
                observation_schema_validated
            ),
            "historical_observation_generator_recovered": (
                role_universe_audit.historical_generator_recovered
            ),
            "external_audit_status": (
                "all 614 reconstructed joint coordinates and all 2,709 "
                "omitted parent-derived marginal cells discharged; all "
                "2,670 conservative known-role support coordinates close; "
                "the constructed endpoint-role universe is complete"
            ),
            "external_fail_closed_audits": [
                "PYTHONHASHSEED=0 python src/audit_joint_products.py",
                "PYTHONHASHSEED=0 python src/audit_observation_marginals.py",
                "PYTHONHASHSEED=0 python src/audit_known_role_supports.py",
                "PYTHONHASHSEED=0 python src/audit_observation_role_universe.py",
                "PYTHONHASHSEED=0 python src/audit_concrete_cut_lifting.py",
                "PYTHONHASHSEED=0 python src/audit_spectator_junctions.py",
                "PYTHONHASHSEED=0 python src/audit_carried_merge_replay.py",
                "PYTHONHASHSEED=0 python src/audit_split_merge_repairs.py",
                "PYTHONHASHSEED=0 python src/audit_full_coverage.py",
                "PYTHONHASHSEED=0 python src/audit_forward_pass.py",
            ],
            "external_audit_census": {
                "generated_obligations": 4386,
                "deep_elastic_discharges": 4284,
                "deep_witness_discharges": 28,
                "digit_obligations": 74,
                "legal_coincidence_classes": 19,
                "legacy_pairwise_product_routes": 352,
                "higher_dimensional_nodes": 10,
                "joint_product_support_strata": 36,
                "joint_product_coordinates": 614,
                "joint_product_realizations": 633,
                "joint_product_incompatible": 40,
                "joint_product_routes": 574,
                "joint_product_unresolved": 0,
                "joint_product_unresolved_nodes": 0,
                "parent_marginal_candidate_cells": 3124,
                "parent_marginal_omitted_cells": 2709,
                "parent_marginal_routed_cells": 2709,
                "parent_marginal_unresolved_cells": 0,
                "parent_marginal_unresolved_nodes": 0,
                "known_role_support_nodes": 29,
                "known_role_support_alias_nodes": 7,
                "known_role_support_roles": 72,
                "known_role_support_subsets": 232,
                "known_role_support_coordinates": 2670,
                "known_role_support_realizations": 5353,
                "known_role_support_incompatible": 260,
                "known_role_support_routes": 2410,
                "known_role_support_unresolved": 0,
                "observation_role_nodes": role_universe_audit.node_count,
                "observation_role_templates": role_universe_audit.role_count,
                "observation_role_components": (
                    role_universe_audit.component_count
                ),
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
                "later_cut_split_signatures": (
                    carried_replay_audit.split_signature_count
                ),
                "split_early_redispatch_repairs": (
                    split_repair_audit.early_redispatch_count
                ),
                "split_and_resume_repairs": split_repair_audit.split_resume_count,
                "split_archived_deficit_returns": (
                    split_repair_audit.residual_split_count
                ),
                "split_archived_deficit_signatures": (
                    split_repair_audit.residual_signature_count
                ),
                "local_bond_coupling_cases": (
                    split_repair_audit.local_bond_coupling_cases
                ),
            },
        },
        "runtime_obligations": [
            (
                "embed surplus-successor and grid-discharge exits as typed "
                "controller edges"
            ),
            "embed every symbolic root into a concrete cyclic-run state",
            "verify the typed induction leaf as a strict size reduction",
            "repeat controller exits to a terminal stack with a well-founded rank",
        ],
        "root": {
            "node_id": "root",
            "kind": "nine_case_structural_dispatch",
            "children": list(section_roots),
        },
        "dispatch": [
            asdict(row)
            for row in sorted(dispatch_rows, key=lambda row: row.path)
        ],
        "leaves": [
            asdict(leaf)
            for leaf in sorted(compiled_leaves, key=lambda leaf: leaf.path)
        ],
        "transitions": [
            asdict(row)
            for row in sorted(
                compiled_transitions,
                key=lambda row: (row.leaf_id, row.step),
            )
        ],
    }
    verify_bundle(bundle)
    return bundle


def verify_bundle(bundle: dict[str, Any]) -> None:
    counts = bundle.get("counts", {})
    expected = {
        "internal_dispatch_nodes": EXPECTED_INTERNAL_NODES,
        "physical_macro_leaves": EXPECTED_PHYSICAL_LEAVES,
        "induction_leaves": 1,
        "total_leaves": EXPECTED_CASES,
        "physical_transitions": EXPECTED_TRANSITIONS,
        "maximum_macro_flips": EXPECTED_MAXIMUM_MACRO_FLIPS,
        "zero_slack_leaves": EXPECTED_ZERO_SLACK,
        "strict_surplus_leaves": EXPECTED_CASES - EXPECTED_ZERO_SLACK,
    }
    for field, value in expected.items():
        if counts.get(field) != value:
            raise ControllerCompileError(
                f"bundle field {field}={counts.get(field)!r}, expected {value}"
            )

    coverage = bundle.get("coverage_contract", {})
    if coverage.get("surplus_successor_exits_embedded") is not False:
        raise ControllerCompileError("implicit surplus exits must remain explicit")
    if coverage.get("grid_discharge_exits_embedded") is not False:
        raise ControllerCompileError("implicit grid discharges must remain explicit")
    if coverage.get("archived_macro_cut_boundaries_lifted") is not True:
        raise ControllerCompileError("archived macro cuts must remain lifted")
    if coverage.get("spectator_junction_outcomes_enumerated") is not True:
        raise ControllerCompileError(
            "spectator junction outcomes must remain enumerated"
        )
    if (
        coverage.get("spectator_immediate_redispatch_accounting_proved")
        is not True
    ):
        raise ControllerCompileError(
            "spectator immediate redispatch accounting must remain proved"
        )
    if coverage.get("single_carried_merge_replay_enumerated") is not True:
        raise ControllerCompileError(
            "single carried merge replay must remain enumerated"
        )
    if coverage.get("split_merge_coupling_proved") is not True:
        raise ControllerCompileError("split merge coupling must remain proved")
    if (
        coverage.get("nested_accidental_merge_score_dominance_proved")
        is not True
    ):
        raise ControllerCompileError(
            "nested accidental merge score dominance must remain proved"
        )
    if coverage.get("spectator_stable_macro_outcomes") is not True:
        raise ControllerCompileError(
            "spectator-stable macro outcomes must remain proved"
        )
    if coverage.get("multi_letter_joint_products_complete") is not True:
        raise ControllerCompileError("multi-letter joint products must remain complete")
    if coverage.get("multi_letter_atomic_bonds_validated") is not True:
        raise ControllerCompileError(
            "multi-letter atomic-bond audit must remain recorded"
        )
    if coverage.get("multi_letter_joint_coordinates_discharged") is not True:
        raise ControllerCompileError(
            "multi-letter joint coordinates must remain discharged"
        )
    if coverage.get("multi_letter_observation_schema_validated") is not True:
        raise ControllerCompileError("observation schema must remain complete")
    if (
        coverage.get("multi_letter_observation_role_universe_validated")
        is not True
    ):
        raise ControllerCompileError(
            "observation role universe must remain complete"
        )
    if coverage.get("historical_observation_generator_recovered") is not False:
        raise ControllerCompileError(
            "historical observation generator must remain marked unrecovered"
        )
    if (
        coverage.get("multi_letter_parent_marginal_domains_complete")
        is not True
    ):
        raise ControllerCompileError("parent marginal domains must remain complete")
    if (
        coverage.get("multi_letter_known_role_support_products_complete")
        is not True
    ):
        raise ControllerCompileError(
            "known-role support products must remain complete"
        )
    if (
        coverage.get("multi_letter_positional_alias_dependence_eliminated")
        is not True
    ):
        raise ControllerCompileError(
            "positional-alias dependence must remain eliminated"
        )
    expected_joint_census = {
        "joint_product_support_strata": 36,
        "joint_product_coordinates": 614,
        "joint_product_realizations": 633,
        "joint_product_incompatible": 40,
        "joint_product_routes": 574,
        "joint_product_unresolved": 0,
        "joint_product_unresolved_nodes": 0,
        "parent_marginal_candidate_cells": 3124,
        "parent_marginal_omitted_cells": 2709,
        "parent_marginal_routed_cells": 2709,
        "parent_marginal_unresolved_cells": 0,
        "parent_marginal_unresolved_nodes": 0,
        "known_role_support_nodes": 29,
        "known_role_support_alias_nodes": 7,
        "known_role_support_roles": 72,
        "known_role_support_subsets": 232,
        "known_role_support_coordinates": 2670,
        "known_role_support_realizations": 5353,
        "known_role_support_incompatible": 260,
        "known_role_support_routes": 2410,
        "known_role_support_unresolved": 0,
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
    }
    external_census = coverage.get("external_audit_census", {})
    for field, expected_value in expected_joint_census.items():
        if external_census.get(field) != expected_value:
            raise ControllerCompileError(
                f"external audit field {field} changed"
            )

    dispatch = bundle.get("dispatch", [])
    leaves = bundle.get("leaves", [])
    transitions = bundle.get("transitions", [])
    ids = {"root"}
    ids.update(row["node_id"] for row in dispatch)
    ids.update(row["node_id"] for row in leaves)
    if len(ids) != 1 + len(dispatch) + len(leaves):
        raise ControllerCompileError("controller IDs are not unique")

    for row in dispatch:
        if row["parent"] not in ids:
            raise ControllerCompileError(f"missing parent for {row['node_id']}")
        for child in row["children"]:
            if child not in ids:
                raise ControllerCompileError(
                    f"missing child {child} from {row['node_id']}"
                )

    leaf_by_id = {leaf["node_id"]: leaf for leaf in leaves}
    for leaf in leaves:
        if leaf["parent"] not in ids:
            raise ControllerCompileError(f"missing parent for {leaf['node_id']}")
        if leaf["score_numerator"] > 0:
            raise ControllerCompileError(f"positive deficit at {leaf['node_id']}")
        if len(leaf["cut_character_offsets"]) != leaf["flips"]:
            raise ControllerCompileError(
                f"cut script length mismatch at {leaf['node_id']}"
            )

    transition_ids: set[str] = set()
    transitions_by_leaf: dict[str, list[dict[str, Any]]] = defaultdict(list)
    for transition in transitions:
        transition_id = transition["transition_id"]
        if transition_id in transition_ids:
            raise ControllerCompileError(
                f"duplicate transition ID {transition_id}"
            )
        transition_ids.add(transition_id)
        leaf_id = transition["leaf_id"]
        leaf = leaf_by_id.get(leaf_id)
        if leaf is None:
            raise ControllerCompileError(
                f"transition {transition_id} has missing leaf {leaf_id}"
            )
        if leaf["kind"] != "physical":
            raise ControllerCompileError(
                f"induction leaf {leaf_id} has a physical transition"
            )
        transitions_by_leaf[leaf_id].append(transition)

    if len(transitions) != EXPECTED_TRANSITIONS:
        raise ControllerCompileError(
            f"transition catalog has {len(transitions)} rows"
        )

    for leaf_id, leaf in leaf_by_id.items():
        rows = sorted(
            transitions_by_leaf.get(leaf_id, []),
            key=lambda row: row["step"],
        )
        if leaf["kind"] == "induction":
            if rows:
                raise ControllerCompileError(
                    f"induction leaf {leaf_id} has transition rows"
                )
            continue
        if len(rows) != leaf["flips"]:
            raise ControllerCompileError(
                f"{leaf_id}: {len(rows)} transitions for {leaf['flips']} flips"
            )
        if [row["step"] for row in rows] != list(range(1, leaf["flips"] + 1)):
            raise ControllerCompileError(
                f"{leaf_id}: transition steps are not contiguous"
            )
        final = rows[-1]
        if final["cumulative_delta_blocks"] != leaf["delta_blocks"]:
            raise ControllerCompileError(
                f"{leaf_id}: transition delta B does not telescope"
            )
        if final["cumulative_delta_singletons"] != leaf["delta_singletons"]:
            raise ControllerCompileError(
                f"{leaf_id}: transition delta S does not telescope"
            )
        if final["cumulative_score_numerator"] != leaf["score_numerator"]:
            raise ControllerCompileError(
                f"{leaf_id}: transition score does not telescope"
            )

    induction = [leaf for leaf in leaves if leaf["kind"] == "induction"]
    if [leaf["name"] for leaf in induction] != [EXPECTED_STAR_CASE]:
        raise ControllerCompileError("typed induction leaf changed")


def summary(bundle: dict[str, Any]) -> dict[str, Any]:
    return {
        "schema_version": bundle["schema_version"],
        "algorithm": bundle["algorithm"],
        "source_sha256": bundle["source"]["sha256"],
        "counts": bundle["counts"],
        "critical_vectors": bundle["critical_vectors"],
        "section_leaf_counts": bundle["section_leaf_counts"],
        "splice_catalog": bundle["splice_catalog"],
        "coverage_contract": bundle["coverage_contract"],
        "runtime_obligations": bundle["runtime_obligations"],
    }


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument(
        "certificate",
        type=Path,
        nargs="?",
        default=Path("data/published_18_11_certificate.txt.gz"),
    )
    parser.add_argument("--bundle-out", type=Path)
    parser.add_argument("--summary-out", type=Path)
    args = parser.parse_args()

    bundle = compile_controller(args.certificate)
    rendered_summary = json.dumps(summary(bundle), indent=2, sort_keys=True) + "\n"
    print(rendered_summary, end="")

    if args.bundle_out is not None:
        args.bundle_out.parent.mkdir(parents=True, exist_ok=True)
        args.bundle_out.write_text(
            json.dumps(bundle, indent=2, sort_keys=True) + "\n",
            encoding="utf-8",
        )
    if args.summary_out is not None:
        args.summary_out.parent.mkdir(parents=True, exist_ok=True)
        args.summary_out.write_text(rendered_summary, encoding="utf-8")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
