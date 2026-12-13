#!/usr/bin/env python3
"""All-size bridge from normalized physical stacks to ordinary dispatch.

The universal part is split cleanly:

* Lean proves the finite endpoint-role root partition and arbitrary spectator
  prefix/suffix decomposition.
* The root classifier implements that partition for arbitrary permutation size.
* The symbolic case tree uses gaps whose matcher may absorb an arbitrary number
  of components.
* The independent coverage verifier checks every omitted local cell has a
  zero-flip executable entailment to an ordinary dispatch node, macro leaf, or
  the proved case-2 surplus compound, never to the typed induction leaf.

Bounded permutation enumeration is retained only as regression evidence.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import subprocess
from dataclasses import asdict, dataclass
from itertools import permutations, product
from pathlib import Path

from audit_root_case_classifier import (
    classify_root_case,
    collect_root_case_audit,
    endpoint_role,
    maximal_runs,
    outside_neighbor,
    target_neighbors,
    validate_symbolic_decision_partition,
)
from audit_cell_witnesses import (
    adjacency_pairs,
    object_matches,
    reverse_direction,
)
from audit_surplus_successor import (
    SURPLUS,
    classify_successor_case,
    successor_state,
)
from audit_tree_coverage import (
    SingleLetterAudit,
    collect_single_letter_audit,
    gap_slots,
)
from compile_attachment_controller import build_bundle
from reconstruct_tree import build_hypothetical, refined_path
from verify_executable_coverage_routes import verify as verify_coverage
from verify_published_certificate import EXPECTED_STAR_CASE
from verify_record_controller_runtime import verify as verify_runtime


FORMAL_SOURCE = "proof/OrdinaryNormalizedDispatch.lean"
EXPECTED_ROOT_CASES = {str(index) for index in range(1, 10)}
ROLE_NAMES = ("singleton", "left", "right")


@dataclass(frozen=True, slots=True)
class PhysicalRootWitness:
    """Concrete image of one arbitrary-size physical root state."""

    size: int
    run_count: int
    top_shape: str
    outside_values: tuple[int, int]
    outside_roles: tuple[str, str]
    outside_run_indices: tuple[int, int]
    relative_order: str | None
    selected_case: int
    route_id: str
    spectator_counts: tuple[int, int, int]


def _classify_roles(
    top_shape: str,
    first_role: str,
    second_role: str,
    relative_order: str | None,
) -> int:
    """Executable counterpart of Lean's finite root partition."""
    if first_role not in ROLE_NAMES or second_role not in ROLE_NAMES:
        raise AssertionError("a physical target neighbor is not a run endpoint")
    if top_shape == "singleton":
        if "singleton" in (first_role, second_role):
            return 1
        if "left" in (first_role, second_role):
            return 2
        return 3
    if top_shape != "block":
        raise AssertionError(f"unknown normalized top shape {top_shape!r}")
    if first_role == "singleton":
        return 4
    if first_role == "left":
        return 5
    if second_role == "left":
        return 6
    if second_role == "right":
        return 7
    if relative_order == "left_before_right":
        return 8
    if relative_order == "right_before_left":
        return 9
    raise AssertionError("case 8/9 requires the physical component order")


def construct_physical_root_witness(
    state: tuple[int, ...],
    route_by_case: dict[int, dict[str, object]],
) -> PhysicalRootWitness | None:
    """Map a normalized permutation of any size to its archived root route.

    The construction uses the actual maximal physical runs and target-cycle
    neighbors.  It does not enumerate a bounded state table or accept a case
    tag from the caller.  ``None`` is the one-run terminal state.
    """
    size = len(state)
    if size < 4 or set(state) != set(range(size)):
        raise ValueError("state must be a permutation of range(n), n>=4")
    runs = maximal_runs(state)
    if any(len(run) not in (1, 2) for run in runs):
        raise ValueError("ordinary dispatch requires boundary normalization")
    if len(runs) == 1:
        return None

    top = runs[0]
    if len(top) == 1:
        outside = target_neighbors(top[0], size)
        located = tuple(endpoint_role(value, runs) for value in outside)
        roles = (located[0][0], located[1][0])
        indices = (located[0][1], located[1][1])
        top_shape = "singleton"
        order = None
    else:
        outside = (
            outside_neighbor(top[0], top[1], size),
            outside_neighbor(top[-1], top[-2], size),
        )
        located = tuple(endpoint_role(value, runs) for value in outside)
        roles = (located[0][0], located[1][0])
        indices = (located[0][1], located[1][1])
        top_shape = "block"
        order = (
            "left_before_right"
            if indices[0] < indices[1]
            else "right_before_left"
        )

    selected = _classify_roles(top_shape, roles[0], roles[1], order)
    independent = classify_root_case(state)
    if independent != selected:
        raise AssertionError(
            f"physical/symbolic root classifiers disagree: {state}, "
            f"{selected} != {independent}"
        )
    route = route_by_case.get(selected)
    if route is None or route.get("guard") != f"GP-case-{selected}":
        raise AssertionError(f"case {selected} has no matching root route")
    if route.get("executable") is not True:
        raise AssertionError(f"root route {selected} is not executable")

    lower, upper = sorted(indices)
    # These are the three arbitrary spectator regions carried by the Lean
    # prefix/suffix lists.  The dispatch uses only endpoint roles and, in the
    # final branch, the order of the two located components.
    spectators = (
        lower - 1,
        max(0, upper - lower - 1),
        len(runs) - upper - 1,
    )
    if any(count < 0 for count in spectators):
        raise AssertionError("outside target unexpectedly lies in the top run")
    return PhysicalRootWitness(
        size=size,
        run_count=len(runs),
        top_shape=top_shape,
        outside_values=outside,
        outside_roles=roles,
        outside_run_indices=indices,
        relative_order=order,
        selected_case=selected,
        route_id=str(route["route_id"]),
        spectator_counts=spectators,
    )


def _gap_representative_cell(
    parent: tuple[str, ...],
    gap_index: int,
    role: str,
    spectators_above: bool,
    spectators_below: bool,
) -> tuple[str, int, str, str]:
    """Quantize any realization of one symbolic gap.

    Counts larger than zero have exactly the same cell as one spectator, so
    the two booleans represent arbitrary finite spectator prefixes/suffixes.
    """
    if parent[gap_index] != "_" or role not in ROLE_NAMES:
        raise ValueError("invalid gap realization")
    anchor = sum(item != "_" for item in parent[:gap_index])
    attached_top = gap_index > 0 and not spectators_above
    attached_bottom = gap_index + 1 < len(parent) and not spectators_below
    attachment = {
        (False, False): "float",
        (True, False): "top",
        (False, True): "bot",
        (True, True): "both",
    }[(attached_top, attached_bottom)]
    shape = {
        "singleton": "singleton",
        "left": "left-end",
        "right": "right-end",
    }[role]
    return ("gap", anchor, shape, attachment)


def _universal_subsumes(
    pattern: tuple[str, ...],
    configuration: tuple[str, ...],
) -> dict[str, str] | None:
    """Check universal, rather than empty-gap-only, pattern entailment.

    A configuration ``_`` denotes arbitrary unknown content.  It may only be
    consumed by a pattern ``_``; a concrete adjacent pattern object cannot
    silently step over it.  This is intentionally stricter than the discovery
    matcher and prevents an existential empty-gap match from being used as an
    all-size coverage theorem.
    """
    pattern_adjacency = adjacency_pairs(pattern)
    configuration_adjacency = adjacency_pairs(configuration)

    def adjacency_ok(mapping: dict[str, str]) -> bool:
        for first, second in pattern_adjacency:
            if first not in mapping or second not in mapping:
                continue
            if mapping[first].startswith("?") or mapping[second].startswith("?"):
                if any(first in obj and second in obj for obj in pattern):
                    continue
                return False
            image = tuple(sorted((mapping[first], mapping[second])))
            if image not in configuration_adjacency:
                return False
        return True

    def walk(
        pattern_index: int,
        configuration_index: int,
        mapping: dict[str, str],
    ) -> dict[str, str] | None:
        if pattern_index == len(pattern):
            if configuration_index == len(configuration) and adjacency_ok(mapping):
                return mapping
            return None
        pattern_object = pattern[pattern_index]
        if pattern_object == "_":
            for skip in range(len(configuration) - configuration_index + 1):
                result = walk(
                    pattern_index + 1,
                    configuration_index + skip,
                    dict(mapping),
                )
                if result is not None:
                    return result
            return None
        if (
            configuration_index >= len(configuration)
            or configuration[configuration_index] == "_"
        ):
            return None
        trial = dict(mapping)
        if not object_matches(
            pattern_object,
            configuration[configuration_index],
            trial,
        ):
            return None
        return walk(pattern_index + 1, configuration_index + 1, trial)

    return walk(0, 0, {})


def _verify_universal_zero_flip_entailments(
    audit: SingleLetterAudit,
) -> dict[str, int]:
    """Replay every missing cell with unknown gaps kept universally elastic."""
    counts = {"gap_elasticity": 0, "surplus_redispatch": 0, "leaf_witness": 0}
    induction_path = refined_path(EXPECTED_STAR_CASE)
    obligations = [*audit.obligations, *sorted(audit.jointly_discharged)]
    joint = set(audit.jointly_discharged)
    for node, letter, cell in obligations:
        if (node, letter, cell) not in joint and len(node) > 2:
            floating = cell[:3] + ("float",) if cell[0] == "gap" else cell
            if cell != floating and floating in audit.grids[node][3]:
                counts["gap_elasticity"] += 1
                continue

        parent = tuple(
            obj.replace("#1", "I") for obj in audit.skeleton[node]
        )
        hypothetical = build_hypothetical(parent, letter, cell)
        if hypothetical is None:
            raise AssertionError(f"cannot construct observation at {'-'.join(node)}")

        if (node, letter, cell) not in joint and len(node) == 2:
            post = successor_state(node[0], hypothetical)
            cases = (
                sorted(classify_successor_case(post) & SURPLUS)
                if post
                else []
            )
            if cases:
                if len(cases) != 1:
                    raise AssertionError("surplus redispatch is ambiguous")
                counts["surplus_redispatch"] += 1
                continue

        witnessed = False
        for candidate in (hypothetical, reverse_direction(hypothetical)):
            for leaf, pattern in sorted(audit.by_path.items()):
                if leaf == induction_path:
                    continue
                if _universal_subsumes(pattern, candidate) is not None:
                    witnessed = True
                    break
            if witnessed:
                break
        if not witnessed:
            raise AssertionError(
                "no universal zero-flip witness for "
                f"{'-'.join(node)}:{letter}:{cell}"
            )
        counts["leaf_witness"] += 1

    expected = {
        "gap_elasticity": 4_284,
        "surplus_redispatch": 32,
        "leaf_witness": 81,
    }
    if counts != expected:
        raise AssertionError(f"universal entailment census changed: {counts}")
    return counts


def verify_all_size_observation_partition(root: Path) -> dict[str, object]:
    """Construct the finite image of every arbitrary-size observation.

    A parent skeleton has finitely many visible objects and elastic gaps.  In
    a gap, arbitrary spectators affect the local cell only through whether a
    spectator exists above or below the located component.  Enumerating those
    two booleans is therefore an exact quotient, not a size cutoff.
    """
    certificate = root / "data/published_18_11_certificate.txt.gz"
    audit = collect_single_letter_audit(certificate)
    all_missing: set[tuple[tuple[str, ...], str, tuple]] = set()
    represented_gap_cells = 0
    represented_fusion_cells = 0
    maximum_visible_objects = 0

    for node, (letter, parent, expected, found) in audit.grids.items():
        if expected != set(gap_slots(parent)):
            raise AssertionError(f"observation grammar drifted at {'-'.join(node)}")
        maximum_visible_objects = max(
            maximum_visible_objects,
            sum(item != "_" for item in parent),
        )
        constructed: set[tuple] = set()
        for index, item in enumerate(parent):
            if item != "_":
                continue
            for role, above, below in product(
                ROLE_NAMES, (False, True), (False, True)
            ):
                constructed.add(
                    _gap_representative_cell(parent, index, role, above, below)
                )
        expected_gap = {cell for cell in expected if cell[0] == "gap"}
        if constructed != expected_gap:
            raise AssertionError(
                f"arbitrary spectator quotient is incomplete at {'-'.join(node)}"
            )
        represented_gap_cells += len(constructed)

        fusion = {cell for cell in expected if cell[0] == "fuse"}
        represented_fusion_cells += len(fusion)
        if expected != found | (expected - found):
            raise AssertionError(f"observation partition failed at {'-'.join(node)}")
        all_missing.update((node, letter, cell) for cell in expected - found)

    discharged = set(audit.obligations) | set(audit.jointly_discharged)
    if all_missing != discharged:
        raise AssertionError("zero-flip coverage does not match the full cell image")
    if audit.surplus:
        raise AssertionError(f"children outside observation grammar: {audit.surplus[:3]}")
    universal_entailments = _verify_universal_zero_flip_entailments(audit)

    return {
        "status": "verified",
        "internal_nodes": len(audit.grids),
        "maximum_visible_objects": maximum_visible_objects,
        "gap_cells_in_parametric_image": represented_gap_cells,
        "fusion_cells_in_parametric_image": represented_fusion_cells,
        "missing_cells_requiring_zero_flip_entailment": len(all_missing),
        "universal_zero_flip_entailments": universal_entailments,
        "arbitrary_spectator_quotient": {
            "parameters": ["gap", "endpoint_role", "has_above", "has_below"],
            "spectator_counts_reduced_only_by": "zero-versus-positive",
            "size_cutoff": None,
        },
    }


def formal_proof(root: Path) -> dict[str, object]:
    source = root / FORMAL_SOURCE
    checked = subprocess.run(
        ["lean", str(source)],
        cwd=root,
        text=True,
        capture_output=True,
        check=False,
    )
    if checked.returncode != 0:
        raise AssertionError(
            "Lean rejected ordinary normalized dispatch:\n"
            + checked.stdout
            + checked.stderr
        )
    return {
        "status": "verified",
        "source": FORMAL_SOURCE,
        "sha256": hashlib.sha256(source.read_bytes()).hexdigest(),
        "toolchain": subprocess.run(
            ["lean", "--version"],
            cwd=root,
            text=True,
            capture_output=True,
            check=True,
        ).stdout.strip(),
        "theorems": [
            "classification_total",
            "classification_unique",
            "singleton_partition",
            "block_partition",
            "member_split",
            "normalized_run_shape",
            "NormalizedRun.endpointRole_total",
            "locatedEndpoint_exists",
            "physical_classification_total",
            "physical_partition",
            "observation_partition_total",
            "invisible_spectators_absorbed",
        ],
    }


def verify(root: Path | None = None) -> dict[str, object]:
    if root is None:
        root = Path(__file__).resolve().parents[1]
    root = root.resolve()
    certificate = root / "data/published_18_11_certificate.txt.gz"
    options = root / "data/near_record_p2_probe.tsv"

    formal = formal_proof(root)
    symbolic_total, symbolic_unique = validate_symbolic_decision_partition()
    if not symbolic_total or not symbolic_unique:
        raise AssertionError("endpoint-role root partition is not total and unique")

    # Regression only. The proof itself is the finite role partition above.
    regression = collect_root_case_audit(4, 8)
    if not regression.complete:
        raise AssertionError("concrete root-classifier regression failed")

    runtime = verify_runtime(root)
    if runtime.get("ordinary_runtime_complete") is not True:
        raise AssertionError("ordinary runtime did not verify")
    if runtime.get("typed_induction_route_isolated") is not True:
        raise AssertionError("typed induction route is not isolated")

    bundle = build_bundle(certificate, options)
    dispatch = bundle.get("dispatch_routes")
    if not isinstance(dispatch, list):
        raise AssertionError("ordinary dispatch bundle is malformed")
    root_routes = [
        row for row in dispatch if row.get("source_node") == "root"
    ]
    if {str(row.get("target_node")) for row in root_routes} != EXPECTED_ROOT_CASES:
        raise AssertionError("root dispatch is not the complete nine-case image")
    if not all(row.get("executable") is True for row in root_routes):
        raise AssertionError("a root case is not executable")
    route_by_case = {
        int(str(row["target_node"])): row for row in root_routes
    }

    # Exercise the concrete constructor independently of the older classifier
    # regression.  This is regression evidence only; the arbitrary-size
    # quantifiers are discharged by the Lean list/run theorems and the exact
    # symbolic observation quotient below.
    witness_cases: set[int] = set()
    physical_witnesses = normalized_nonterminal = 0
    largest_regression_witness: PhysicalRootWitness | None = None
    for size in range(4, 8):
        for state in permutations(range(size)):
            runs = maximal_runs(state)
            if len(runs) == 1 or any(len(run) > 2 for run in runs):
                continue
            witness = construct_physical_root_witness(state, route_by_case)
            if witness is None:
                raise AssertionError("nonterminal normalized state became terminal")
            normalized_nonterminal += 1
            physical_witnesses += 1
            witness_cases.add(witness.selected_case)
            largest_regression_witness = witness
    if witness_cases != set(range(1, 10)):
        raise AssertionError("physical root constructor does not reach all nine cases")

    observation_partition = verify_all_size_observation_partition(root)

    coverage = verify_coverage(certificate)
    required_coverage = {
        "verified": True,
        "typed_edges": 4_397,
        "induction_targets": 0,
        "all_edges_zero_flip": True,
        "all_target_entailments_proved": True,
        "coverage_routes_embedded_as_executable_edges": True,
    }
    for field, expected in required_coverage.items():
        if coverage.get(field) != expected:
            raise AssertionError(
                f"ordinary coverage field {field} changed: {coverage.get(field)!r}"
            )

    constructed = runtime.get("constructed_observation_schema")
    if not isinstance(constructed, dict) or constructed.get("verified") is not True:
        raise AssertionError("constructed observation schema is missing")
    if constructed.get("historical_generator_required") is not False:
        raise AssertionError("ordinary dispatch depends on an unavailable generator")

    termination = runtime.get("termination")
    if not isinstance(termination, dict) or termination.get("proved") is not True:
        raise AssertionError("ordinary runtime rank is missing")
    if termination.get("observation_edges_strictly_increase_depth") is not True:
        raise AssertionError("observation dispatch does not descend the tree")
    if termination.get("ordinary_physical_macros_strictly_decrease_components") is not True:
        raise AssertionError("ordinary macros do not decrease components")

    return {
        "schema": "ordinary-normalized-dispatch-all-n-v1",
        "status": "verified",
        "formal_local_partition": formal,
        "symbolic_root_partition": {
            "total": symbolic_total,
            "unique": symbolic_unique,
            "endpoint_roles": ["singleton", "left", "right"],
            "root_cases": sorted(EXPECTED_ROOT_CASES),
        },
        "finite_regression": {
            "minimum_n": regression.minimum_size,
            "maximum_n": regression.maximum_size,
            "permutations": regression.permutation_count,
            "used_as_universal_proof": False,
        },
        "ordinary_runtime": runtime,
        "coverage": coverage,
        "physical_root_bridge": {
            "constructor": "construct_physical_root_witness",
            "input": "arbitrary normalized permutation with n >= 4",
            "target_relation": "cyclic predecessor/successor",
            "endpoint_roles_derived_from": "actual maximal one/two-pancake runs",
            "root_route_guards_checked": sorted(
                str(row["guard"]) for row in root_routes
            ),
            "bounded_regression_only": {
                "maximum_n": 7,
                "normalized_nonterminal_states": normalized_nonterminal,
                "constructed_witnesses": physical_witnesses,
                "cases_reached": sorted(witness_cases),
                "last_witness": (
                    asdict(largest_regression_witness)
                    if largest_regression_witness is not None
                    else None
                ),
            },
        },
        "all_size_observation_partition": observation_partition,
        "all_size_abstraction": {
            "normalized_runs": "every run has size one or two",
            "root_context": (
                "the two target neighbors outside the top run have one of "
                "three endpoint roles, with one strict order bit in cases 8/9"
            ),
            "spectators": (
                "Lean member_split gives arbitrary prefix/suffix spectators; "
                "the executable gap matcher absorbs any finite number"
            ),
            "observations": (
                "each local position/shape cell is direct or has one of 4,397 "
                "independently replayed zero-flip entailment edges"
            ),
            "universal_evidence": [
                "NormalizedRun.endpointRole_total",
                "physical_classification_total",
                "physical_partition",
                "observation_partition_total",
                "invisible_spectators_absorbed",
            ],
        },
        "proof_scope": {
            "normalized_root_case_total": True,
            "normalized_root_case_unique": True,
            "arbitrary_spectator_gap_abstraction": True,
            "all_observation_cells_covered": True,
            "all_coverage_edges_zero_flip": True,
            "typed_induction_target_absent": True,
            "ordinary_runtime_complete_on_normalized_states": True,
            "record_theorem_use_permitted": True,
        },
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
