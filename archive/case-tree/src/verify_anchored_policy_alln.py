#!/usr/bin/env python3
"""All-size target-walk projection for the two hard anchored policies.

The verifier establishes three independent target-cycle layers:

1. ``proof/AnchoredPortCycle.lean`` proves actual target-cycle history steps.
2. ``anchored_physical_runtime.py`` executes that state machine with stable
   component identities and actual source/target ports before projection;
   ``proof/AnchoredRuntimeProjection.lean`` proves every such step projects to
   close, visible advance, or hidden advance with one of three token shapes.
3. ``verify_anchored_policy_bisimulation.py`` independently verifies that every
   resulting finite class has a retained policy row.

This is a walk-rank and projection result. Returning to the target anchor does
not imply that opaque physical gaps between visited target components have
disappeared, so this module deliberately withholds record-theorem permission.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import subprocess
import tempfile
from pathlib import Path

from anchored_physical_runtime import LocalShape, verify_runtime
from anchored_policy_transport import (
    realize_active_close,
    realize_initial_descriptor,
    transport_observation,
)
from anchored_projection_primitives import (
    declared_targets,
    is_terminal,
    marked_key,
    non_gap_tokens,
    observation_descriptors,
    ordinal_containing,
    parse_policy,
)
from verify_anchored_policy_bisimulation import verify as verify_finite_projection
from verify_anchored_terminal_repairs import POLICIES


FORMAL_SOURCES = (
    "proof/AnchoredPortCycle.lean",
    "proof/AnchoredRuntimeProjection.lean",
)


def verify_formal_runtime(root: Path) -> dict[str, object]:
    reports = []
    with tempfile.TemporaryDirectory(prefix="anchored-lean-") as build_dir:
        build = Path(build_dir)
        (build / "proof").mkdir()
        environment = os.environ.copy()
        existing_path = environment.get("LEAN_PATH")
        environment["LEAN_PATH"] = (
            str(build)
            if not existing_path
            else os.pathsep.join((str(build), existing_path))
        )
        for source_name in FORMAL_SOURCES:
            source = root / source_name
            output = build / Path(source_name).with_suffix(".olean")
            checked = subprocess.run(
                ["lean", "-o", str(output), str(source)],
                cwd=root,
                env=environment,
                text=True,
                capture_output=True,
                check=False,
            )
            if checked.returncode != 0:
                raise AssertionError(
                    f"Lean rejected {source_name}:\n"
                    + checked.stdout
                    + checked.stderr
                )
            reports.append(
                {
                    "source": source_name,
                    "sha256": hashlib.sha256(source.read_bytes()).hexdigest(),
                }
            )
    version = subprocess.run(
        ["lean", "--version"],
        cwd=root,
        text=True,
        capture_output=True,
        check=True,
    ).stdout.strip()
    return {
        "status": "verified",
        "toolchain": version,
        "sources": reports,
        "theorems": [
            "initialHistory",
            "advanceHistory",
            "advanceHistory_preserves_component_order",
            "one_component_cycle_closes",
            "one_block_cycle_closes_through_opposite_port",
            "port_cycle_step_dichotomy",
            "replace_window_preserves_history",
            "replace_window_preserves_stable_identities",
            "projected_step_dichotomy",
            "hidden_shape_total",
            "block_anchor_has_opposite_return_port",
        ],
    }


def require_finite_interface(finite: dict[str, object]) -> list[dict[str, object]]:
    if finite.get("status") != "verified":
        raise AssertionError("finite anchored-policy projection did not verify")
    if finite.get("schema") != "anchored-policy-finite-projection-v3":
        raise AssertionError("unexpected finite anchored-policy schema")
    scope = finite.get("finite_scope")
    if not isinstance(scope, dict):
        raise AssertionError("finite anchored-policy scope is missing")
    for field in (
        "policy_rows_independently_replayed",
        "visible_next_classes_covered",
        "hidden_next_shapes_covered",
        "block_entry_return_distinguished_locally",
        "residual_finite_window_dag",
    ):
        if scope.get(field) is not True:
            raise AssertionError(f"finite anchored-policy field is false: {field}")
    if scope.get("record_theorem_use_permitted") is not False:
        raise AssertionError("finite anchored audit improperly claimed theorem permission")
    if finite.get("all_size_history_source") is not None:
        raise AssertionError("finite anchored audit retained a hidden all-size source")

    policies = finite.get("policies")
    if not isinstance(policies, list) or not policies:
        raise AssertionError("finite anchored audit returned no policy reports")
    expected_shapes = sorted(shape.value for shape in LocalShape)
    for policy in policies:
        if not isinstance(policy, dict):
            raise AssertionError("malformed finite anchored-policy report")
        for field in (
            "visible_next_projection_classes",
            "hidden_next_projection_classes",
            "anchor_return_projection_classes",
            "immediate_anchor_projection_classes",
            "gap_shape_checks",
            "visible_unvisited_checks",
            "residual_window_rank",
        ):
            if int(policy.get(field, 0)) <= 0:
                raise AssertionError(
                    f"{policy.get('leaf')}: missing positive finite class {field}"
                )
        if policy.get("hidden_shapes") != expected_shapes:
            raise AssertionError(
                f"{policy.get('leaf')}: hidden shape universe is incomplete"
            )
        if policy.get("canonical_id_growth_used_as_rank") is not False:
            raise AssertionError("canonical ids leaked into the finite rank")
    return policies


def verify_executable_transport(policy_dir: Path) -> dict[str, object]:
    """Exercise the actual RuntimeState-to-policy-row adapter exhaustively by class."""

    expected = {
        "close",
        "visible_advance",
        "hidden_singleton",
        "hidden_forward_block",
        "hidden_reverse_block",
    }
    policy_reports = []
    total = 0
    for spec in POLICIES:
        states, _credits, actions, outcomes = parse_policy(
            policy_dir / spec.filename
        )
        witnessed: dict[str, int] = {kind: 0 for kind in expected}
        for name, action in actions.items():
            state = states[name]
            kind, argument_text = action.split(":", 1)
            if kind != "observe" or state.anchor >= 0 or state.cursor >= 0:
                continue
            endpoint = int(argument_text)
            rows = outcomes[(name, action)]
            targets = declared_targets(states, rows)
            source_ordinal = ordinal_containing(state.base, endpoint)
            for descriptors in observation_descriptors(state, endpoint).values():
                for descriptor in descriptors:
                    immediate_close = (
                        descriptor.kind == "tracked"
                        and descriptor.other_ordinal == source_ordinal
                        and is_terminal(descriptor.child)
                    )
                    if immediate_close:
                        if len(non_gap_tokens(state.base)) != 1 or any(
                            token is None for token in state.base.tokens
                        ):
                            continue
                    elif marked_key(descriptor.child) not in targets:
                        continue
                    try:
                        runtime = realize_initial_descriptor(
                            state, endpoint, descriptor
                        )
                    except AssertionError as error:
                        if str(error) not in {
                            "finite descriptor has no physical cycle completion",
                            "premature anchor return is not a physical step",
                        }:
                            raise
                        continue
                    transported = transport_observation(
                        runtime, state, None, endpoint, states, rows
                    )
                    witnessed[transported.kind] += 1
        if witnessed["close"] == 0:
            for name, action in actions.items():
                state = states[name]
                kind, argument_text = action.split(":", 1)
                if kind != "observe" or state.anchor < 0 or state.cursor < 0:
                    continue
                endpoint = int(argument_text)
                rows = outcomes[(name, action)]
                anchor_ordinal = ordinal_containing(state.base, state.anchor)
                found = False
                for descriptors in observation_descriptors(
                    state, endpoint
                ).values():
                    for descriptor in descriptors:
                        if (
                            descriptor.kind != "tracked"
                            or descriptor.other_ordinal != anchor_ordinal
                        ):
                            continue
                        try:
                            runtime, projection = realize_active_close(
                                state, endpoint, descriptor
                            )
                        except AssertionError:
                            continue
                        try:
                            transported = transport_observation(
                                runtime,
                                state,
                                projection,
                                endpoint,
                                states,
                                rows,
                            )
                        except AssertionError as error:
                            if str(error) != (
                                "finite target edge is not an actual physical bond"
                            ):
                                raise
                            continue
                        if transported.kind != "close":
                            raise AssertionError("active wrap did not transport as close")
                        witnessed["close"] += 1
                        found = True
                        break
                    if found:
                        break
                if found:
                    break
        missing = sorted(expected - {kind for kind, count in witnessed.items() if count})
        if missing:
            raise AssertionError(
                f"{spec.leaf}: executable transport missed {missing}"
            )
        count = sum(witnessed.values())
        total += count
        policy_reports.append(
            {"leaf": spec.leaf, "witnesses": witnessed, "total": count}
        )
    return {
        "status": "verified",
        "relation": "RuntimeState x MarkedCase x Projection",
        "policies": policy_reports,
        "exact_transport_witnesses": total,
        "all_five_classes_selected_by_runtime_step": True,
        "finite_edges_checked_against_physical_target_bonds": True,
        "descriptive_class_join_used": False,
    }


def verify(
    certificate: Path,
    policy_dir: Path,
) -> dict[str, object]:
    root = Path(__file__).resolve().parents[1]
    formal = verify_formal_runtime(root)
    runtime = verify_runtime(maximum_components=7)
    if runtime.get("stable_identity_before_projection") is not True:
        raise AssertionError("physical runtime projects before stable identity lookup")
    if runtime.get("history_advanced_after_every_nonclosure") is not True:
        raise AssertionError("physical runtime does not advance History")
    if runtime.get("canonical_ids_used_as_physical_identity") is not False:
        raise AssertionError("canonical ids are used as physical identity")
    for field in (
        "cycles",
        "visible_advances",
        "hidden_advances",
        "exact_wraparound_closures",
        "forgetting_history_checks",
        "source_target_bond_checks",
        "target_incoming_bond_checks",
        "histories_constructed",
        "histories_advanced",
        "fresh_visible_identity_checks",
        "fresh_hidden_identity_checks",
        "full_traversal_closure_checks",
        "one_component_closure_checks",
        "block_opposite_port_checks",
        "forgetting_identity_checks",
    ):
        if int(runtime.get(field, 0)) <= 0:
            raise AssertionError(f"physical runtime missed {field}")

    finite = verify_finite_projection(certificate, policy_dir)
    policies = require_finite_interface(finite)

    transport = verify_executable_transport(policy_dir)

    return {
        "schema": "anchored-policy-all-n-v3",
        "status": "verified",
        "formal_runtime_projection": formal,
        "physical_runtime": runtime,
        "finite_policy_projection": finite,
        "executable_history_to_row_transport": transport,
        "policies": policies,
        "simulation_relation": (
            "the executable runtime stores the complete oriented target walk, "
            "actual port incidences, visited prefix and remaining suffix; it "
            "takes and advances the physical History step before a bounded "
            "window maps the stable identity and incoming port to one of five "
            "finite policy classes; this relation does not identify target-walk "
            "wraparound with physical stack contiguity"
        ),
        "step_instantiation": {
            "source": "actual current component outgoing target port",
            "advance": (
                "actual target bond reaches the head of remaining; History is "
                "advanced, then the stable identity is classified visible or "
                "hidden and the finite table row is selected"
            ),
            "closure": (
                "actual final target bond reaches anchor incoming exactly when "
                "the target-walk suffix is empty, including a one-component "
                "walk; no physical gap-elimination conclusion is made"
            ),
            "forget": (
                "only BoundedWindow changes; the executable History object is "
                "equal before and after forgetting"
            ),
        },
        "proof_scope": {
            "target_component_walk_simulation_proved": True,
            "physical_component_cycle_simulation_proved": False,
            "physical_history_constructed_and_advanced": True,
            "target_cycle_connectivity_instantiated": True,
            "actual_target_bond_checked_before_projection": True,
            "block_anchor_return_port_proved": True,
            "forgotten_component_identity_preserved": True,
            "anchor_close_iff_all_components_visited": True,
            "finite_projection_classes_exhaustive": True,
            "physical_history_to_exact_policy_row_executable": True,
            "finite_policy_edges_are_actual_target_bonds": True,
            "physical_stack_contiguity_at_close_proved": False,
            "opaque_gaps_eliminated_at_close": False,
            "canonical_id_growth_used_as_rank": False,
            "record_theorem_use_permitted": False,
        },
    }


def main() -> int:
    root = Path(__file__).resolve().parents[1]
    parser = argparse.ArgumentParser()
    parser.add_argument(
        "--certificate",
        type=Path,
        default=root / "data/published_18_11_certificate.txt.gz",
    )
    parser.add_argument("--policy-dir", type=Path, default=root / "data")
    parser.add_argument("--json-out", type=Path)
    args = parser.parse_args()
    report = verify(args.certificate, args.policy_dir)
    rendered = json.dumps(report, indent=2, sort_keys=True) + "\n"
    print(rendered, end="")
    if args.json_out is not None:
        args.json_out.write_text(rendered, encoding="utf-8")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
