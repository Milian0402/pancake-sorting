#!/usr/bin/env python3
"""Finite projection audit for the two hard terminal policy tables.

This module checks only the bounded interface:

* every retained forget and flip row is independently reconstructed;
* every visible-next and hidden-next local projection has a table successor;
* all three hidden token shapes are exercised;
* block anchor entry and return endpoints are distinct locally;
* removing physical-advance classes leaves a finite residual DAG.

It deliberately does not claim that a local class is the next component of an
actual target-cycle history. That all-size premise is supplied only by
``anchored_physical_runtime.py`` and ``proof/AnchoredRuntimeProjection.lean``.
"""
from __future__ import annotations

import argparse
import json
from collections import defaultdict, deque
from pathlib import Path
from typing import Iterable

from anchored_projection_primitives import (
    ObservationDescriptor,
    Projection,
    declared_targets,
    forget_projection,
    is_terminal,
    non_gap_tokens,
    observation_descriptors,
    opposite_port,
    ordinal_containing,
    parse_policy,
    predecessor_edge_present,
    remap_projection,
    start_projection,
    token_at_ordinal,
)
from verify_anchored_terminal_repairs import (
    POLICIES,
    MarkedCase,
    archive_physical_case,
    derive_forgetting,
    derive_reversal,
    marked_key,
    policy_content_sha256,
    verify as verify_local_policies,
)
from verify_published_certificate import parse_certificate, read_certificate


def remap_start(
    source: MarkedCase,
    endpoint: int,
    descriptor: ObservationDescriptor,
) -> Projection:
    return start_projection(source, endpoint, descriptor)


def remap_advance(
    source: Projection,
    descriptor: ObservationDescriptor,
    observed_old: int | None,
) -> Projection:
    return remap_projection(source, descriptor.target_sources, observed_old)


def remap_forget(
    source_state: MarkedCase,
    target_state: MarkedCase,
    source: Projection,
    index: int,
) -> Projection:
    return forget_projection(source_state, target_state, source, index)


def check_projection(state: MarkedCase, projection: Projection) -> None:
    if state.anchor < 0 or state.cursor < 0:
        raise AssertionError("active scan projection lost its policy markers")
    if ordinal_containing(state.base, state.anchor) != projection.anchor:
        raise AssertionError("anchor projects to the wrong visible token")
    if ordinal_containing(state.base, state.cursor) != projection.cursor:
        raise AssertionError("cursor projects to the wrong visible token")
    protected = {
        projection.anchor,
        projection.cursor,
        projection.predecessor,
    }
    if not protected <= projection.visited_visible:
        raise AssertionError("anchor/cursor/predecessor are not in the local prefix")


def residual_dag(
    vertices: Iterable[tuple[str, Projection | None]],
    edges: dict[
        tuple[str, Projection | None],
        set[tuple[str, Projection | None]],
    ],
) -> int:
    vertices = set(vertices)
    indegree = {vertex: 0 for vertex in vertices}
    for source in vertices:
        for target in edges.get(source, ()):
            if target not in vertices:
                raise AssertionError("residual rank edge leaves reachable states")
            indegree[target] += 1
    pending = deque(
        vertex for vertex, degree in indegree.items() if degree == 0
    )
    distance = {vertex: 0 for vertex in vertices}
    visited = 0
    while pending:
        source = pending.popleft()
        visited += 1
        for target in edges.get(source, ()):
            distance[target] = max(distance[target], distance[source] + 1)
            indegree[target] -= 1
            if indegree[target] == 0:
                pending.append(target)
    if visited != len(vertices):
        raise AssertionError(
            "zero-cost finite-window transitions cycle without a projected advance"
        )
    return max(distance.values(), default=0)


def local_anchor_descriptor(
    state: MarkedCase,
    projection: Projection,
    endpoint: int,
) -> tuple[int, int, int]:
    cursor_token = token_at_ordinal(state.base, projection.cursor)
    outward = opposite_port(cursor_token, state.cursor)
    if endpoint != outward:
        raise AssertionError(
            f"active scan observes port {endpoint}, expected cursor outlet {outward}"
        )
    anchor_token = token_at_ordinal(state.base, projection.anchor)
    return_port = opposite_port(anchor_token, state.anchor)
    if anchor_token[0] != anchor_token[1] and return_port == state.anchor:
        raise AssertionError("block anchor return port equals its entry port")
    if not predecessor_edge_present(state, projection):
        raise AssertionError("active scan lost the visible cursor predecessor bond")
    return state.anchor, return_port, outward


def verify_policy_interface(
    path: Path,
    root: MarkedCase,
    leaf: str,
) -> dict[str, object]:
    states, credits, actions, outcomes = parse_policy(path)
    names_by_key = {marked_key(value): name for name, value in states.items()}
    root_name = names_by_key.get(marked_key(root))
    if root_name is None:
        raise AssertionError(f"{leaf}: compiled policy omits archive source")

    start: tuple[str, Projection | None] = (root_name, None)
    reachable = {start}
    pending = deque([start])
    residual: dict[
        tuple[str, Projection | None],
        set[tuple[str, Projection | None]],
    ] = defaultdict(set)

    initial_forgets = initial_scans = active_scans = 0
    visible_classes = hidden_classes = closure_classes = 0
    immediate_closure_classes = 0
    entry_port_classes = visited_nonanchor_classes = 0
    gap_shape_checks = visible_unvisited_checks = 0
    hidden_shapes: set[str] = set()

    while pending:
        node = pending.popleft()
        name, projection = node
        state = states[name]
        if is_terminal(state):
            continue
        action = actions.get(name)
        if action is None:
            raise AssertionError(f"{leaf}:{name}: reachable state has no action")
        kind, argument_text = action.split(":", 1)
        argument = int(argument_text)
        rows = outcomes[(name, action)]
        declared = declared_targets(states, rows)
        successors: set[tuple[str, Projection | None]] = set()
        node_closure_classes = 0

        if kind == "forget":
            derived = derive_forgetting(state, argument)
            if set(declared) != set(derived):
                raise AssertionError(f"{leaf}:{name}: forget fanout changed")
            for target_name in declared.values():
                if projection is None:
                    target_projection = None
                    initial_forgets += 1
                else:
                    target_projection = remap_forget(
                        state,
                        states[target_name],
                        projection,
                        argument,
                    )
                    check_projection(states[target_name], target_projection)
                target = (target_name, target_projection)
                successors.add(target)
                matching = [row for row in rows if row["target"] == target_name]
                if not matching:
                    raise AssertionError("forget target has no table row")
                if (
                    int(matching[0]["cost"]) == 0
                    and credits[name] == credits[target_name]
                ):
                    residual[node].add(target)

        elif kind == "observe":
            descriptors = observation_descriptors(state, argument)
            if projection is None:
                initial_scans += 1
                source_ordinal = ordinal_containing(state.base, argument)
                source_token = token_at_ordinal(state.base, source_ordinal)
                source_return_port = opposite_port(source_token, argument)
                for key, descriptor_rows in descriptors.items():
                    target_name = declared.get(key)
                    for descriptor in descriptor_rows:
                        immediate_close = (
                            descriptor.kind == "tracked"
                            and descriptor.other_ordinal == source_ordinal
                        )
                        if immediate_close:
                            if len(non_gap_tokens(state.base)) != 1:
                                raise AssertionError(
                                    "same-token closure class appears before the "
                                    "visible window has one component"
                                )
                            if descriptor.other_endpoint != source_return_port:
                                raise AssertionError(
                                    "one-token closure class uses the anchor entry port"
                                )
                            if not is_terminal(descriptor.child):
                                raise AssertionError(
                                    "same-token closure class is not terminal"
                                )
                            if (
                                target_name is not None
                                and not is_terminal(states[target_name])
                            ):
                                raise AssertionError(
                                    "declared immediate closure is not terminal"
                                )
                            closure_classes += 1
                            immediate_closure_classes += 1
                            node_closure_classes += 1
                            continue

                        if target_name is None:
                            if is_terminal(descriptor.child):
                                raise AssertionError(
                                    "terminal initial class is not exact same-token closure"
                                )
                            raise AssertionError(
                                f"{leaf}:{name}: initial projection class is uncovered"
                            )
                        if is_terminal(states[target_name]):
                            raise AssertionError(
                                "nonclosure initial class targets terminal"
                            )
                        target_projection = remap_start(
                            state, argument, descriptor
                        )
                        check_projection(states[target_name], target_projection)
                        successors.add((target_name, target_projection))
                        if descriptor.kind == "tracked":
                            visible_classes += 1
                        else:
                            hidden_classes += 1
                            gap_shape_checks += 1
                            if descriptor.shape is None:
                                raise AssertionError("hidden class lost its token shape")
                            hidden_shapes.add(descriptor.shape)
            else:
                active_scans += 1
                check_projection(state, projection)
                entry_port, return_port, _outward = local_anchor_descriptor(
                    state, projection, argument
                )

                for key, descriptor_rows in descriptors.items():
                    for descriptor in descriptor_rows:
                        if descriptor.kind == "tracked":
                            if descriptor.other_ordinal is None:
                                raise AssertionError("tracked class lost ordinal")
                            other = descriptor.other_ordinal
                            if other == projection.anchor:
                                if descriptor.other_endpoint == return_port:
                                    closure_classes += 1
                                    node_closure_classes += 1
                                elif descriptor.other_endpoint == entry_port:
                                    entry_port_classes += 1
                                else:
                                    raise AssertionError(
                                        "anchor class exposed an unknown port"
                                    )
                                continue
                            if other in projection.visited_visible:
                                visited_nonanchor_classes += 1
                                continue
                            target_name = declared.get(key)
                            if target_name is None:
                                raise AssertionError(
                                    f"{leaf}:{name}: visible-next class uncovered"
                                )
                            if is_terminal(states[target_name]):
                                raise AssertionError(
                                    "visible nonanchor class targets terminal"
                                )
                            target_projection = remap_advance(
                                projection, descriptor, other
                            )
                            check_projection(
                                states[target_name], target_projection
                            )
                            successors.add((target_name, target_projection))
                            visible_classes += 1
                            visible_unvisited_checks += 1
                        else:
                            target_name = declared.get(key)
                            if target_name is None:
                                raise AssertionError(
                                    f"{leaf}:{name}: hidden-next class uncovered"
                                )
                            if is_terminal(states[target_name]):
                                raise AssertionError(
                                    "hidden nonanchor class targets terminal"
                                )
                            target_projection = remap_advance(
                                projection, descriptor, None
                            )
                            check_projection(
                                states[target_name], target_projection
                            )
                            successors.add((target_name, target_projection))
                            hidden_classes += 1
                            gap_shape_checks += 1
                            if descriptor.shape is None:
                                raise AssertionError("hidden class lost its token shape")
                            hidden_shapes.add(descriptor.shape)
                # Actual observation edges are removed by the all-size runtime,
                # not by this finite audit. Here we retain only non-observation
                # constant-energy transitions in the residual graph.

        elif kind == "flip":
            derived = derive_reversal(state, argument)
            if set(declared) != set(derived):
                raise AssertionError(f"{leaf}:{name}: flip fanout changed")
            for target_name in declared.values():
                target = (target_name, None)
                successors.add(target)
                matching = [row for row in rows if row["target"] == target_name]
                if not matching:
                    raise AssertionError("flip target has no table row")
                if (
                    int(matching[0]["cost"]) == 0
                    and credits[name] == credits[target_name]
                ):
                    residual[node].add(target)
        else:
            raise AssertionError(f"{leaf}:{name}: unsupported action {action}")

        if not successors and node_closure_classes == 0:
            raise AssertionError(f"{leaf}:{name}: no local projection class remains")
        for target in successors:
            if target not in reachable:
                reachable.add(target)
                pending.append(target)

    expected_shapes = {"singleton", "forward-block", "reverse-block"}
    if initial_forgets == 0 or initial_scans == 0 or active_scans == 0:
        raise AssertionError(f"{leaf}: finite scan phases were not all exercised")
    if visible_classes == 0 or hidden_classes == 0:
        raise AssertionError(f"{leaf}: missing visible or hidden projection class")
    if closure_classes == 0 or immediate_closure_classes == 0:
        raise AssertionError(f"{leaf}: local anchor closure classes are absent")
    if gap_shape_checks == 0 or visible_unvisited_checks == 0:
        raise AssertionError(f"{leaf}: finite projection coverage is incomplete")
    if hidden_shapes != expected_shapes:
        raise AssertionError(
            f"{leaf}: hidden shape universe changed: {sorted(hidden_shapes)}"
        )

    return {
        "leaf": leaf,
        "policy_states": len(states),
        "reachable_projection_states": len(reachable),
        "initial_forget_steps": initial_forgets,
        "initial_scan_starts": initial_scans,
        "active_scan_states": active_scans,
        "visible_next_projection_classes": visible_classes,
        "hidden_next_projection_classes": hidden_classes,
        "anchor_return_projection_classes": closure_classes,
        "immediate_anchor_projection_classes": immediate_closure_classes,
        "entry_port_projection_classes": entry_port_classes,
        "visited_nonanchor_projection_classes": visited_nonanchor_classes,
        "hidden_shapes": sorted(hidden_shapes),
        "gap_shape_checks": gap_shape_checks,
        "visible_unvisited_checks": visible_unvisited_checks,
        "residual_window_rank": residual_dag(reachable, residual),
        "canonical_id_growth_used_as_rank": False,
    }


def verify(certificate: Path, policy_dir: Path) -> dict[str, object]:
    local = verify_local_policies(certificate, policy_dir)
    archive = {
        case.name: case
        for case in parse_certificate(
            read_certificate(certificate).decode("ascii")
        )
    }
    policies = []
    for spec in POLICIES:
        path = policy_dir / spec.filename
        if policy_content_sha256(path) != spec.content_sha256:
            raise AssertionError(f"{spec.leaf}: retained policy changed")
        policies.append(
            verify_policy_interface(
                path,
                archive_physical_case(archive[spec.leaf].states[0]),
                spec.leaf,
            )
        )
    return {
        "schema": "anchored-policy-finite-projection-v3",
        "status": "verified",
        "local_policy_certificate": local,
        "policies": policies,
        "projection_classes": [
            "anchor return endpoint",
            "visible unvisited component and incoming endpoint",
            "hidden singleton in a gap",
            "hidden forward block in a gap",
            "hidden reverse block in a gap",
        ],
        "finite_scope": {
            "policy_rows_independently_replayed": True,
            "visible_next_classes_covered": True,
            "hidden_next_shapes_covered": True,
            "block_entry_return_distinguished_locally": True,
            "residual_finite_window_dag": True,
            "canonical_id_growth_used_as_rank": False,
            "record_theorem_use_permitted": False,
        },
        "all_size_history_source": None,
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
