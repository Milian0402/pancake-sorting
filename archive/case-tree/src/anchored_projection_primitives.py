#!/usr/bin/env python3
"""Theorem-neutral finite projection primitives for anchored policy tables.

This module parses compiled policy rows and enumerates their bounded local
observation projections. It deliberately contains no all-size cycle theorem and
exports no proof-scope booleans. Stable physical target-cycle semantics are
provided only by ``proof/AnchoredPortCycle.lean`` and composed in
``verify_anchored_policy_bisimulation.py``.
"""
from __future__ import annotations

import csv
import gzip
from collections import defaultdict
from dataclasses import dataclass
from pathlib import Path
from typing import Iterable, Sequence

from cyclic_cases import Case, edge, graph_components, token_ids
from verify_anchored_terminal_repairs import (
    MarkedCase,
    canonical_marked,
    capacities,
    marked_key,
    parse_edges,
    parse_marker,
    parse_tokens,
)


@dataclass(frozen=True, slots=True)
class Projection:
    """Visible ordinals of an external stable physical scan history."""

    anchor: int
    cursor: int
    predecessor: int
    visited_visible: frozenset[int]
    forgotten_visited: bool = False


@dataclass(frozen=True, slots=True)
class ObservationDescriptor:
    """One bounded local representation of a policy observation outcome."""

    kind: str
    child: MarkedCase
    target_sources: tuple[int | None, ...]
    other_endpoint: int | None = None
    other_ordinal: int | None = None
    gap_index: int | None = None
    shape: str | None = None


def open_policy(path: Path):
    if path.suffix == ".gz":
        return gzip.open(path, "rt", encoding="ascii", newline="")
    return path.open("r", encoding="ascii", newline="")


def non_gap_tokens(case: Case) -> tuple[tuple[int, int], ...]:
    return tuple(token for token in case.tokens if token is not None)


def ordinal_containing(case: Case, endpoint: int) -> int:
    matches = [
        ordinal
        for ordinal, token in enumerate(non_gap_tokens(case))
        if endpoint in token
    ]
    if len(matches) != 1:
        raise AssertionError(
            f"endpoint {endpoint} belongs to {len(matches)} visible components"
        )
    return matches[0]


def full_index_to_ordinal(case: Case, index: int) -> int:
    if not 0 <= index < len(case.tokens) or case.tokens[index] is None:
        raise AssertionError("action does not identify a visible component")
    return sum(token is not None for token in case.tokens[:index])


def opposite_port(token: tuple[int, int], entry: int) -> int:
    left, right = token
    if entry == left:
        return right
    if entry == right:
        return left
    raise AssertionError(f"entry endpoint {entry} is not in token {token}")


def token_at_ordinal(case: Case, ordinal: int) -> tuple[int, int]:
    tokens = non_gap_tokens(case)
    if not 0 <= ordinal < len(tokens):
        raise AssertionError("visible component ordinal is outside the state")
    return tokens[ordinal]


def canonical_child(
    tokens: Sequence[tuple[int, int] | None],
    edges: Iterable[tuple[int, int]],
    cycle: bool,
    cursor: int,
    anchor: int,
    phase: int,
    target_sources: Sequence[int | None],
) -> tuple[MarkedCase, tuple[int | None, ...]]:
    child = canonical_marked(tokens, edges, cycle, cursor, anchor, phase)
    sources = tuple(target_sources)
    if len(sources) != len(non_gap_tokens(child.base)):
        raise AssertionError(
            "canonicalization changed the non-gap component order"
        )
    return child, sources


def observation_descriptors(
    source: MarkedCase, endpoint: int
) -> dict[tuple, tuple[ObservationDescriptor, ...]]:
    """Enumerate all bounded local outcomes without assigning physical identity."""

    base = source.base
    room = capacities(base)
    if base.cycle or room.get(endpoint, 0) <= 0:
        raise AssertionError("observation endpoint is not a free physical port")

    anchor = source.anchor if source.anchor >= 0 else endpoint
    old_count = len(non_gap_tokens(base))
    rows: dict[tuple, list[ObservationDescriptor]] = defaultdict(list)

    for other in sorted(room):
        if (
            other == endpoint
            or room[other] <= 0
            or edge(endpoint, other) in base.edges
        ):
            continue
        other_ordinal = ordinal_containing(base, other)
        joining = edge(endpoint, other)
        components, cycles = graph_components(base, joining)
        if cycles:
            if cycles != 1 or len(components) != 1:
                continue
            tokens = tuple(token for token in base.tokens if token is not None)
            sources = tuple(range(old_count))
            child, sources = canonical_child(
                tokens,
                base.edges | {joining},
                True,
                other,
                anchor,
                source.phase,
                sources,
            )
        else:
            sources = tuple(range(old_count))
            child, sources = canonical_child(
                base.tokens,
                base.edges | {joining},
                False,
                other,
                anchor,
                source.phase,
                sources,
            )
        descriptor = ObservationDescriptor(
            "tracked",
            child,
            sources,
            other_endpoint=other,
            other_ordinal=other_ordinal,
        )
        rows[marked_key(child)].append(descriptor)

    ids = token_ids(base.tokens)
    if not ids:
        raise AssertionError("observation state has no tracked endpoint")
    fresh = max(ids) + 1
    other_end = fresh + 1
    shapes = (
        ("singleton", (fresh, fresh)),
        ("forward-block", (fresh, other_end)),
        ("reverse-block", (other_end, fresh)),
    )
    for gap_index, token in enumerate(base.tokens):
        if token is not None:
            continue
        insertion_ordinal = sum(
            item is not None for item in base.tokens[:gap_index]
        )
        for shape_name, shape in shapes:
            tokens = (
                base.tokens[:gap_index]
                + (None, shape, None)
                + base.tokens[gap_index + 1 :]
            )
            sources = list(range(old_count))
            sources.insert(insertion_ordinal, None)
            child, normalized_sources = canonical_child(
                tokens,
                base.edges | {edge(endpoint, fresh)},
                False,
                fresh,
                anchor,
                source.phase,
                sources,
            )
            descriptor = ObservationDescriptor(
                "gap",
                child,
                normalized_sources,
                gap_index=gap_index,
                shape=shape_name,
            )
            rows[marked_key(child)].append(descriptor)

    return {
        key: tuple(descriptors)
        for key, descriptors in rows.items()
    }


def parse_policy(path: Path) -> tuple[
    dict[str, MarkedCase],
    dict[str, int],
    dict[str, str],
    dict[tuple[str, str], tuple[dict[str, str], ...]],
]:
    states: dict[str, MarkedCase] = {}
    credits: dict[str, int] = {}
    actions: dict[str, str] = {}
    outcomes: dict[tuple[str, str], list[dict[str, str]]] = defaultdict(list)
    with open_policy(path) as handle:
        rows = list(csv.DictReader(handle, delimiter="\t"))
    if not rows:
        raise AssertionError(f"{path}: empty policy")
    for row in rows:
        name = row["state"]
        cycle, cursor, anchor = parse_marker(row["marker"])
        state = canonical_marked(
            parse_tokens(row["tokens"]),
            parse_edges(row["edges"]),
            cycle,
            cursor,
            anchor,
            int(row["phase"]),
        )
        previous = states.setdefault(name, state)
        if previous != state:
            raise AssertionError(f"{name}: inconsistent state definition")
        credit = int(row["credit"])
        if name in credits and credits[name] != credit:
            raise AssertionError(f"{name}: inconsistent credit")
        credits[name] = credit
        if row["action"] == "terminal":
            continue
        old = actions.setdefault(name, row["action"])
        if old != row["action"]:
            raise AssertionError(f"{name}: multiple selected actions")
        outcomes[(name, row["action"])].append(row)
    return (
        states,
        credits,
        actions,
        {key: tuple(value) for key, value in outcomes.items()},
    )


def is_terminal(state: MarkedCase) -> bool:
    return (
        state.base.cycle
        and len(state.base.tokens) == 1
        and state.base.tokens[0] is not None
    )


def declared_targets(
    states: dict[str, MarkedCase],
    rows: Sequence[dict[str, str]],
) -> dict[tuple, str]:
    result: dict[tuple, str] = {}
    for row in rows:
        target = row["target"]
        if target not in states:
            raise AssertionError(f"policy row targets unknown state {target}")
        key = marked_key(states[target])
        previous = result.setdefault(key, target)
        if previous != target:
            raise AssertionError("one canonical child has two policy targets")
    return result


def remap_projection(
    source: Projection,
    target_sources: Sequence[int | None],
    observed_old: int | None,
) -> Projection:
    old_to_new = {
        old: new
        for new, old in enumerate(target_sources)
        if old is not None
    }
    protected = (source.anchor, source.cursor, source.predecessor)
    if any(index not in old_to_new for index in protected):
        raise AssertionError("transition discarded anchor, cursor, or predecessor")

    if observed_old is None:
        new_indices = [
            index for index, old in enumerate(target_sources) if old is None
        ]
        if len(new_indices) != 1:
            raise AssertionError("gap observation did not insert exactly one component")
        new_cursor = new_indices[0]
    else:
        if observed_old not in old_to_new:
            raise AssertionError("tracked observed component disappeared")
        new_cursor = old_to_new[observed_old]

    mapped_visited = {
        old_to_new[index]
        for index in source.visited_visible
        if index in old_to_new
    }
    mapped_visited.add(new_cursor)
    hidden = source.forgotten_visited or any(
        index not in old_to_new for index in source.visited_visible
    )
    return Projection(
        anchor=old_to_new[source.anchor],
        cursor=new_cursor,
        predecessor=old_to_new[source.cursor],
        visited_visible=frozenset(mapped_visited),
        forgotten_visited=hidden,
    )


def check_markers(state: MarkedCase, projection: Projection) -> None:
    if state.anchor < 0 or state.cursor < 0:
        raise AssertionError("active physical projection lost its markers")
    if ordinal_containing(state.base, state.anchor) != projection.anchor:
        raise AssertionError("anchor marker and physical projection disagree")
    if ordinal_containing(state.base, state.cursor) != projection.cursor:
        raise AssertionError("cursor marker and physical projection disagree")
    required = {
        projection.anchor,
        projection.cursor,
        projection.predecessor,
    }
    if not required <= projection.visited_visible:
        raise AssertionError("protected ghost components are not marked visited")


def predecessor_edge_present(
    state: MarkedCase, projection: Projection
) -> bool:
    predecessor = token_at_ordinal(state.base, projection.predecessor)
    return any(
        edge(state.cursor, endpoint) in state.base.edges
        for endpoint in set(predecessor)
    )


def start_projection(
    source: MarkedCase,
    endpoint: int,
    descriptor: ObservationDescriptor,
) -> Projection:
    anchor_old = ordinal_containing(source.base, endpoint)
    old_to_new = {
        old: new
        for new, old in enumerate(descriptor.target_sources)
        if old is not None
    }
    if descriptor.kind == "tracked":
        if descriptor.other_ordinal is None:
            raise AssertionError("tracked descriptor lost its source ordinal")
        cursor_old = descriptor.other_ordinal
        if anchor_old == cursor_old:
            raise AssertionError("initial scan joined a component to itself")
        projection = Projection(
            anchor=old_to_new[anchor_old],
            cursor=old_to_new[cursor_old],
            predecessor=old_to_new[anchor_old],
            visited_visible=frozenset(
                {old_to_new[anchor_old], old_to_new[cursor_old]}
            ),
        )
    elif descriptor.kind == "gap":
        new_indices = [
            index
            for index, old in enumerate(descriptor.target_sources)
            if old is None
        ]
        if len(new_indices) != 1:
            raise AssertionError("initial gap observation did not add one component")
        projection = Projection(
            anchor=old_to_new[anchor_old],
            cursor=new_indices[0],
            predecessor=old_to_new[anchor_old],
            visited_visible=frozenset(
                {old_to_new[anchor_old], new_indices[0]}
            ),
        )
    else:
        raise AssertionError(f"unknown descriptor kind {descriptor.kind}")
    check_markers(descriptor.child, projection)
    return projection


def forget_projection(
    source_state: MarkedCase,
    target_state: MarkedCase,
    source: Projection,
    full_index: int,
) -> Projection:
    dropped = full_index_to_ordinal(source_state.base, full_index)
    if dropped in {source.anchor, source.cursor, source.predecessor}:
        raise AssertionError("forget removed a protected ghost component")

    old_count = len(non_gap_tokens(source_state.base))
    target_sources = tuple(index for index in range(old_count) if index != dropped)
    if len(target_sources) != len(non_gap_tokens(target_state.base)):
        raise AssertionError("forget transition changed more than one component")
    old_to_new = {old: new for new, old in enumerate(target_sources)}
    hidden = source.forgotten_visited or dropped in source.visited_visible
    target = Projection(
        anchor=old_to_new[source.anchor],
        cursor=old_to_new[source.cursor],
        predecessor=old_to_new[source.predecessor],
        visited_visible=frozenset(
            old_to_new[index]
            for index in source.visited_visible
            if index != dropped
        ),
        forgotten_visited=hidden,
    )
    check_markers(target_state, target)
    return target


def physical_identity_guard(
    next_component: object,
    anchor_component: object,
    visited_components: frozenset[object],
) -> str:
    """Classify a stable identity before bounded canonical projection."""

    if next_component == anchor_component:
        return "close"
    if next_component in visited_components:
        raise AssertionError("nonanchor physical component revisited")
    return "advance"
