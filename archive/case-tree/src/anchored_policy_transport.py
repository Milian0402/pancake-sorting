"""Executable transport from a physical scan step to one policy-table row.

The finite policy verifier and the physical target-cycle runtime use different
state types.  This module is the deliberately small adapter between them.  It
checks the complete representation relation before selecting a descriptor; a
shared class name is not accepted as evidence.
"""
from __future__ import annotations

from dataclasses import dataclass
from itertools import permutations, product
from typing import Mapping, Sequence

from anchored_physical_runtime import (
    BoundedWindow,
    GapSlot,
    History,
    LocalShape,
    PhysicalComponent,
    PhysicalCycle,
    ProjectedClose,
    ProjectedHiddenAdvance,
    ProjectedVisibleAdvance,
    RuntimeState,
    TargetBond,
    VisibleSlot,
)
from anchored_projection_primitives import (
    ObservationDescriptor,
    Projection,
    declared_targets,
    marked_key,
    non_gap_tokens,
    observation_descriptors,
    opposite_port,
    remap_projection,
    start_projection,
    token_at_ordinal,
)
from cyclic_cases import edge
from verify_anchored_terminal_repairs import MarkedCase


@dataclass(frozen=True, slots=True)
class TransportedObservation:
    """The unique finite outcome selected by one actual physical step."""

    kind: str
    descriptor: ObservationDescriptor
    target_name: str | None
    target_projection: Projection | None
    source_endpoint: int


def _component_for_visible_token(
    identity: object,
    token: tuple[int, int],
    *,
    incoming: int | None = None,
    outgoing: int | None = None,
) -> tuple[PhysicalComponent, VisibleSlot]:
    left, right = token
    if left == right:
        component = PhysicalComponent(
            identity, left, left, left, left, LocalShape.SINGLETON
        )
        return component, VisibleSlot(identity, ((left, left),))
    incoming = left if incoming is None else incoming
    outgoing = right if outgoing is None else outgoing
    if {incoming, outgoing} != {left, right}:
        raise AssertionError("visible component ports do not match its token")
    shape = (
        LocalShape.FORWARD_BLOCK
        if incoming == left
        else LocalShape.REVERSE_BLOCK
    )
    component = PhysicalComponent(
        identity, incoming, outgoing, left, right, shape
    )
    return component, VisibleSlot(identity, ((left, left), (right, right)))


def _component_for_hidden(
    identity: object,
    shape: LocalShape,
) -> PhysicalComponent:
    first = (identity, "first")
    second = first if shape is LocalShape.SINGLETON else (identity, "second")
    if shape is LocalShape.REVERSE_BLOCK:
        left, right = second, first
    else:
        left, right = first, second
    return PhysicalComponent(
        identity, first, second, left, right, shape
    )


def _state_edges_in_cycle(
    state: MarkedCase,
    cycle: PhysicalCycle,
) -> bool:
    bonds = {
        frozenset(
            {
                (bond.source_identity, bond.source_port),
                (bond.target_identity, bond.target_port),
            }
        )
        for bond in cycle.bonds
    }
    endpoint_bindings: dict[int, tuple[object, object]] = {}
    visible_ordinal = 0
    for token in state.base.tokens:
        if token is None:
            continue
        identity = ("visible", visible_ordinal)
        endpoint_bindings[token[0]] = (identity, token[0])
        endpoint_bindings[token[1]] = (identity, token[1])
        visible_ordinal += 1
    return all(
        frozenset(
            {endpoint_bindings[first], endpoint_bindings[second]}
        )
        in bonds
        for first, second in state.base.edges
    )


def _initial_cycle_and_slots(
    state: MarkedCase,
    endpoint: int,
    descriptor: ObservationDescriptor,
    visible_ids: list[object],
    gap_ids: dict[int, list[object]],
    target_identity: object,
    source_ordinal: int,
) -> tuple[PhysicalCycle, dict[int, VisibleSlot]]:
    """Complete all known finite bonds to one physical target cycle."""

    tokens = non_gap_tokens(state.base)
    variants: dict[object, list[tuple[PhysicalComponent, VisibleSlot | None]]] = {}
    for ordinal, token in enumerate(tokens):
        identity = visible_ids[ordinal]
        incoming = outgoing = None
        if ordinal == source_ordinal:
            incoming = opposite_port(token, endpoint)
            outgoing = endpoint
        elif descriptor.kind == "tracked" and ordinal == descriptor.other_ordinal:
            assert descriptor.other_endpoint is not None
            incoming = descriptor.other_endpoint
            outgoing = opposite_port(token, incoming)
        choices = []
        if incoming is not None or token[0] == token[1]:
            component, slot = _component_for_visible_token(
                identity, token, incoming=incoming, outgoing=outgoing
            )
            choices.append((component, slot))
        else:
            for selected_incoming, selected_outgoing in (
                (token[0], token[1]),
                (token[1], token[0]),
            ):
                component, slot = _component_for_visible_token(
                    identity,
                    token,
                    incoming=selected_incoming,
                    outgoing=selected_outgoing,
                )
                choices.append((component, slot))
        variants[identity] = choices

    for identities in gap_ids.values():
        for identity in identities:
            shape = (
                LocalShape(descriptor.shape)
                if identity == target_identity and descriptor.kind == "gap"
                else LocalShape.SINGLETON
            )
            variants[identity] = [(_component_for_hidden(identity, shape), None)]

    anchor_identity = visible_ids[source_ordinal]
    if target_identity == anchor_identity:
        if len(variants) != 1:
            raise AssertionError("premature anchor return is not a physical step")
        order_candidates = [(anchor_identity,)]
    else:
        tail = [
            identity
            for identity in variants
            if identity not in {anchor_identity, target_identity}
        ]
        order_candidates = (
            (anchor_identity, target_identity, *suffix)
            for suffix in permutations(tail)
        )

    identities = list(variants)
    for selected in product(*(variants[identity] for identity in identities)):
        selected_by_identity = dict(zip(identities, selected))
        for order in order_candidates:
            ordered = tuple(
                selected_by_identity[identity][0] for identity in order
            )
            bonds = tuple(
                TargetBond(
                    component.identity,
                    component.outgoing_port,
                    ordered[(index + 1) % len(ordered)].identity,
                    ordered[(index + 1) % len(ordered)].incoming_port,
                )
                for index, component in enumerate(ordered)
            )
            cycle = PhysicalCycle(ordered, bonds)
            if _state_edges_in_cycle(state, cycle):
                return cycle, {
                    ordinal: selected_by_identity[identity][1]
                    for ordinal, identity in enumerate(visible_ids)
                    if selected_by_identity[identity][1] is not None
                }
        # ``order_candidates`` is an iterator; rebuild it for the next
        # orientation assignment.
        if target_identity != anchor_identity:
            order_candidates = (
                (anchor_identity, target_identity, *suffix)
                for suffix in permutations(tail)
            )
    raise AssertionError("finite descriptor has no physical cycle completion")


def realize_initial_descriptor(
    state: MarkedCase,
    endpoint: int,
    descriptor: ObservationDescriptor,
) -> RuntimeState:
    """Construct an actual initial History realizing one finite descriptor.

    This is used only as exhaustive executable interface evidence.  It does
    not infer that arbitrary opaque gaps have disappeared at wraparound.
    """

    if state.anchor >= 0 or state.cursor >= 0:
        raise AssertionError("initial descriptor needs an unstarted finite scan")
    tokens = non_gap_tokens(state.base)
    source_ordinal = next(
        ordinal for ordinal, token in enumerate(tokens) if endpoint in token
    )

    visible_ids = [("visible", ordinal) for ordinal in range(len(tokens))]
    gap_ids: dict[int, list[object]] = {}
    target_identity: object | None = None
    for index, token in enumerate(state.base.tokens):
        if token is not None:
            continue
        identity = ("hidden", index, 0)
        gap_ids[index] = [identity]
        if descriptor.kind == "gap" and descriptor.gap_index == index:
            target_identity = identity

    if descriptor.kind == "tracked":
        if descriptor.other_ordinal is None:
            raise AssertionError("tracked descriptor lost its target ordinal")
        target_identity = visible_ids[descriptor.other_ordinal]
    elif descriptor.kind != "gap":
        raise AssertionError(f"unknown descriptor kind {descriptor.kind}")

    assert target_identity is not None
    cycle, visible_slots = _initial_cycle_and_slots(
        state,
        endpoint,
        descriptor,
        visible_ids,
        gap_ids,
        target_identity,
        source_ordinal,
    )

    slots = []
    ordinal = 0
    for index, token in enumerate(state.base.tokens):
        if token is None:
            slots.append(GapSlot(tuple(gap_ids[index])))
        else:
            slots.append(visible_slots[ordinal])
            ordinal += 1
    return RuntimeState(History.initial(cycle), BoundedWindow(tuple(slots)))


def realize_active_close(
    state: MarkedCase,
    endpoint: int,
    descriptor: ObservationDescriptor,
) -> tuple[RuntimeState, Projection]:
    """Realize a wraparound descriptor after every physical component was visited."""

    if state.anchor < 0 or state.cursor < 0:
        raise AssertionError("active closure needs finite anchor and cursor markers")
    if descriptor.kind != "tracked" or descriptor.other_endpoint is None:
        raise AssertionError("closure descriptor must target a tracked endpoint")
    tokens = non_gap_tokens(state.base)
    anchor_ordinal = next(
        ordinal for ordinal, token in enumerate(tokens) if state.anchor in token
    )
    cursor_ordinal = next(
        ordinal for ordinal, token in enumerate(tokens) if state.cursor in token
    )
    if descriptor.other_ordinal != anchor_ordinal:
        raise AssertionError("descriptor does not return to the anchor")
    anchor_return = opposite_port(tokens[anchor_ordinal], state.anchor)
    if descriptor.other_endpoint != anchor_return:
        raise AssertionError("descriptor uses the anchor entry rather than return port")

    predecessor_candidates = [
        ordinal
        for ordinal, token in enumerate(tokens)
        if ordinal != cursor_ordinal
        and any(edge(state.cursor, port) in state.base.edges for port in set(token))
    ]
    if not predecessor_candidates:
        raise AssertionError("active cursor has no visible predecessor")
    predecessor_ordinal = predecessor_candidates[0]

    visible_ids = [("visible", ordinal) for ordinal in range(len(tokens))]
    gap_ids = {
        index: [("hidden", index, 0)]
        for index, token in enumerate(state.base.tokens)
        if token is None
    }
    components: dict[object, PhysicalComponent] = {}
    visible_slots: dict[int, VisibleSlot] = {}
    for ordinal, token in enumerate(tokens):
        identity = visible_ids[ordinal]
        incoming = outgoing = None
        if ordinal == anchor_ordinal:
            incoming, outgoing = anchor_return, state.anchor
        if ordinal == cursor_ordinal:
            if incoming is not None and (incoming, outgoing) != (
                state.cursor,
                endpoint,
            ):
                raise AssertionError("one component cannot realize both scan roles")
            incoming, outgoing = state.cursor, endpoint
        component, slot = _component_for_visible_token(
            identity, token, incoming=incoming, outgoing=outgoing
        )
        components[identity] = component
        visible_slots[ordinal] = slot
    for identities in gap_ids.values():
        for identity in identities:
            components[identity] = _component_for_hidden(
                identity, LocalShape.SINGLETON
            )

    anchor_identity = visible_ids[anchor_ordinal]
    cursor_identity = visible_ids[cursor_ordinal]
    predecessor_identity = visible_ids[predecessor_ordinal]
    middle = [
        identity
        for identity in components
        if identity not in {anchor_identity, predecessor_identity, cursor_identity}
    ]
    order = [anchor_identity, *middle]
    if predecessor_identity != anchor_identity:
        order.append(predecessor_identity)
    if cursor_identity != anchor_identity:
        order.append(cursor_identity)
    if len(set(order)) != len(components):
        raise AssertionError("active closure cycle order lost a component")
    ordered = tuple(components[identity] for identity in order)
    bonds = tuple(
        TargetBond(
            component.identity,
            component.outgoing_port,
            ordered[(index + 1) % len(ordered)].identity,
            ordered[(index + 1) % len(ordered)].incoming_port,
        )
        for index, component in enumerate(ordered)
    )
    cycle = PhysicalCycle(ordered, bonds)
    history = History(cycle, ordered[1:], ())

    slots = []
    ordinal = 0
    for index, token in enumerate(state.base.tokens):
        if token is None:
            slots.append(GapSlot(tuple(gap_ids[index])))
        else:
            slots.append(visible_slots[ordinal])
            ordinal += 1
    projection = Projection(
        anchor=anchor_ordinal,
        cursor=cursor_ordinal,
        predecessor=predecessor_ordinal,
        visited_visible=frozenset(range(len(tokens))),
        forgotten_visited=bool(gap_ids),
    )
    return RuntimeState(history, BoundedWindow(tuple(slots))), projection


def _visible_identity_at(runtime: RuntimeState, ordinal: int) -> object:
    slots = runtime.window.visible_slots
    if not 0 <= ordinal < len(slots):
        raise AssertionError("projection ordinal is outside the physical window")
    return slots[ordinal].component_identity


def check_representation(
    runtime: RuntimeState,
    state: MarkedCase,
    projection: Projection | None,
) -> None:
    """Check that ``runtime`` is exactly represented by the finite state.

    The relation includes stack-slot order, endpoint bindings, stable anchor
    and cursor identities, the visible part of the visited set, and whether a
    visited identity has been forgotten into an opaque gap.
    """

    if len(runtime.window.slots) != len(state.base.tokens):
        raise AssertionError("physical and finite windows have different slots")

    components = {
        component.identity: component
        for component in runtime.history.cycle.components
    }
    canonical_ports: dict[int, tuple[object, object]] = {}
    for physical_slot, token in zip(runtime.window.slots, state.base.tokens):
        if token is None:
            if not isinstance(physical_slot, GapSlot):
                raise AssertionError("finite gap is not a physical gap")
            if not physical_slot.component_identities:
                raise AssertionError("physical gap is empty")
            continue
        if not isinstance(physical_slot, VisibleSlot):
            raise AssertionError("finite token is hidden in the physical window")
        component = components[physical_slot.component_identity]
        bindings = dict(physical_slot.physical_to_canonical)
        for physical_port, canonical_endpoint in bindings.items():
            previous = canonical_ports.setdefault(
                canonical_endpoint,
                (physical_slot.component_identity, physical_port),
            )
            if previous != (physical_slot.component_identity, physical_port):
                raise AssertionError("canonical endpoint has two physical bindings")
        if component.shape.value == "singleton":
            if token[0] != token[1] or set(bindings.values()) != {token[0]}:
                raise AssertionError("singleton endpoint binding changed")
        else:
            if token[0] == token[1]:
                raise AssertionError("block was represented by a singleton token")
            if bindings.get(component.stack_left_port) != token[0]:
                raise AssertionError("block left port binding changed")
            if bindings.get(component.stack_right_port) != token[1]:
                raise AssertionError("block right port binding changed")

    physical_bonds = {
        frozenset(
            {
                (bond.source_identity, bond.source_port),
                (bond.target_identity, bond.target_port),
            }
        )
        for bond in runtime.history.cycle.bonds
    }
    for first, second in state.base.edges:
        if first not in canonical_ports or second not in canonical_ports:
            raise AssertionError("finite target edge has no physical port binding")
        represented = frozenset(
            {canonical_ports[first], canonical_ports[second]}
        )
        if represented not in physical_bonds:
            raise AssertionError("finite target edge is not an actual physical bond")

    history = runtime.history
    visible_ids = {
        slot.component_identity for slot in runtime.window.visible_slots
    }
    visible_visited = history.visited_identities & visible_ids
    hidden_visited = history.visited_identities - visible_ids

    if projection is None:
        if state.anchor >= 0 or state.cursor >= 0:
            raise AssertionError("unstarted projection has active finite markers")
        if history.current.identity != history.anchor.identity:
            raise AssertionError("unstarted projection has already advanced")
        return

    anchor_identity = _visible_identity_at(runtime, projection.anchor)
    cursor_identity = _visible_identity_at(runtime, projection.cursor)
    predecessor_identity = _visible_identity_at(runtime, projection.predecessor)
    if anchor_identity != history.anchor.identity:
        raise AssertionError("finite anchor is not the physical anchor")
    if cursor_identity != history.current.identity:
        raise AssertionError("finite cursor is not the physical current component")
    expected_visible = {
        _visible_identity_at(runtime, ordinal)
        for ordinal in projection.visited_visible
    }
    if expected_visible != visible_visited:
        raise AssertionError("finite visited set differs from physical History")
    if projection.forgotten_visited != bool(hidden_visited):
        raise AssertionError("forgotten-visited flag differs from physical History")

    predecessor = (
        history.anchor
        if len(history.visited) <= 1
        else history.visited[-2]
    )
    if predecessor_identity != predecessor.identity:
        raise AssertionError("finite predecessor is not the physical predecessor")

    anchor_token = token_at_ordinal(state.base, projection.anchor)
    anchor_return = opposite_port(anchor_token, state.anchor)
    if runtime.window.canonical_endpoint(
        history.anchor.identity, history.anchor.incoming_port
    ) != anchor_return:
        raise AssertionError("finite anchor return port differs from physical port")
    if runtime.window.canonical_endpoint(
        history.current.identity, history.current.incoming_port
    ) != state.cursor:
        raise AssertionError("finite cursor entry differs from physical incoming port")


def transport_observation(
    runtime: RuntimeState,
    state: MarkedCase,
    projection: Projection | None,
    endpoint: int,
    states: Mapping[str, MarkedCase],
    rows: Sequence[dict[str, str]],
) -> TransportedObservation:
    """Select the unique declared outcome for an actual target-cycle step."""

    check_representation(runtime, state, projection)
    actual = runtime.projected_step()
    if actual.source_endpoint != endpoint:
        raise AssertionError("policy observes a different physical source port")

    candidates = [
        descriptor
        for descriptors in observation_descriptors(state, endpoint).values()
        for descriptor in descriptors
    ]
    if isinstance(actual, ProjectedClose):
        matches = [
            descriptor
            for descriptor in candidates
            if descriptor.kind == "tracked"
            and descriptor.other_ordinal == actual.anchor_ordinal
            and descriptor.other_endpoint == actual.anchor_return_endpoint
        ]
        kind = "close"
    elif isinstance(actual, ProjectedVisibleAdvance):
        matches = [
            descriptor
            for descriptor in candidates
            if descriptor.kind == "tracked"
            and descriptor.other_ordinal == actual.target_ordinal
            and descriptor.other_endpoint == actual.target_endpoint
        ]
        kind = "visible_advance"
    elif isinstance(actual, ProjectedHiddenAdvance):
        matches = [
            descriptor
            for descriptor in candidates
            if descriptor.kind == "gap"
            and descriptor.gap_index == actual.gap_index
            and descriptor.shape == actual.shape.value
        ]
        kind = f"hidden_{actual.shape.value.replace('-', '_')}"
    else:  # pragma: no cover - RuntimeState has a closed result union
        raise AssertionError(f"unknown projected physical step {actual!r}")

    if len(matches) != 1:
        raise AssertionError(
            f"actual physical step selects {len(matches)} finite descriptors"
        )
    descriptor = matches[0]
    targets = declared_targets(dict(states), rows)
    target_name = targets.get(marked_key(descriptor.child))

    if kind == "close":
        if target_name is not None and states[target_name] != descriptor.child:
            raise AssertionError("closure row targets the wrong finite state")
        target_projection = None
    else:
        if target_name is None:
            raise AssertionError("physical advance has no declared policy row")
        if projection is None:
            target_projection = start_projection(state, endpoint, descriptor)
        else:
            observed = (
                descriptor.other_ordinal
                if descriptor.kind == "tracked"
                else None
            )
            target_projection = remap_projection(
                projection, descriptor.target_sources, observed
            )

    return TransportedObservation(
        kind=kind,
        descriptor=descriptor,
        target_name=target_name,
        target_projection=target_projection,
        source_endpoint=endpoint,
    )
