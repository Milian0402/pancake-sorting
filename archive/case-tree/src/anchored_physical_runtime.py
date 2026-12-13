#!/usr/bin/env python3
"""Executable stable-identity runtime for anchored terminal scans.

The runtime stores the complete oriented physical target-component cycle, every
actual outgoing-to-incoming target bond, the visited prefix, and the remaining
suffix. It takes the physical target-cycle step before consulting the bounded
window. Canonical endpoint ids are used only after the stable identity and
actual target bond have been determined.
"""
from __future__ import annotations

import argparse
import itertools
import json
from dataclasses import dataclass
from enum import Enum
from pathlib import Path
from typing import Hashable, Iterable, Mapping


Identity = Hashable
Port = Hashable


class LocalShape(str, Enum):
    SINGLETON = "singleton"
    FORWARD_BLOCK = "forward-block"
    REVERSE_BLOCK = "reverse-block"


@dataclass(frozen=True, slots=True)
class PhysicalComponent:
    identity: Identity
    incoming_port: Port
    outgoing_port: Port
    stack_left_port: Port
    stack_right_port: Port
    shape: LocalShape

    def __post_init__(self) -> None:
        if self.shape is LocalShape.SINGLETON:
            if not (
                self.incoming_port
                == self.outgoing_port
                == self.stack_left_port
                == self.stack_right_port
            ):
                raise ValueError("singleton component must use one physical port")
            return
        if self.incoming_port == self.outgoing_port:
            raise ValueError("block component needs two distinct target ports")
        if {self.stack_left_port, self.stack_right_port} != {
            self.incoming_port,
            self.outgoing_port,
        }:
            raise ValueError("block stack ports differ from target ports")
        if self.shape is LocalShape.FORWARD_BLOCK:
            if (
                self.stack_left_port != self.incoming_port
                or self.stack_right_port != self.outgoing_port
            ):
                raise ValueError("forward block orientation is inconsistent")
        elif self.shape is LocalShape.REVERSE_BLOCK:
            if (
                self.stack_left_port != self.outgoing_port
                or self.stack_right_port != self.incoming_port
            ):
                raise ValueError("reverse block orientation is inconsistent")
        else:
            raise ValueError(f"unknown component shape {self.shape!r}")


@dataclass(frozen=True, slots=True)
class TargetBond:
    source_identity: Identity
    source_port: Port
    target_identity: Identity
    target_port: Port


@dataclass(frozen=True, slots=True)
class PhysicalCycle:
    """A complete oriented target-component cycle with an anchor first."""

    components: tuple[PhysicalComponent, ...]
    bonds: tuple[TargetBond, ...]

    def __post_init__(self) -> None:
        if not self.components:
            raise ValueError("physical target cycle cannot be empty")
        identities = tuple(component.identity for component in self.components)
        if len(set(identities)) != len(identities):
            raise ValueError("physical component identities are not unique")
        if len(self.bonds) != len(self.components):
            raise ValueError("target cycle needs one bond per component")
        for index, component in enumerate(self.components):
            following = self.components[(index + 1) % len(self.components)]
            expected = TargetBond(
                component.identity,
                component.outgoing_port,
                following.identity,
                following.incoming_port,
            )
            if self.bonds[index] != expected:
                raise ValueError(
                    f"bond {index} is not the actual oriented target incidence"
                )

    @property
    def anchor(self) -> PhysicalComponent:
        return self.components[0]

    def rotate(self, anchor_index: int) -> "PhysicalCycle":
        if not 0 <= anchor_index < len(self.components):
            raise ValueError("anchor index is outside the cycle")
        components = (
            self.components[anchor_index:]
            + self.components[:anchor_index]
        )
        bonds = self.bonds[anchor_index:] + self.bonds[:anchor_index]
        return PhysicalCycle(components, bonds)


@dataclass(frozen=True, slots=True)
class History:
    """Actual target-cycle history, excluding the retained anchor from visited."""

    cycle: PhysicalCycle
    visited: tuple[PhysicalComponent, ...]
    remaining: tuple[PhysicalComponent, ...]

    def __post_init__(self) -> None:
        expected = (self.cycle.anchor,) + self.visited + self.remaining
        if expected != self.cycle.components:
            raise ValueError(
                "history does not split the anchored physical cycle into "
                "visited prefix and remaining suffix"
            )
        visited_ids = {self.cycle.anchor.identity}
        for component in self.visited:
            if component.identity in visited_ids:
                raise ValueError("history revisits a stable component identity")
            visited_ids.add(component.identity)
        if any(component.identity in visited_ids for component in self.remaining):
            raise ValueError("remaining suffix intersects the visited prefix")

    @classmethod
    def initial(cls, cycle: PhysicalCycle) -> "History":
        return cls(cycle, (), cycle.components[1:])

    @property
    def anchor(self) -> PhysicalComponent:
        return self.cycle.anchor

    @property
    def current(self) -> PhysicalComponent:
        return self.visited[-1] if self.visited else self.anchor

    @property
    def current_bond(self) -> TargetBond:
        return self.cycle.bonds[len(self.visited)]

    @property
    def visited_identities(self) -> frozenset[Identity]:
        return frozenset(
            [self.anchor.identity]
            + [component.identity for component in self.visited]
        )

    def step(self) -> "CloseStep | AdvanceStep":
        bond = self.current_bond
        if bond.source_identity != self.current.identity:
            raise AssertionError("target bond source is not the current component")
        if bond.source_port != self.current.outgoing_port:
            raise AssertionError("target bond does not use current outgoing port")

        if not self.remaining:
            if bond.target_identity != self.anchor.identity:
                raise AssertionError("empty suffix did not return to the anchor")
            if bond.target_port != self.anchor.incoming_port:
                raise AssertionError("closure did not use the anchor incoming port")
            return CloseStep(self, bond)

        next_component = self.remaining[0]
        if bond.target_identity != next_component.identity:
            raise AssertionError("target bond skipped the head of the remaining suffix")
        if bond.target_port != next_component.incoming_port:
            raise AssertionError("target bond did not use next incoming port")
        if next_component.identity in self.visited_identities:
            raise AssertionError("nonanchor stable component identity was revisited")
        advanced = History(
            self.cycle,
            self.visited + (next_component,),
            self.remaining[1:],
        )
        return AdvanceStep(self, bond, next_component, advanced)


@dataclass(frozen=True, slots=True)
class CloseStep:
    before: History
    bond: TargetBond


@dataclass(frozen=True, slots=True)
class AdvanceStep:
    before: History
    bond: TargetBond
    next_component: PhysicalComponent
    after: History


@dataclass(frozen=True, slots=True)
class VisibleSlot:
    component_identity: Identity
    physical_to_canonical: tuple[tuple[Port, int], ...]

    def canonical_endpoint(self, physical_port: Port) -> int:
        matches = [
            endpoint
            for port, endpoint in self.physical_to_canonical
            if port == physical_port
        ]
        if len(matches) != 1:
            raise ValueError(
                f"physical port {physical_port!r} has {len(matches)} canonical bindings"
            )
        return matches[0]


@dataclass(frozen=True, slots=True)
class GapSlot:
    component_identities: tuple[Identity, ...]


WindowSlot = VisibleSlot | GapSlot


@dataclass(frozen=True, slots=True)
class BoundedWindow:
    """A complete physical stack partitioned into visible tokens and gaps."""

    slots: tuple[WindowSlot, ...]

    def __post_init__(self) -> None:
        identities = self.flattened_identities
        if len(set(identities)) != len(identities):
            raise ValueError("bounded window contains a duplicate physical identity")
        if any(
            isinstance(left, GapSlot) and isinstance(right, GapSlot)
            for left, right in zip(self.slots, self.slots[1:])
        ):
            raise ValueError("bounded window has adjacent gap slots")

    @property
    def flattened_identities(self) -> tuple[Identity, ...]:
        result: list[Identity] = []
        for slot in self.slots:
            if isinstance(slot, VisibleSlot):
                result.append(slot.component_identity)
            else:
                result.extend(slot.component_identities)
        return tuple(result)

    @property
    def visible_slots(self) -> tuple[VisibleSlot, ...]:
        return tuple(
            slot for slot in self.slots if isinstance(slot, VisibleSlot)
        )

    @property
    def visible_ordinal_by_identity(self) -> dict[Identity, int]:
        return {
            slot.component_identity: ordinal
            for ordinal, slot in enumerate(self.visible_slots)
        }

    def validate_cycle(self, cycle: PhysicalCycle) -> None:
        cycle_ids = {component.identity for component in cycle.components}
        if set(self.flattened_identities) != cycle_ids:
            raise ValueError(
                "bounded window is not a partition of the physical components"
            )

    def visible_slot(self, identity: Identity) -> VisibleSlot | None:
        matches = [
            slot
            for slot in self.visible_slots
            if slot.component_identity == identity
        ]
        if len(matches) > 1:
            raise AssertionError("stable identity has multiple visible slots")
        return matches[0] if matches else None

    def gap_index(self, identity: Identity) -> int:
        matches = [
            index
            for index, slot in enumerate(self.slots)
            if isinstance(slot, GapSlot) and identity in slot.component_identities
        ]
        if len(matches) != 1:
            raise ValueError(
                f"hidden identity {identity!r} belongs to {len(matches)} gaps"
            )
        return matches[0]

    def canonical_endpoint(self, identity: Identity, port: Port) -> int:
        slot = self.visible_slot(identity)
        if slot is None:
            raise ValueError("hidden component has no canonical endpoint binding")
        return slot.canonical_endpoint(port)

    def forget(self, identity: Identity) -> "BoundedWindow":
        output: list[WindowSlot] = []
        removed = False
        for slot in self.slots:
            if isinstance(slot, VisibleSlot) and slot.component_identity == identity:
                output.append(GapSlot((identity,)))
                removed = True
            else:
                output.append(slot)
        if not removed:
            raise ValueError("forget target is not visible")

        merged: list[WindowSlot] = []
        for slot in output:
            if (
                merged
                and isinstance(merged[-1], GapSlot)
                and isinstance(slot, GapSlot)
            ):
                previous = merged.pop()
                assert isinstance(previous, GapSlot)
                merged.append(
                    GapSlot(previous.component_identities + slot.component_identities)
                )
            else:
                merged.append(slot)
        return BoundedWindow(tuple(merged))


@dataclass(frozen=True, slots=True)
class RuntimeState:
    history: History
    window: BoundedWindow

    def __post_init__(self) -> None:
        self.window.validate_cycle(self.history.cycle)
        visible = self.window.visible_ordinal_by_identity
        if self.history.anchor.identity not in visible:
            raise ValueError("runtime window hides the retained anchor")
        if self.history.current.identity not in visible:
            raise ValueError("runtime window hides the current component")

    def forget(self, identity: Identity) -> "RuntimeState":
        if identity in {
            self.history.anchor.identity,
            self.history.current.identity,
        }:
            raise ValueError("cannot forget anchor or current component")
        return RuntimeState(self.history, self.window.forget(identity))

    def projected_step(self) -> "ProjectedClose | ProjectedVisibleAdvance | ProjectedHiddenAdvance":
        physical = self.history.step()
        source_endpoint = self.window.canonical_endpoint(
            self.history.current.identity,
            physical.bond.source_port,
        )
        if isinstance(physical, CloseStep):
            target_endpoint = self.window.canonical_endpoint(
                self.history.anchor.identity,
                physical.bond.target_port,
            )
            return ProjectedClose(
                physical,
                source_endpoint,
                self.window.visible_ordinal_by_identity[
                    self.history.anchor.identity
                ],
                target_endpoint,
            )

        visible_slot = self.window.visible_slot(physical.next_component.identity)
        if visible_slot is not None:
            target_endpoint = visible_slot.canonical_endpoint(
                physical.bond.target_port
            )
            return ProjectedVisibleAdvance(
                physical,
                source_endpoint,
                self.window.visible_ordinal_by_identity[
                    physical.next_component.identity
                ],
                target_endpoint,
            )
        return ProjectedHiddenAdvance(
            physical,
            source_endpoint,
            self.window.gap_index(physical.next_component.identity),
            physical.next_component.shape,
        )


@dataclass(frozen=True, slots=True)
class ProjectedClose:
    physical: CloseStep
    source_endpoint: int
    anchor_ordinal: int
    anchor_return_endpoint: int


@dataclass(frozen=True, slots=True)
class ProjectedVisibleAdvance:
    physical: AdvanceStep
    source_endpoint: int
    target_ordinal: int
    target_endpoint: int


@dataclass(frozen=True, slots=True)
class ProjectedHiddenAdvance:
    physical: AdvanceStep
    source_endpoint: int
    gap_index: int
    shape: LocalShape


def build_label_cycle(shapes: Iterable[LocalShape]) -> PhysicalCycle:
    """Build an actual cyclic consecutive-label target relation."""

    components: list[PhysicalComponent] = []
    next_label = 0
    for index, shape in enumerate(tuple(shapes)):
        if shape is LocalShape.SINGLETON:
            incoming = outgoing = next_label
            left = right = next_label
            labels = (next_label,)
            next_label += 1
        else:
            incoming, outgoing = next_label, next_label + 1
            labels = (incoming, outgoing)
            next_label += 2
            if shape is LocalShape.FORWARD_BLOCK:
                left, right = incoming, outgoing
            elif shape is LocalShape.REVERSE_BLOCK:
                left, right = outgoing, incoming
            else:
                raise ValueError(f"unknown shape {shape!r}")
        components.append(
            PhysicalComponent(
                identity=("run", index, labels),
                incoming_port=incoming,
                outgoing_port=outgoing,
                stack_left_port=left,
                stack_right_port=right,
                shape=shape,
            )
        )
    if not components:
        raise ValueError("shape list cannot be empty")
    bonds = tuple(
        TargetBond(
            component.identity,
            component.outgoing_port,
            components[(index + 1) % len(components)].identity,
            components[(index + 1) % len(components)].incoming_port,
        )
        for index, component in enumerate(components)
    )
    return PhysicalCycle(tuple(components), bonds)


def fully_visible_window(cycle: PhysicalCycle) -> BoundedWindow:
    slots: list[WindowSlot] = []
    next_endpoint = 0
    for component in cycle.components:
        if component.shape is LocalShape.SINGLETON:
            binding = ((component.incoming_port, next_endpoint),)
            next_endpoint += 1
        else:
            left_endpoint = next_endpoint
            right_endpoint = next_endpoint + 1
            next_endpoint += 2
            binding = (
                (component.stack_left_port, left_endpoint),
                (component.stack_right_port, right_endpoint),
            )
        slots.append(VisibleSlot(component.identity, binding))
    return BoundedWindow(tuple(slots))


def verify_runtime(maximum_components: int = 7) -> dict[str, int | bool]:
    """Exercise the generic runtime; universality is supplied by Lean."""

    if not 2 <= maximum_components <= 9:
        raise ValueError("maximum_components must lie in [2,9]")
    cycles = advances = closures = hidden_steps = visible_steps = 0
    forgetting_checks = source_bond_checks = target_bond_checks = 0
    histories_constructed = histories_advanced = 0
    fresh_visible_checks = fresh_hidden_checks = 0
    full_traversal_checks = one_component_closure_checks = 0
    block_opposite_port_checks = forgetting_identity_checks = 0

    shape_universe = tuple(LocalShape)
    samples: list[tuple[LocalShape, ...]] = []
    for size in range(2, maximum_components + 1):
        if size <= 4:
            samples.extend(itertools.product(shape_universe, repeat=size))
        else:
            samples.extend(
                [
                    (LocalShape.SINGLETON,) * size,
                    (LocalShape.FORWARD_BLOCK,) * size,
                    (LocalShape.REVERSE_BLOCK,) * size,
                    tuple(shape_universe[index % 3] for index in range(size)),
                ]
            )

    for shapes in samples:
        base_cycle = build_label_cycle(shapes)
        for anchor_index in range(len(base_cycle.components)):
            cycle = base_cycle.rotate(anchor_index)
            history = History.initial(cycle)
            histories_constructed += 1
            window = fully_visible_window(cycle)
            while True:
                state = RuntimeState(history, window)
                projected = state.projected_step()
                source_bond_checks += 1
                if projected.source_endpoint < 0:
                    raise AssertionError("canonical source endpoint is invalid")
                if isinstance(projected, ProjectedClose):
                    closures += 1
                    target_bond_checks += 1
                    if history.remaining:
                        raise AssertionError("runtime closed before exact wraparound")
                    if len(history.visited) + 1 != len(cycle.components):
                        raise AssertionError("closure occurred before full traversal")
                    full_traversal_checks += 1
                    break
                if not isinstance(projected, ProjectedVisibleAdvance):
                    raise AssertionError("fully visible cycle produced a hidden step")
                if (
                    projected.physical.next_component.identity
                    in history.visited_identities
                ):
                    raise AssertionError("visible projection revisited an identity")
                visible_steps += 1
                fresh_visible_checks += 1
                advances += 1
                target_bond_checks += 1
                before_order = (
                    history.anchor,
                ) + history.visited + history.remaining
                history = projected.physical.after
                after_order = (
                    history.anchor,
                ) + history.visited + history.remaining
                if after_order != before_order:
                    raise AssertionError("History advance changed the physical cycle")
                histories_advanced += 1
            cycles += 1

            if len(cycle.components) >= 2:
                history = History.initial(cycle)
                histories_constructed += 1
                window = fully_visible_window(cycle)
                next_identity = cycle.components[1].identity
                visible_state = RuntimeState(history, window)
                hidden_state = visible_state.forget(next_identity)
                before = hidden_state.history
                before_identities = window.flattened_identities
                hidden = hidden_state.projected_step()
                if not isinstance(hidden, ProjectedHiddenAdvance):
                    raise AssertionError("forgotten next identity did not project hidden")
                if hidden.physical.next_component.identity != next_identity:
                    raise AssertionError("hidden projection changed stable identity")
                if hidden_state.history != before:
                    raise AssertionError("window forgetting changed physical history")
                if hidden_state.window.flattened_identities != before_identities:
                    raise AssertionError("window forgetting lost a stable identity")
                if hidden.physical.next_component.identity in before.visited_identities:
                    raise AssertionError("hidden projection revisited an identity")
                hidden_steps += 1
                fresh_hidden_checks += 1
                forgetting_checks += 1
                forgetting_identity_checks += 1

    for shape in LocalShape:
        one = build_label_cycle((shape,))
        one_history = History.initial(one)
        histories_constructed += 1
        one_state = RuntimeState(one_history, fully_visible_window(one))
        one_close = one_state.projected_step()
        if not isinstance(one_close, ProjectedClose):
            raise AssertionError("one-component physical cycle did not close immediately")
        if one_close.physical.bond.source_port != one.anchor.outgoing_port:
            raise AssertionError("one-component closure left the wrong source port")
        if one_close.physical.bond.target_port != one.anchor.incoming_port:
            raise AssertionError("one-component closure missed the anchor incoming port")
        if shape is not LocalShape.SINGLETON:
            if one.anchor.outgoing_port == one.anchor.incoming_port:
                raise AssertionError("block anchor does not have opposite ports")
            if one_close.source_endpoint == one_close.anchor_return_endpoint:
                raise AssertionError(
                    "block anchor outgoing and return endpoints were conflated"
                )
            block_opposite_port_checks += 1
        one_component_closure_checks += 1
        full_traversal_checks += 1
        source_bond_checks += 1
        target_bond_checks += 1
        closures += 1
        cycles += 1

    if not all(
        value > 0
        for value in (
            cycles,
            advances,
            closures,
            hidden_steps,
            visible_steps,
            forgetting_checks,
            histories_constructed,
            histories_advanced,
            fresh_visible_checks,
            fresh_hidden_checks,
            full_traversal_checks,
            one_component_closure_checks,
            block_opposite_port_checks,
            forgetting_identity_checks,
        )
    ):
        raise AssertionError("physical runtime regression missed a transition class")
    return {
        "maximum_components": maximum_components,
        "cycles": cycles,
        "visible_advances": visible_steps,
        "hidden_advances": hidden_steps,
        "exact_wraparound_closures": closures,
        "forgetting_history_checks": forgetting_checks,
        "source_target_bond_checks": source_bond_checks,
        "target_incoming_bond_checks": target_bond_checks,
        "histories_constructed": histories_constructed,
        "histories_advanced": histories_advanced,
        "fresh_visible_identity_checks": fresh_visible_checks,
        "fresh_hidden_identity_checks": fresh_hidden_checks,
        "full_traversal_closure_checks": full_traversal_checks,
        "one_component_closure_checks": one_component_closure_checks,
        "block_opposite_port_checks": block_opposite_port_checks,
        "forgetting_identity_checks": forgetting_identity_checks,
        "stable_identity_before_projection": True,
        "history_advanced_after_every_nonclosure": True,
        "canonical_ids_used_as_physical_identity": False,
    }


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--maximum-components", type=int, default=7)
    parser.add_argument("--json-out", type=Path)
    args = parser.parse_args()
    report = verify_runtime(args.maximum_components)
    rendered = json.dumps(report, indent=2, sort_keys=True) + "\n"
    print(rendered, end="")
    if args.json_out is not None:
        args.json_out.write_text(rendered, encoding="utf-8")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
