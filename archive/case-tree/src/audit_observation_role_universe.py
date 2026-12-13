#!/usr/bin/env python3
"""Construct and audit the controller's observation-role language.

The archived case generator is unavailable.  Recovering its implementation is
not necessary if the reconstructed tree is given a new, explicit observation
semantics.  This module defines that semantics in terms of maximal-run
endpoints:

* a free component starts at the topmost eligible unnamed singleton or block
  endpoint, after anchored components and earlier free components have been
  named;
* an anchored component starts at the unique target neighbour of an already
  named endpoint;
* later roles follow unique target neighbours of roles already constructed.

A free scan skips endpoints target-adjacent to any previously named role. If
no eligible endpoint exists, that component is absent, an outcome included by
the support powerset. A target neighbour in another object cannot be internal
to a maximal run: if
it were internal, both target neighbours would already be in that run, which
would include the named source endpoint.  It is therefore a singleton or a
block endpoint.  A maximal run has at most two endpoints, so bonds among fresh
roles form a matching.  These facts give exactly the cell, support and bond
vocabulary checked by the existing marginal and known-support audits.

The result validates the role universe of the controller constructed in this
repository.  It deliberately does not claim to recover the historical source
program or its private observation schedule.
"""

from __future__ import annotations

import argparse
import sys
from dataclasses import dataclass
from itertools import combinations
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

from audit_known_role_supports import (
    KnownRoleSupportAudit,
    all_supports,
    collect_known_role_support_audit,
    optional_bond_matchings,
)
from audit_tree_coverage import (
    SingleLetterAudit,
    collect_single_letter_audit,
    gap_slots,
)
from reconstruct_tree import letters_of


Node = tuple[str, ...]
Cell = tuple


@dataclass(frozen=True, slots=True)
class RoleConstructor:
    source_node: Node
    role: str
    component: tuple[str, ...]
    selector_kind: str
    source_role: str | None
    target_direction: str | None
    excluded_roles: tuple[str, ...]
    on_failure: str
    component_index: int
    construction_index: int


@dataclass(frozen=True, slots=True)
class ObservationRoleUniverseAudit:
    node_count: int
    role_count: int
    component_count: int
    anchored_component_count: int
    free_component_count: int
    maximum_roles_at_one_node: int
    constructors: tuple[RoleConstructor, ...]
    selector_schedules_well_founded: bool
    endpoint_cell_vocabulary_complete: bool
    support_powersets_complete: bool
    fresh_bond_matchings_complete: bool
    historical_generator_recovered: bool
    failures: tuple[tuple, ...]

    @property
    def role_universe_validated(self) -> bool:
        return (
            not self.failures
            and self.selector_schedules_well_founded
            and self.endpoint_cell_vocabulary_complete
            and self.support_powersets_complete
            and self.fresh_bond_matchings_complete
        )

    @property
    def complete(self) -> bool:
        return self.role_universe_validated


def target_adjacent(first: str, second: str) -> bool:
    """Certificate letters encode target adjacency by alphabet succession."""
    return (
        len(first) == len(second) == 1
        and first.isupper()
        and second.isupper()
        and abs(ord(first) - ord(second)) == 1
    )


def raw_roles_at_node(
    tree: SingleLetterAudit,
    node: Node,
    children: list[Node],
) -> tuple[str, ...]:
    """Concrete child-only aliases used by the constructed node action."""
    parent_roles = letters_of(tree.skeleton[node])
    raw = set().union(
        *(
            letters_of(tree.skeleton[child]) - parent_roles
            for child in children
        )
    )
    return tuple(sorted(raw))


def fresh_components(roles: tuple[str, ...]) -> tuple[tuple[str, ...], ...]:
    """Connected components of the fresh target-adjacency graph."""
    unseen = set(roles)
    result = []
    while unseen:
        seed = min(unseen)
        unseen.remove(seed)
        stack = [seed]
        component = []
        while stack:
            role = stack.pop()
            component.append(role)
            neighbours = sorted(
                candidate
                for candidate in unseen
                if target_adjacent(role, candidate)
            )
            for candidate in neighbours:
                unseen.remove(candidate)
                stack.append(candidate)
        result.append(tuple(sorted(component)))
    return tuple(sorted(result))


def direction(role: str, source: str) -> str:
    if ord(role) == ord(source) - 1:
        return "predecessor"
    if ord(role) == ord(source) + 1:
        return "successor"
    raise ValueError(f"{role} is not target-adjacent to {source}")


def construct_component(
    node: Node,
    component: tuple[str, ...],
    parent_roles: tuple[str, ...],
    *,
    component_index: int = 0,
    previously_named_roles: tuple[str, ...] = (),
) -> tuple[tuple[RoleConstructor, ...], bool]:
    """Return a well-founded endpoint-selection schedule for one component."""
    anchor_edges = sorted(
        (role, parent)
        for role in component
        for parent in parent_roles
        if target_adjacent(role, parent)
    )
    # Two different context anchors can force the first fresh role to be an
    # internal point of a run.  The current endpoint vocabulary intentionally
    # rejects that richer observation type.
    if len(anchor_edges) > 1:
        raise ValueError(
            f"component {component} has multiple context anchors {anchor_edges}"
        )

    if anchor_edges:
        first, source = anchor_edges[0]
        initial = RoleConstructor(
            source_node=node,
            role=first,
            component=component,
            selector_kind="target_neighbor",
            source_role=source,
            target_direction=direction(first, source),
            excluded_roles=(),
            on_failure="role_absent",
            component_index=component_index,
            construction_index=0,
        )
        anchored = True
    else:
        first = min(component)
        initial = RoleConstructor(
            source_node=node,
            role=first,
            component=component,
            selector_kind="topmost_eligible_endpoint",
            source_role=None,
            target_direction=None,
            excluded_roles=previously_named_roles,
            on_failure="component_absent",
            component_index=component_index,
            construction_index=0,
        )
        anchored = False

    built = [first]
    remaining = set(component) - {first}
    constructors = [initial]
    while remaining:
        choices = sorted(
            (role, source)
            for role in remaining
            for source in built
            if target_adjacent(role, source)
        )
        if not choices:
            raise ValueError(
                f"component {component} cannot be constructed from {tuple(built)}"
            )
        role, source = choices[0]
        constructors.append(
            RoleConstructor(
                source_node=node,
                role=role,
                component=component,
                selector_kind="target_neighbor",
                source_role=source,
                target_direction=direction(role, source),
                excluded_roles=(),
                on_failure="role_absent",
                component_index=component_index,
                construction_index=len(constructors),
            )
        )
        built.append(role)
        remaining.remove(role)
    return tuple(constructors), anchored


def independent_endpoint_cells(parent: tuple[str, ...]) -> set[Cell]:
    """Second implementation of the complete endpoint observation alphabet."""
    cells: set[Cell] = set()
    objects_before = 0
    for index, obj in enumerate(parent):
        if obj == "_":
            attachments = ["float"]
            if index > 0:
                attachments.append("top")
            if index + 1 < len(parent):
                attachments.append("bot")
            if index > 0 and index + 1 < len(parent):
                attachments.append("both")
            for shape in ("singleton", "left-end", "right-end"):
                for attachment in attachments:
                    cells.add(("gap", objects_before, shape, attachment))
            continue
        if obj.startswith("~") and index > 0 and parent[index - 1] == "_":
            cells.add(("fuse", objects_before, "left"))
        if obj.endswith("~") and index + 1 < len(parent) and parent[index + 1] == "_":
            cells.add(("fuse", objects_before, "right"))
        objects_before += 1
    return cells


def independent_supports(roles: tuple[str, ...]) -> set[tuple[str, ...]]:
    return {
        tuple(role for index, role in enumerate(roles) if mask & (1 << index))
        for mask in range(1 << len(roles))
    }


def bond_candidates(
    coordinate: tuple[tuple[str, Cell], ...],
) -> tuple[tuple[str, str], ...]:
    cells = dict(coordinate)
    candidates = []
    for first, second in combinations(sorted(cells), 2):
        first_cell = cells[first]
        second_cell = cells[second]
        if not (
            first_cell[0] == second_cell[0] == "gap"
            and first_cell[1] == second_cell[1]
            and first_cell[3] == second_cell[3]
        ):
            continue
        if first_cell[2] == "left-end" and second_cell[2] == "right-end":
            candidates.append((first, second))
        elif second_cell[2] == "left-end" and first_cell[2] == "right-end":
            candidates.append((second, first))
    return tuple(candidates)


def independent_bond_matchings(
    coordinate: tuple[tuple[str, Cell], ...],
) -> set[tuple[tuple[str, str], ...]]:
    """Power-set definition used to check the recursive matching generator."""
    candidates = bond_candidates(coordinate)
    result = set()
    for mask in range(1 << len(candidates)):
        selected = tuple(
            candidates[index]
            for index in range(len(candidates))
            if mask & (1 << index)
        )
        endpoints = [role for bond in selected for role in bond]
        if len(endpoints) == len(set(endpoints)):
            result.add(tuple(sorted(selected)))
    return result


def collect_observation_role_universe_audit(
    certificate: Path = Path("data/published_18_11_certificate.txt.gz"),
    tree_audit: SingleLetterAudit | None = None,
    support_audit: KnownRoleSupportAudit | None = None,
) -> ObservationRoleUniverseAudit:
    tree = tree_audit or collect_single_letter_audit(certificate)
    supports = support_audit or collect_known_role_support_audit(
        certificate,
        tree_audit=tree,
    )
    constructors: list[RoleConstructor] = []
    failures: list[tuple] = []
    node_count = role_count = component_count = 0
    anchored_count = free_count = maximum_roles = 0
    endpoint_cells_complete = support_sets_complete = bond_sets_complete = True

    for node, (_, _, kept_children) in sorted(tree.records.items()):
        if len(node) == 1 or not kept_children:
            continue
        roles = raw_roles_at_node(tree, node, sorted(kept_children))
        if not roles:
            continue
        node_count += 1
        role_count += len(roles)
        maximum_roles = max(maximum_roles, len(roles))
        if any(len(role) != 1 or not role.isupper() for role in roles):
            failures.append((node, "non-concrete fresh role", roles))
            continue

        parent_roles = tuple(
            sorted(
                role
                for role in letters_of(tree.skeleton[node])
                if len(role) == 1 and role.isupper()
            )
        )
        components = tuple(
            sorted(
                fresh_components(roles),
                key=lambda component: (
                    not any(
                        target_adjacent(role, parent)
                        for role in component
                        for parent in parent_roles
                    ),
                    component,
                ),
            )
        )
        component_count += len(components)
        node_constructors = []
        previously_named = set(parent_roles)
        for component_index, component in enumerate(components):
            degrees = {
                role: sum(
                    target_adjacent(role, other)
                    for other in (*component, *parent_roles)
                    if other != role
                )
                for role in component
            }
            if max(degrees.values(), default=0) > 2:
                failures.append((node, "branching target component", component))
                continue
            try:
                schedule, anchored = construct_component(
                    node,
                    component,
                    parent_roles,
                    component_index=component_index,
                    previously_named_roles=tuple(sorted(previously_named)),
                )
            except ValueError as error:
                failures.append((node, "selector schedule", str(error)))
                continue
            node_constructors.extend(schedule)
            previously_named.update(component)
            if anchored:
                anchored_count += 1
            else:
                free_count += 1

        scheduled = tuple(row.role for row in node_constructors)
        if len(scheduled) != len(set(scheduled)) or set(scheduled) != set(roles):
            failures.append((node, "role schedule mismatch", roles, scheduled))
        constructors.extend(node_constructors)

        expected_cells = independent_endpoint_cells(tree.skeleton[node])
        actual_cells = set(gap_slots(tree.skeleton[node]))
        if actual_cells != expected_cells:
            endpoint_cells_complete = False
            failures.append(
                (
                    node,
                    "endpoint cell vocabulary mismatch",
                    tuple(sorted(expected_cells - actual_cells)),
                    tuple(sorted(actual_cells - expected_cells)),
                )
            )

        expected_supports = independent_supports(roles)
        actual_supports = set(all_supports(roles))
        if actual_supports != expected_supports:
            support_sets_complete = False
            failures.append((node, "support powerset mismatch"))

    for route in supports.routes:
        expected_matchings = independent_bond_matchings(route.coordinate)
        actual_matchings = set(optional_bond_matchings(route.coordinate))
        if actual_matchings != expected_matchings:
            bond_sets_complete = False
            failures.append(
                (
                    route.source_node,
                    "fresh bond matching mismatch",
                    route.route_id,
                )
            )

    selectors_well_founded = (
        not any(failure[1] == "selector schedule" for failure in failures)
        and len(constructors) == role_count
    )
    return ObservationRoleUniverseAudit(
        node_count=node_count,
        role_count=role_count,
        component_count=component_count,
        anchored_component_count=anchored_count,
        free_component_count=free_count,
        maximum_roles_at_one_node=maximum_roles,
        constructors=tuple(
            sorted(
                constructors,
                key=lambda row: (
                    row.source_node,
                    row.component_index,
                    row.construction_index,
                ),
            )
        ),
        selector_schedules_well_founded=selectors_well_founded,
        endpoint_cell_vocabulary_complete=endpoint_cells_complete,
        support_powersets_complete=support_sets_complete,
        fresh_bond_matchings_complete=bond_sets_complete,
        historical_generator_recovered=False,
        failures=tuple(failures),
    )


def render(audit: ObservationRoleUniverseAudit, verbose: bool = False) -> None:
    print(f"constructed observation nodes: {audit.node_count}")
    print(f"fresh role templates: {audit.role_count}")
    print(f"target-adjacency components: {audit.component_count}")
    print(f"anchored components: {audit.anchored_component_count}")
    print(f"free-endpoint components: {audit.free_component_count}")
    print(f"maximum roles at one node: {audit.maximum_roles_at_one_node}")
    print(
        "selector schedules well-founded: "
        f"{str(audit.selector_schedules_well_founded).lower()}"
    )
    print(
        "endpoint cell vocabulary complete: "
        f"{str(audit.endpoint_cell_vocabulary_complete).lower()}"
    )
    print(
        "support powersets complete: "
        f"{str(audit.support_powersets_complete).lower()}"
    )
    print(
        "fresh bond matchings complete: "
        f"{str(audit.fresh_bond_matchings_complete).lower()}"
    )
    print(
        "historical generator recovered: "
        f"{str(audit.historical_generator_recovered).lower()}"
    )
    print(
        "constructed role universe validated: "
        f"{str(audit.role_universe_validated).lower()}"
    )
    print(f"unresolved obligations: {len(audit.failures)}")
    if verbose:
        for failure in audit.failures:
            print(f"  UNRESOLVED: {failure}")
    print(f"VERDICT: {'CLEAN' if audit.complete else 'INCOMPLETE'}")


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument(
        "certificate",
        nargs="?",
        type=Path,
        default=Path("data/published_18_11_certificate.txt.gz"),
    )
    parser.add_argument("--verbose", action="store_true")
    args = parser.parse_args()
    audit = collect_observation_role_universe_audit(args.certificate)
    render(audit, args.verbose)
    return 0 if audit.complete else 1


if __name__ == "__main__":
    raise SystemExit(main())
