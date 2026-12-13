#!/usr/bin/env python3
"""Conservatively close support products over every reconstructed raw role.

The primary joint audit follows the maximal role supports seen in archived
children.  This audit deliberately forgets those support restrictions.  At
every non-root node with at least two concrete child-only names it:

* treats positional aliases as distinct roles that may coexist;
* enumerates every subset of those roles, including the empty subset;
* crosses every archived marginal cell for the selected roles; and
* realizes both separate and compatible newly bonded role pairs.

Closing this finite over-approximation removes dependence on the reconstructed
support combinations and positional-alias identifications. It does not recover
the missing historical generator. ``audit_observation_role_universe.py``
instead defines and validates the controller's constructed endpoint-role
language. Parent-derived cells outside the archived marginals are checked
separately by ``audit_observation_marginals.py``.
"""

from __future__ import annotations

import argparse
import json
import re
import sys
from collections import Counter
from dataclasses import dataclass
from itertools import combinations, product
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

from audit_joint_products import (
    Cell,
    Node,
    incompatible_coordinate,
    realize_coordinate,
)
from audit_observation_marginals import LeafWitnessIndex
from audit_surplus_successor import (
    SURPLUS,
    classify_successor_case,
    successor_state,
)
from audit_tree_coverage import (
    SingleLetterAudit,
    collect_single_letter_audit,
    gap_slots,
    normalize_fusion_anchor,
)
from reconstruct_tree import (
    classify_cell,
    collapse_gaps,
    letters_of,
    parent_frame,
)
from audit_cell_witnesses import subsumes


MAX_NODES = 64
MAX_ROLES_PER_NODE = 8
MAX_SUPPORTS = 512
MAX_COORDINATES = 10_000
MAX_REALIZATIONS = 50_000
PLACEHOLDER = re.compile(r"#\d+")


@dataclass(frozen=True, slots=True)
class KnownSupportRoute:
    route_id: str
    source_node: Node
    support: tuple[str, ...]
    coordinate: tuple[tuple[str, Cell], ...]
    route_kind: str
    targets: tuple[str, ...]
    realizations_checked: int
    executable: bool = False


@dataclass(frozen=True, slots=True)
class KnownRoleSupportAudit:
    node_count: int
    alias_overapprox_node_count: int
    raw_role_count: int
    support_count: int
    coordinate_count: int
    realization_count: int
    direct_count: int
    witnessed_count: int
    surplus_count: int
    mixed_count: int
    incompatible_count: int
    routes: tuple[KnownSupportRoute, ...]
    full_supports: tuple[tuple[Node, tuple[str, ...]], ...]
    unresolved: tuple[tuple, ...]
    positional_alias_dependence_eliminated: bool
    role_universe_validated: bool

    @property
    def complete(self) -> bool:
        """Every coordinate in this conservative finite scope is routed."""
        return not self.unresolved


def all_supports(roles: tuple[str, ...]) -> tuple[tuple[str, ...], ...]:
    """Every subset, including no fresh role at all."""
    return tuple(
        support
        for size in range(len(roles) + 1)
        for support in combinations(roles, size)
    )


def erase_parent_placeholders(parent: tuple[str, ...]) -> tuple[str, ...]:
    """Relax each positional singleton or block end back into anonymity."""
    relaxed = []
    for obj in parent:
        remainder = PLACEHOLDER.sub("", obj)
        if any(character.isupper() for character in remainder):
            relaxed.append(remainder)
        else:
            relaxed.append("_")
    return collapse_gaps(relaxed)


def optional_bond_matchings(
    coordinate: tuple[tuple[str, Cell], ...],
) -> tuple[tuple[tuple[str, str], ...], ...]:
    """All disjoint fresh-role bonds compatible with the marginal cells."""
    cells = dict(coordinate)
    candidates = []
    for left, right in combinations(sorted(cells), 2):
        left_cell = cells[left]
        right_cell = cells[right]
        if not (
            left_cell[0] == right_cell[0] == "gap"
            and left_cell[1] == right_cell[1]
            and left_cell[3] == right_cell[3]
        ):
            continue
        if left_cell[2] == "left-end" and right_cell[2] == "right-end":
            candidates.append((left, right))
        elif right_cell[2] == "left-end" and left_cell[2] == "right-end":
            candidates.append((right, left))

    matchings: set[tuple[tuple[str, str], ...]] = set()

    def visit(index: int, used: frozenset[str], chosen: tuple) -> None:
        if index == len(candidates):
            matchings.add(tuple(sorted(chosen)))
            return
        visit(index + 1, used, chosen)
        bond = candidates[index]
        if not used.intersection(bond):
            visit(index + 1, used.union(bond), chosen + (bond,))

    visit(0, frozenset(), ())
    return tuple(sorted(matchings))


def collect_known_role_support_audit(
    certificate: Path = Path("data/published_18_11_certificate.txt.gz"),
    tree_audit: SingleLetterAudit | None = None,
) -> KnownRoleSupportAudit:
    audit = tree_audit or collect_single_letter_audit(certificate)
    witnesses = LeafWitnessIndex(audit.by_path)
    routes: list[KnownSupportRoute] = []
    full_supports: list[tuple[Node, tuple[str, ...]]] = []
    unresolved: list[tuple] = []
    node_count = alias_node_count = raw_role_count = 0
    support_count = coordinate_count = realization_count = 0
    direct_count = witnessed_count = surplus_count = mixed_count = 0
    incompatible_count = 0

    for node, (observed_roles, _, kept_children) in sorted(audit.records.items()):
        if len(node) == 1:
            continue
        children = sorted(kept_children)
        raw_parent = audit.skeleton[node]
        raw_parent_letters = letters_of(raw_parent)
        roles = tuple(
            sorted(
                set().union(
                    *(
                        letters_of(audit.skeleton[child]) - raw_parent_letters
                        for child in children
                    )
                )
            )
        )
        if len(roles) < 2:
            continue
        parent = erase_parent_placeholders(raw_parent)
        node_count += 1
        raw_role_count += len(roles)
        full_supports.append((node, roles))
        alias_dependent = (
            any(role.startswith("#") for role in observed_roles)
            or any(role.startswith("#") for role in raw_parent_letters)
        )
        alias_node_count += int(alias_dependent)
        if node_count > MAX_NODES:
            raise ValueError(f"known-role node cap exceeded: {node_count}")
        if len(roles) > MAX_ROLES_PER_NODE:
            raise ValueError(
                f"{'-'.join(node)} has {len(roles)} raw roles; "
                f"cap is {MAX_ROLES_PER_NODE}"
            )

        expected = set(gap_slots(parent))
        marginals = {}
        for role in roles:
            cells = {
                normalize_fusion_anchor(
                    classify_cell(
                        parent_frame(audit.skeleton[child], role, parent),
                        role,
                    ),
                    expected,
                )
                for child in children
                if role in letters_of(audit.skeleton[child]) - raw_parent_letters
            }
            cells.discard(("absent",))
            outside = cells - expected
            if outside:
                raise ValueError(
                    f"{'-'.join(node)} role {role} has cells outside the "
                    f"relaxed parent grid: {sorted(outside)}"
                )
            marginals[role] = tuple(sorted(cells))

        supports = all_supports(roles)
        support_count += len(supports)
        if support_count > MAX_SUPPORTS:
            raise ValueError(f"known-role support cap exceeded: {support_count}")
        for support in supports:
            coordinates = (
                ((),)
                if not support
                else product(*(marginals[role] for role in support))
            )
            for values in coordinates:
                coordinate = tuple(zip(support, values, strict=True))
                coordinate_count += 1
                if coordinate_count > MAX_COORDINATES:
                    raise ValueError(
                        f"known-role coordinate cap exceeded: {coordinate_count}"
                    )
                route_id = (
                    f"{'-'.join(node)}:{','.join(support)}:"
                    + json.dumps(coordinate, separators=(",", ":"))
                )
                if incompatible_coordinate(coordinate, ()):
                    incompatible_count += 1
                    continue

                if not support:
                    hypotheses = (parent,)
                else:
                    hypotheses = tuple(
                        sorted(
                            {
                                hypothesis
                                for bonds in optional_bond_matchings(coordinate)
                                for hypothesis in realize_coordinate(
                                    parent,
                                    coordinate,
                                    bonds,
                                )
                            }
                        )
                    )
                realization_count += len(hypotheses)
                if realization_count > MAX_REALIZATIONS:
                    raise ValueError(
                        "known-role realization cap exceeded: "
                        f"{realization_count}"
                    )
                if not hypotheses:
                    incompatible_count += 1
                    continue

                realization_routes = []
                uncovered = []
                for hypothetical in hypotheses:
                    matching = next(
                        (
                            child
                            for child in children
                            if subsumes(audit.skeleton[child], hypothetical)
                            is not None
                        ),
                        None,
                    )
                    if matching is not None:
                        realization_routes.append(
                            ("child", "child:" + "-".join(matching))
                        )
                        continue
                    witness = witnesses.find(hypothetical)
                    if witness is not None:
                        direction, target, _ = witness
                        realization_routes.append(
                            ("witness", f"{direction}:leaf:{'-'.join(target)}")
                        )
                        continue
                    post = successor_state(node[0], hypothetical)
                    cases = (
                        sorted(classify_successor_case(post) & SURPLUS)
                        if post
                        else []
                    )
                    if cases:
                        realization_routes.append(
                            ("surplus", "root-case:" + ",".join(cases))
                        )
                        continue
                    uncovered.append(hypothetical)
                if uncovered:
                    unresolved.append(
                        (node, support, coordinate, tuple(uncovered))
                    )
                    continue

                kinds = {kind for kind, _ in realization_routes}
                route_kind = kinds.pop() if len(kinds) == 1 else "mixed"
                if route_kind == "child":
                    direct_count += 1
                elif route_kind == "witness":
                    witnessed_count += 1
                elif route_kind == "surplus":
                    surplus_count += 1
                else:
                    mixed_count += 1
                routes.append(
                    KnownSupportRoute(
                        route_id=route_id,
                        source_node=node,
                        support=support,
                        coordinate=coordinate,
                        route_kind=route_kind,
                        targets=tuple(
                            sorted({target for _, target in realization_routes})
                        ),
                        realizations_checked=len(hypotheses),
                    )
                )

    return KnownRoleSupportAudit(
        node_count=node_count,
        alias_overapprox_node_count=alias_node_count,
        raw_role_count=raw_role_count,
        support_count=support_count,
        coordinate_count=coordinate_count,
        realization_count=realization_count,
        direct_count=direct_count,
        witnessed_count=witnessed_count,
        surplus_count=surplus_count,
        mixed_count=mixed_count,
        incompatible_count=incompatible_count,
        routes=tuple(sorted(routes, key=lambda route: route.route_id)),
        full_supports=tuple(full_supports),
        unresolved=tuple(unresolved),
        positional_alias_dependence_eliminated=not unresolved,
        role_universe_validated=False,
    )


def render(audit: KnownRoleSupportAudit, verbose: bool = False) -> None:
    print(f"non-root raw-role nodes: {audit.node_count}")
    print(
        "nodes conservatively over-approximating positional aliases: "
        f"{audit.alias_overapprox_node_count}"
    )
    print(f"raw roles: {audit.raw_role_count}")
    print(f"role supports including empty: {audit.support_count}")
    print(f"observed-cell support coordinates: {audit.coordinate_count}")
    print(f"realizations checked: {audit.realization_count}")
    print(
        "discharged: "
        f"child={audit.direct_count}, witness={audit.witnessed_count}, "
        f"surplus={audit.surplus_count}, mixed={audit.mixed_count}"
    )
    print(f"physically incompatible coordinates: {audit.incompatible_count}")
    print(f"unresolved coordinates: {len(audit.unresolved)}")
    unresolved_nodes = Counter("-".join(row[0]) for row in audit.unresolved)
    print(
        "unresolved by node: "
        + (
            ", ".join(
                f"{node}={count}"
                for node, count in sorted(unresolved_nodes.items())
            )
            or "none"
        )
    )
    print(
        "positional-alias dependence eliminated: "
        f"{str(audit.positional_alias_dependence_eliminated).lower()}"
    )
    print(
        "raw role universe validated: "
        f"{str(audit.role_universe_validated).lower()}"
    )
    if verbose:
        for failure in audit.unresolved:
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
    audit = collect_known_role_support_audit(args.certificate)
    render(audit, args.verbose)
    return 0 if audit.complete else 1


if __name__ == "__main__":
    raise SystemExit(main())
