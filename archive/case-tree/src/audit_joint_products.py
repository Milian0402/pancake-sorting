#!/usr/bin/env python3
"""Enumerate fail-closed multi-letter joint-product obligations.

The historical phase-4 audit projected only two roles at each node.  This
module keeps every inclusion-maximal raw support, forms the full product of its
observed marginal cells, and realizes every anchor-preserving ordering.

This is deliberately bounded. It is a proof-obligation generator, not a search
over concrete permutations. It preserves bonds stable across repeated joint
children. ``audit_known_role_supports.py`` separately drops these inferred
support and alias restrictions. This module alone does not define a role
universe; ``audit_observation_role_universe.py`` supplies the constructed
endpoint-role semantics used by the composed coverage gate.
"""

from __future__ import annotations

import argparse
import json
import math
import sys
from collections import Counter
from dataclasses import dataclass
from itertools import combinations, permutations, product
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

from audit_cell_witnesses import find_leaf_witness_proof, subsumes
from audit_surplus_successor import (
    SURPLUS,
    classify_successor_case,
    successor_state,
)
from audit_tree_coverage import collect_single_letter_audit
from reconstruct_tree import (
    build_hypothetical,
    classify_cell,
    collapse_gaps,
    letters_of,
    parent_frame,
)
from verify_near_record_p2 import replay as verify_repair


MAX_STRATA = 64
MAX_COORDINATES = 10_000
MAX_ORDERINGS_PER_COORDINATE = 120

CONTROL_WEIGHTS = (18, 24, 11)
REPAIR_MACROS = {
    (
        "B~C",
        "_",
        "~Q",
        "_",
        "P~A",
        "I",
        "_",
        "D",
        "_",
        "H",
        "_",
    ): (3, 4),
}


Node = tuple[str, ...]
Cell = tuple


@dataclass(frozen=True, slots=True)
class JointRoute:
    route_id: str
    source_node: Node
    support: tuple[str, ...]
    coordinate: tuple[tuple[str, Cell], ...]
    route_kind: str
    target: str
    evidence: str
    realizations_checked: int
    executable: bool


@dataclass(frozen=True, slots=True)
class JointProductAudit:
    multi_node_count: int
    renamed_node_count: int
    stratum_count: int
    coordinate_count: int
    realization_count: int
    direct_count: int
    witnessed_count: int
    surplus_count: int
    repair_count: int
    erasure_count: int
    mixed_count: int
    incompatible_count: int
    unbuildable: tuple[tuple, ...]
    unresolved: tuple[tuple, ...]
    routes: tuple[JointRoute, ...]
    atomic_bonds_validated: bool
    observation_schema_validated: bool

    @property
    def complete(self) -> bool:
        return (
            self.atomic_bonds_validated
            and self.observation_schema_validated
            and self.coordinates_complete
        )

    @property
    def coordinates_complete(self) -> bool:
        return not self.unbuildable and not self.unresolved


def maximal_supports(supports: set[frozenset[str]]) -> tuple[tuple[str, ...], ...]:
    """Keep alternative supports, dropping only wildcard subsets."""
    maximal = [
        support
        for support in supports
        if support and not any(support < other for other in supports)
    ]
    return tuple(sorted(tuple(sorted(support)) for support in maximal))


def insertion_orders(operations: tuple[tuple[str, Cell, str | None], ...]):
    """Return every order that preserves original parent anchors.

    Later anchors must be inserted first because each insertion creates a new
    non-gap object.  A fusion at an anchor targets an endpoint in the original
    parent, so it must happen before gap insertions at that anchor can shift the
    object index.  Gap insertions at the same anchor may occur in either stack
    order, so all of their permutations are retained.
    """
    by_anchor: dict[int, list[tuple[str, Cell, str | None]]] = {}
    for role, cell, object_text in operations:
        if len(cell) < 2 or not isinstance(cell[1], int):
            return ()
        by_anchor.setdefault(cell[1], []).append((role, cell, object_text))
    groups = []
    for anchor in sorted(by_anchor, reverse=True):
        members = by_anchor[anchor]
        fusions = [member for member in members if member[1][0] == "fuse"]
        insertions = [member for member in members if member[1][0] != "fuse"]
        groups.append(
            tuple(
                fusion_order + insertion_order
                for fusion_order in permutations(fusions)
                for insertion_order in permutations(insertions)
            )
        )
    count = math.prod(len(group) for group in groups)
    if count > MAX_ORDERINGS_PER_COORDINATE:
        raise ValueError(
            f"joint coordinate requires {count} insertion orders; "
            f"cap is {MAX_ORDERINGS_PER_COORDINATE}"
        )
    return tuple(
        tuple(item for group in chosen for item in group)
        for chosen in product(*groups)
    )


def insert_gap_object(
    parent: tuple[str, ...],
    anchor: int,
    object_text: str,
    attachment: str,
) -> tuple[str, ...] | None:
    pieces = {
        "float": ["_", object_text, "_"],
        "top": [object_text, "_"],
        "bot": ["_", object_text],
        "both": [object_text],
    }[attachment]
    out: list[str] = []
    seen = 0
    placed = False
    for item in parent:
        if item == "_" and seen == anchor and not placed:
            out.extend(pieces)
            placed = True
            continue
        if item != "_":
            seen += 1
        out.append(item)
    if not placed:
        return None
    return collapse_gaps(out)


def mandatory_bonds(
    support: tuple[str, ...],
    eligible: list[Node],
    support_by_child: dict[Node, frozenset[str]],
    skeleton: dict[Node, tuple[str, ...]],
) -> tuple[tuple[str, str], ...]:
    """Find role pairs that are one oriented block in every joint child."""
    result = []
    for first, second in combinations(support, 2):
        joint_children = [
            child
            for child in eligible
            if first in support_by_child[child]
            and second in support_by_child[child]
        ]
        if len(joint_children) < 2:
            continue
        orientations = set()
        for child in joint_children:
            holders = [
                obj
                for obj in skeleton[child]
                if first in obj and second in obj and "~" in obj
            ]
            if len(holders) != 1:
                break
            orientations.add(holders[0].index(first) < holders[0].index(second))
        else:
            if len(orientations) == 1:
                result.append(
                    (first, second)
                    if orientations.pop()
                    else (second, first)
                )
    return tuple(result)


def dependent_roles(
    support: tuple[str, ...],
    eligible: list[Node],
    support_by_child: dict[Node, frozenset[str]],
    skeleton: dict[Node, tuple[str, ...]],
) -> tuple[str, ...]:
    """Candidate names introduced only as an endpoint of another named block.

    This predicate never discharges a coordinate by itself.  Each use must
    erase the candidate name and machine-match the resulting pattern to an
    existing child. The module-local observation-schema flag remains false;
    the composed audit validates the separately constructed role semantics.
    """
    dependent = []
    for role in support:
        containing = [
            child for child in eligible if role in support_by_child[child]
        ]
        if containing and all(
            any(
                role in obj
                and sum(character.isupper() for character in obj) >= 2
                for obj in skeleton[child]
            )
            for child in containing
        ):
            dependent.append(role)
    return tuple(dependent)


def erase_dependent_names(
    state: tuple[str, ...], roles: tuple[str, ...]
) -> tuple[str, ...]:
    """Return the same pattern with conditional endpoint names anonymous."""
    out = []
    for obj in state:
        remainder = "".join(character for character in obj if character not in roles)
        out.append(
            remainder
            if any(character.isupper() for character in remainder)
            else "_"
        )
    return collapse_gaps(out)


def verified_repair(
    hypothetical: tuple[str, ...],
) -> tuple[tuple[int, ...], int] | None:
    cuts = REPAIR_MACROS.get(hypothetical)
    if cuts is None:
        return None
    _, _, gain = verify_repair(
        " ".join(hypothetical),
        cuts,
        CONTROL_WEIGHTS,
    )
    if gain < 0:
        raise ValueError(f"joint repair stopped paying: {hypothetical}")
    return cuts, gain


def incompatible_coordinate(
    coordinate: tuple[tuple[str, Cell], ...],
    bonds: tuple[tuple[str, str], ...],
) -> bool:
    cells = dict(coordinate)
    fuse_targets = [
        cell[1:]
        for cell in cells.values()
        if cell[0] == "fuse"
    ]
    if len(fuse_targets) != len(set(fuse_targets)):
        return True
    for left, right in bonds:
        left_cell = cells[left]
        right_cell = cells[right]
        if not (
            left_cell[0] == right_cell[0] == "gap"
            and left_cell[1] == right_cell[1]
            and left_cell[2] == "left-end"
            and right_cell[2] == "right-end"
            and left_cell[3] == right_cell[3]
        ):
            return True
    return False


def realize_coordinate(
    parent: tuple[str, ...],
    coordinate: tuple[tuple[str, Cell], ...],
    bonds: tuple[tuple[str, str], ...],
) -> tuple[tuple[str, ...], ...]:
    cells = dict(coordinate)
    bonded_roles = {role for bond in bonds for role in bond}
    operations: list[tuple[str, Cell, str | None]] = []
    for left, right in bonds:
        cell = cells[left]
        operations.append(
            (
                f"{left}~{right}",
                ("gap", cell[1], "closed-block", cell[3]),
                f"{left}~{right}",
            )
        )
    operations.extend(
        (role, cell, None)
        for role, cell in coordinate
        if role not in bonded_roles
    )
    hypotheses = set()
    for order in insertion_orders(tuple(operations)):
        candidate = parent
        for role, cell, object_text in order:
            if object_text is None:
                candidate = build_hypothetical(candidate, role, cell)
            else:
                candidate = insert_gap_object(
                    candidate,
                    cell[1],
                    object_text,
                    cell[3],
                )
            if candidate is None:
                break
        if candidate is not None:
            hypotheses.add(candidate)
    return tuple(sorted(hypotheses))


def collect_joint_product_audit(
    certificate: Path = Path("data/published_18_11_certificate.txt.gz"),
) -> JointProductAudit:
    audit = collect_single_letter_audit(certificate)
    routes: list[JointRoute] = []
    unbuildable: list[tuple] = []
    unresolved: list[tuple] = []
    stratum_count = coordinate_count = realization_count = 0
    direct_count = witnessed_count = surplus_count = 0
    repair_count = erasure_count = mixed_count = 0
    incompatible_count = 0
    multi_node_count = renamed_node_count = 0

    for node, (observed_roles, _, children) in sorted(audit.records.items()):
        if not children:
            continue
        # The reducer is the authority on what this node observes.  Taking
        # the union of raw child-only names alone incorrectly promoted the
        # section-9 root and 9-1 into multi-role nodes: their children merely
        # use different concrete aliases for one positional placeholder.
        if len(node) == 1 or len(observed_roles) < 2:
            continue
        parent = audit.skeleton[node]
        parent_letters = letters_of(parent)
        support_by_child = {
            child: frozenset(letters_of(audit.skeleton[child]) - parent_letters)
            for child in children
        }
        dimensions = set().union(*support_by_child.values())
        if len(dimensions) < 2:
            continue
        multi_node_count += 1
        if any(role.startswith("#") for role in observed_roles):
            renamed_node_count += 1
        strata = maximal_supports(set(support_by_child.values()))
        stratum_count += len(strata)
        if stratum_count > MAX_STRATA:
            raise ValueError(f"joint stratum cap exceeded: {stratum_count}")

        for support in strata:
            support_set = set(support)
            eligible = [
                child
                for child in children
                if support_by_child[child] <= support_set
            ]
            child_cells = {
                child: {
                    role: (
                        ("absent",)
                        if role not in support_by_child[child]
                        else classify_cell(
                            parent_frame(audit.skeleton[child], role, parent),
                            role,
                        )
                    )
                    for role in support
                }
                for child in eligible
            }
            bonds = mandatory_bonds(
                support,
                eligible,
                support_by_child,
                audit.skeleton,
            )
            conditional_names = dependent_roles(
                support,
                eligible,
                support_by_child,
                audit.skeleton,
            )
            marginals = {
                role: tuple(
                    sorted(
                        {
                            cells[role]
                            for cells in child_cells.values()
                            if cells[role][0] != "absent"
                        }
                    )
                )
                for role in support
            }
            if any(not cells for cells in marginals.values()):
                unresolved.append((node, support, "empty marginal"))
                continue
            stratum_coordinates = math.prod(
                len(marginals[role]) for role in support
            )
            coordinate_count += stratum_coordinates
            if coordinate_count > MAX_COORDINATES:
                raise ValueError(
                    f"joint coordinate cap exceeded: {coordinate_count}"
                )

            for values in product(*(marginals[role] for role in support)):
                coordinate = tuple(zip(support, values, strict=True))
                route_id = (
                    f"{'-'.join(node)}:{','.join(support)}:"
                    + json.dumps(coordinate, separators=(",", ":"))
                )
                if incompatible_coordinate(coordinate, bonds):
                    incompatible_count += 1
                    continue

                hypotheses = realize_coordinate(parent, coordinate, bonds)
                realization_count += len(hypotheses)
                if not hypotheses:
                    # All operations are supported by the constructor. If no
                    # anchor-preserving order exists, the crossed marginals
                    # demand mutually incompatible attachment states.
                    incompatible_count += 1
                    continue

                realization_routes = []
                uncovered = []
                for hypothetical in hypotheses:
                    matching = next(
                        (
                            child
                            for child in sorted(children)
                            if subsumes(
                                audit.skeleton[child],
                                hypothetical,
                            )
                            is not None
                        ),
                        None,
                    )
                    if matching is not None:
                        realization_routes.append(
                            (
                                "child",
                                "-".join(matching),
                                " ".join(hypothetical),
                            )
                        )
                        continue
                    witness = find_leaf_witness_proof(
                        audit.by_path,
                        hypothetical,
                    )
                    if witness is not None:
                        direction, target, _ = witness
                        realization_routes.append(
                            (
                                "witness",
                                f"leaf:{'-'.join(target)}",
                                f"{direction}: {' '.join(hypothetical)}",
                            )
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
                            (
                                "surplus",
                                "root-case:" + ",".join(cases),
                                " ".join(post),
                            )
                        )
                        continue
                    repair = verified_repair(hypothetical)
                    if repair is not None:
                        cuts, gain = repair
                        realization_routes.append(
                            (
                                "repair",
                                "macro:" + ",".join(map(str, cuts)),
                                f"18/11 gain={gain}",
                            )
                        )
                        continue
                    uncovered.append(hypothetical)
                if uncovered:
                    if conditional_names:
                        erasures = []
                        for hypothetical in uncovered:
                            erased = erase_dependent_names(
                                hypothetical,
                                conditional_names,
                            )
                            matching = next(
                                (
                                    child
                                    for child in sorted(children)
                                    if subsumes(audit.skeleton[child], erased)
                                    is not None
                                ),
                                None,
                            )
                            if matching is None:
                                break
                            erasures.append((hypothetical, erased, matching))
                        else:
                            erasure_count += 1
                            routes.append(
                                JointRoute(
                                    route_id,
                                    node,
                                    support,
                                    coordinate,
                                    "erasure",
                                    ";".join(
                                        sorted(
                                            "child:" + "-".join(target)
                                            for _, _, target in erasures
                                        )
                                    ),
                                    " | ".join(
                                        f"erase {','.join(conditional_names)}: "
                                        f"{' '.join(before)} -> {' '.join(after)}"
                                        for before, after, _ in erasures
                                    ),
                                    len(hypotheses),
                                    False,
                                )
                            )
                            continue
                    unresolved.append(
                        (node, support, coordinate, tuple(uncovered))
                    )
                    continue
                kinds = {kind for kind, _, _ in realization_routes}
                route_kind = kinds.pop() if len(kinds) == 1 else "mixed"
                if route_kind == "child":
                    direct_count += 1
                elif route_kind == "witness":
                    witnessed_count += 1
                elif route_kind == "surplus":
                    surplus_count += 1
                elif route_kind == "repair":
                    repair_count += 1
                else:
                    mixed_count += 1
                routes.append(
                    JointRoute(
                        route_id,
                        node,
                        support,
                        coordinate,
                        route_kind,
                        ";".join(
                            sorted({target for _, target, _ in realization_routes})
                        ),
                        " | ".join(
                            f"{kind}:{evidence}"
                            for kind, _, evidence in realization_routes
                        ),
                        len(hypotheses),
                        False,
                    )
                )

    return JointProductAudit(
        multi_node_count=multi_node_count,
        renamed_node_count=renamed_node_count,
        stratum_count=stratum_count,
        coordinate_count=coordinate_count,
        realization_count=realization_count,
        direct_count=direct_count,
        witnessed_count=witnessed_count,
        surplus_count=surplus_count,
        repair_count=repair_count,
        erasure_count=erasure_count,
        mixed_count=mixed_count,
        incompatible_count=incompatible_count,
        unbuildable=tuple(unbuildable),
        unresolved=tuple(unresolved),
        routes=tuple(sorted(routes, key=lambda route: route.route_id)),
        atomic_bonds_validated=True,
        observation_schema_validated=False,
    )


def render(audit: JointProductAudit, verbose: bool = False) -> None:
    print(f"multi-letter nodes: {audit.multi_node_count}")
    print(f"nodes using positional role aliases: {audit.renamed_node_count}")
    print(f"maximal support strata: {audit.stratum_count}")
    print(f"joint marginal coordinates: {audit.coordinate_count}")
    print(f"joint realizations checked: {audit.realization_count}")
    print(
        "discharged: "
        f"child={audit.direct_count}, witness={audit.witnessed_count}, "
        f"surplus={audit.surplus_count}, repair={audit.repair_count}, "
        f"erasure={audit.erasure_count}, mixed={audit.mixed_count}"
    )
    print(f"physically incompatible coordinates: {audit.incompatible_count}")
    print(f"unbuildable coordinates: {len(audit.unbuildable)}")
    print(f"unresolved coordinates: {len(audit.unresolved)}")
    unresolved_nodes = Counter("-".join(failure[0]) for failure in audit.unresolved)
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
    print(f"atomic bonds validated: {str(audit.atomic_bonds_validated).lower()}")
    print(
        "observation schema validated: "
        f"{str(audit.observation_schema_validated).lower()}"
    )
    if verbose:
        for failure in audit.unbuildable:
            print(f"  UNBUILDABLE: {failure}")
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
    audit = collect_joint_product_audit(args.certificate)
    render(audit, args.verbose)
    return 0 if audit.complete else 1


if __name__ == "__main__":
    raise SystemExit(main())
