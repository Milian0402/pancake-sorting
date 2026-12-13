#!/usr/bin/env python3
"""Audit multi-letter marginal domains against parent-derived full grids.

The all-role joint audit currently forms products only from cells observed in
the archived children.  That leaves a quantifier open: a fresh role might sit
in a parent cell that never appears under this node.  This audit derives the
full cell grid from the parent skeleton for every fresh role at every
multi-letter node.  Each cell outside the archived marginal must route away by
gap elasticity, a global leaf witness, or verified surplus-successor
arithmetic. Anything else remains a conservative candidate obligation. Role
supports and the raw observation universe are checked separately.

This closes only the marginal-domain part of the observation schema. The
constructed role universe and simultaneous products are checked separately,
and none of these classifications alone makes a controller transition
executable.
"""

from __future__ import annotations

import argparse
import json
import sys
from collections import Counter
from dataclasses import dataclass
from functools import cache
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

from audit_cell_witnesses import reverse_direction, subsumes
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
    build_hypothetical,
    classify_cell,
    letters_of,
    parent_frame,
)


MAX_MULTI_NODES = 64
MAX_ROLES = 160
MAX_OBLIGATIONS = 20_000

Node = tuple[str, ...]
Cell = tuple


@dataclass(frozen=True, slots=True)
class MarginalRoute:
    route_id: str
    source_node: Node
    role: str
    cell: Cell
    route_kind: str
    target: str
    evidence: str


@dataclass(frozen=True, slots=True)
class MarginalDomainAudit:
    multi_node_count: int
    renamed_node_count: int
    role_count: int
    expected_cell_count: int
    observed_cell_count: int
    omitted_cell_count: int
    elastic_count: int
    witnessed_count: int
    surplus_count: int
    routes: tuple[MarginalRoute, ...]
    unresolved: tuple[tuple, ...]

    @property
    def complete(self) -> bool:
        return not self.unresolved


def _visible_counts(state: tuple[str, ...]) -> tuple[int, int]:
    singletons = sum(
        obj != "_" and "~" not in obj and "*" not in obj for obj in state
    )
    blocks = sum(obj != "_" and ("~" in obj or "*" in obj) for obj in state)
    return singletons, blocks


def _shape(state: tuple[str, ...]) -> tuple[str, ...]:
    return tuple(
        "gap" if obj == "_" else "block" if "~" in obj else "singleton"
        for obj in state
    )


@cache
def _shape_subsumes(pattern: tuple[str, ...], candidate: tuple[str, ...]) -> bool:
    """Necessary name-free version of ``subsumes`` used as a cheap filter."""

    @cache
    def walk(pattern_index: int, candidate_index: int) -> bool:
        if pattern_index == len(pattern):
            return candidate_index == len(candidate)
        if pattern[pattern_index] == "gap":
            return any(
                walk(pattern_index + 1, following)
                for following in range(candidate_index, len(candidate) + 1)
            )
        while (
            candidate_index < len(candidate)
            and candidate[candidate_index] == "gap"
        ):
            candidate_index += 1
        return (
            candidate_index < len(candidate)
            and pattern[pattern_index] == candidate[candidate_index]
            and walk(pattern_index + 1, candidate_index + 1)
        )

    return walk(0, 0)


class LeafWitnessIndex:
    """Cheap necessary-shape filter before the full subsumption matcher."""

    def __init__(self, by_path: dict[Node, tuple[str, ...]]) -> None:
        self.rows = tuple(
            (node, pattern, _visible_counts(pattern), _shape(pattern))
            for node, pattern in sorted(by_path.items())
        )

    def find(self, hypothetical: tuple[str, ...]):
        for direction, candidate in (
            ("forward", hypothetical),
            ("reversed", reverse_direction(hypothetical)),
        ):
            candidate_singletons, candidate_blocks = _visible_counts(candidate)
            candidate_shape = _shape(candidate)
            for node, pattern, (singletons, blocks), pattern_shape in self.rows:
                if singletons > candidate_singletons or blocks > candidate_blocks:
                    continue
                if not _shape_subsumes(pattern_shape, candidate_shape):
                    continue
                mapping = subsumes(pattern, candidate)
                if mapping is not None:
                    return direction, node, mapping
        return None


def collect_observation_marginal_audit(
    certificate: Path = Path("data/published_18_11_certificate.txt.gz"),
    tree_audit: SingleLetterAudit | None = None,
) -> MarginalDomainAudit:
    audit = tree_audit or collect_single_letter_audit(certificate)
    witnesses = LeafWitnessIndex(audit.by_path)
    routes: list[MarginalRoute] = []
    unresolved: list[tuple] = []
    multi_node_count = renamed_node_count = role_count = 0
    expected_cell_count = observed_cell_count = omitted_cell_count = 0
    elastic_count = witnessed_count = surplus_count = 0

    for node, (observed_roles, _, children) in sorted(audit.records.items()):
        if not children:
            continue
        # Raw child names can differ only because a reconstructed positional
        # placeholder was given a different concrete alias.  The reducer's
        # observed-role count prevents those aliases from turning a one-role
        # node (or a section root) into a fake multi-role product.
        if len(node) == 1 or len(observed_roles) < 2:
            continue
        parent = audit.skeleton[node]
        parent_letters = letters_of(parent)
        dimensions = sorted(
            set().union(
                *(
                    letters_of(audit.skeleton[child]) - parent_letters
                    for child in children
                )
            )
        )
        if len(dimensions) < 2:
            continue
        multi_node_count += 1
        if any(role.startswith("#") for role in observed_roles):
            renamed_node_count += 1
        if multi_node_count > MAX_MULTI_NODES:
            raise ValueError(f"multi-node cap exceeded: {multi_node_count}")

        expected = set(gap_slots(parent))
        for role in dimensions:
            role_count += 1
            if role_count > MAX_ROLES:
                raise ValueError(f"role cap exceeded: {role_count}")
            observed = {
                normalize_fusion_anchor(
                    classify_cell(
                        parent_frame(audit.skeleton[child], role, parent),
                        role,
                    ),
                    expected,
                )
                for child in children
                if role in letters_of(audit.skeleton[child]) - parent_letters
            }
            observed.discard(("absent",))
            expected_cell_count += len(expected)
            observed_cell_count += len(observed)

            for cell in sorted(expected - observed):
                omitted_cell_count += 1
                if omitted_cell_count > MAX_OBLIGATIONS:
                    raise ValueError(
                        f"marginal obligation cap exceeded: {omitted_cell_count}"
                    )
                route_id = (
                    f"{'-'.join(node)}:{role}:"
                    + json.dumps(cell, separators=(",", ":"))
                )
                floating = cell[:3] + ("float",) if cell[0] == "gap" else cell
                if cell != floating and floating in observed:
                    elastic_count += 1
                    routes.append(
                        MarginalRoute(
                            route_id,
                            node,
                            role,
                            cell,
                            "gap_elasticity",
                            "same-node:floating-cell",
                            json.dumps(floating, separators=(",", ":")),
                        )
                    )
                    continue

                hypothetical = build_hypothetical(parent, role, cell)
                if hypothetical is None:
                    unresolved.append((node, role, cell, "cannot build"))
                    continue
                witness = witnesses.find(hypothetical)
                if witness is not None:
                    direction, target, mapping = witness
                    witnessed_count += 1
                    routes.append(
                        MarginalRoute(
                            route_id,
                            node,
                            role,
                            cell,
                            "witness",
                            "leaf:" + "-".join(target),
                            f"{direction}: {json.dumps(mapping, sort_keys=True)}",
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
                    surplus_count += 1
                    routes.append(
                        MarginalRoute(
                            route_id,
                            node,
                            role,
                            cell,
                            "surplus",
                            "root-case:" + ",".join(cases),
                            " ".join(post),
                        )
                    )
                    continue
                unresolved.append((node, role, cell, hypothetical))

    return MarginalDomainAudit(
        multi_node_count=multi_node_count,
        renamed_node_count=renamed_node_count,
        role_count=role_count,
        expected_cell_count=expected_cell_count,
        observed_cell_count=observed_cell_count,
        omitted_cell_count=omitted_cell_count,
        elastic_count=elastic_count,
        witnessed_count=witnessed_count,
        surplus_count=surplus_count,
        routes=tuple(sorted(routes, key=lambda route: route.route_id)),
        unresolved=tuple(unresolved),
    )


def render(audit: MarginalDomainAudit, verbose: bool = False) -> None:
    print(f"multi-letter nodes: {audit.multi_node_count}")
    print(f"nodes using positional role aliases: {audit.renamed_node_count}")
    print(f"fresh roles: {audit.role_count}")
    print(f"parent-derived cells: {audit.expected_cell_count}")
    print(f"archived marginal cells: {audit.observed_cell_count}")
    print(f"omitted marginal cells: {audit.omitted_cell_count}")
    print(
        "discharged: "
        f"elastic={audit.elastic_count}, witness={audit.witnessed_count}, "
        f"surplus={audit.surplus_count}"
    )
    print(f"unresolved marginal cells: {len(audit.unresolved)}")
    unresolved_nodes = Counter("-".join(item[0]) for item in audit.unresolved)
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
    audit = collect_observation_marginal_audit(args.certificate)
    render(audit, args.verbose)
    return 0 if audit.complete else 1


if __name__ == "__main__":
    raise SystemExit(main())
