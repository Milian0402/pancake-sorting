#!/usr/bin/env python3
"""Resolve classified coverage obligations into typed zero-flip edges.

The coverage audits already prove that every omitted observation cell is
covered.  This module asks the stronger runtime question: which concrete child,
leaf, or root case should the controller enter without making another flip?
"""

from __future__ import annotations

import argparse
import json
import sys
from collections import Counter, defaultdict
from dataclasses import dataclass
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

from audit_cell_witnesses import (
    build_hypothetical,
    discharge_deep_single_letter,
    reverse_direction,
    subsumes,
)
from audit_surplus_successor import SURPLUS, classify_successor_case, successor_state
from audit_tree_coverage import (
    SingleLetterAudit,
    collect_single_letter_audit,
    normalize_fusion_anchor,
)
from reconstruct_tree import classify_cell
from reconstruct_tree import refined_path
from verify_published_certificate import EXPECTED_STAR_CASE


Node = tuple[str, ...]
Cell = tuple
INDUCTION_PATH = refined_path(EXPECTED_STAR_CASE)


@dataclass(frozen=True, slots=True)
class ExecutableCoverageEdge:
    obligation_id: str
    source_node: str
    target_kind: str
    target_id: str
    route_kind: str
    guard: str
    letter_mapping: tuple[tuple[str, str], ...]
    zero_flip: bool
    entailment_proved: bool


@dataclass(frozen=True, slots=True)
class ExecutableCoverageAudit:
    phase1_obligation_count: int
    direct_elastic_edge_count: int
    direct_witness_edge_count: int
    surplus_redispatch_edge_count: int
    joint_class_obligation_count: int
    joint_unique_target_count: int
    joint_ambiguous_target_count: int
    joint_missing_target_count: int
    induction_target_count: int
    target_kind_counts: tuple[tuple[str, int], ...]
    edges: tuple[ExecutableCoverageEdge, ...]
    joint_candidates: tuple[tuple[str, tuple[str, ...]], ...]
    failures: tuple[tuple, ...]

    @property
    def complete(self) -> bool:
        return (
            not self.failures
            and self.phase1_obligation_count == 4_386
            and len(self.edges)
            == self.phase1_obligation_count + self.joint_class_obligation_count
            and self.joint_class_obligation_count == 11
            and self.joint_unique_target_count == self.joint_class_obligation_count
            and self.joint_ambiguous_target_count == 0
            and self.joint_missing_target_count == 0
            and self.induction_target_count == 0
            and all(edge.zero_flip and edge.entailment_proved for edge in self.edges)
        )


def obligation_id(node: Node, letter: str, cell: Cell) -> str:
    return f"{'-'.join(node)}:{letter}:{json.dumps(cell, separators=(',', ':'))}"


def enumerated_targets(
    audit: SingleLetterAudit,
    node: Node,
) -> dict[Cell, tuple[Node, ...]]:
    _, _, expected, _ = audit.grids[node]
    targets: dict[Cell, list[Node]] = defaultdict(list)
    _, _, children = audit.records[node]
    for child in children:
        if child not in audit.skeleton:
            continue
        cell = normalize_fusion_anchor(
            classify_cell(audit.skeleton[child], audit.grids[node][0]),
            expected,
        )
        if cell in expected:
            targets[cell].append(child)
    return {
        cell: tuple(sorted(children))
        for cell, children in targets.items()
    }


def find_physical_leaf_witness(
    by_path: dict[Node, tuple[str, ...]],
    hypothetical: tuple[str, ...],
) -> tuple[str, Node, dict[str, str]] | None:
    for direction, candidate in (
        ("forward", hypothetical),
        ("reversed", reverse_direction(hypothetical)),
    ):
        for leaf in sorted(by_path):
            if leaf == INDUCTION_PATH:
                continue
            mapping = subsumes(by_path[leaf], candidate)
            if mapping is not None:
                return direction, leaf, mapping
    return None


def edge(
    node: Node,
    letter: str,
    cell: Cell,
    target_kind: str,
    target_id: str,
    route_kind: str,
    guard: str,
    mapping: dict[str, str],
) -> ExecutableCoverageEdge:
    return ExecutableCoverageEdge(
        obligation_id=obligation_id(node, letter, cell),
        source_node="-".join(node),
        target_kind=target_kind,
        target_id=target_id,
        route_kind=route_kind,
        guard=guard,
        letter_mapping=tuple(sorted(mapping.items())),
        zero_flip=True,
        entailment_proved=True,
    )


def collect_executable_coverage_audit(
    certificate: Path = Path("data/published_18_11_certificate.txt.gz"),
) -> ExecutableCoverageAudit:
    audit = collect_single_letter_audit(certificate)
    deep = discharge_deep_single_letter(audit)
    edges: list[ExecutableCoverageEdge] = []
    failures: list[tuple] = []
    kinds: Counter[str] = Counter()

    for node, letter, cell in deep.elastic:
        floating = cell[:3] + ("float",) if cell[0] == "gap" else cell
        targets = enumerated_targets(audit, node).get(floating, ())
        parent = tuple(obj.replace("#1", "I") for obj in audit.skeleton[node])
        hypothetical = build_hypothetical(parent, letter, cell)
        if hypothetical is None or len(targets) != 1:
            failures.append((node, letter, cell, "elastic target", targets))
            continue
        target = targets[0]
        if target == INDUCTION_PATH:
            failures.append((node, letter, cell, "elastic induction target"))
            continue
        mapping = subsumes(audit.skeleton[target], hypothetical)
        if mapping is None:
            failures.append((node, letter, cell, "elastic entailment", target))
            continue
        edges.append(
            edge(
                node,
                letter,
                cell,
                "macro_leaf" if target in audit.by_path else "dispatch_node",
                "-".join(target),
                "gap_elasticity",
                "attached cell specializes the enumerated floating cell",
                mapping,
            )
        )
        kinds["direct_elastic"] += 1

    for node, letter, cell, direction, leaf in deep.witnessed:
        parent = tuple(obj.replace("#1", "I") for obj in audit.skeleton[node])
        hypothetical = build_hypothetical(parent, letter, cell)
        proof = hypothetical and find_physical_leaf_witness(
            audit.by_path,
            hypothetical,
        )
        if proof is None or proof[:2] != (direction, leaf):
            failures.append((node, letter, cell, "witness changed"))
            continue
        edges.append(
            edge(
                node,
                letter,
                cell,
                "macro_leaf",
                "-".join(leaf),
                "global_witness",
                f"{direction} order-preserving structural embedding",
                proof[2],
            )
        )
        kinds["direct_witness"] += 1

    digit_obligations = [
        obligation for obligation in audit.obligations if len(obligation[0]) == 2
    ]
    for node, letter, cell in digit_obligations:
        parent = tuple(obj.replace("#1", "I") for obj in audit.skeleton[node])
        hypothetical = build_hypothetical(parent, letter, cell)
        if hypothetical is None:
            failures.append((node, letter, cell, "digit hypothetical"))
            continue
        post = successor_state(node[0], hypothetical)
        cases = sorted(classify_successor_case(post) & SURPLUS) if post else []
        if cases:
            if len(cases) != 1:
                failures.append((node, letter, cell, "ambiguous surplus", cases))
                continue
            edges.append(
                edge(
                    node,
                    letter,
                    cell,
                    "root_case",
                    cases[0],
                    "surplus_redispatch",
                    "verified Table-1 surplus pays before root redispatch",
                    {},
                )
            )
            kinds["surplus_redispatch"] += 1
            continue
        proof = find_physical_leaf_witness(audit.by_path, hypothetical)
        if proof is None:
            failures.append((node, letter, cell, "digit witness missing"))
            continue
        direction, leaf, _mapping = proof
        edges.append(
            edge(
                node,
                letter,
                cell,
                "macro_leaf",
                "-".join(leaf),
                "global_witness",
                f"{direction} order-preserving structural embedding",
                _mapping,
            )
        )
        kinds["direct_witness"] += 1

    joint_candidates: list[tuple[str, tuple[str, ...]]] = []
    joint_unique = joint_ambiguous = joint_missing = 0
    for node, letter, cell in sorted(audit.jointly_discharged):
        candidates: set[Node] = set()
        section = (node[0],)
        for digit in sorted(audit.children[section]):
            for grandchild in sorted(audit.children.get(digit, ())):
                if grandchild not in audit.skeleton:
                    continue
                if classify_cell(audit.skeleton[grandchild], letter) == cell:
                    candidates.add(grandchild)
        candidate_ids = tuple("-".join(candidate) for candidate in sorted(candidates))
        oid = obligation_id(node, letter, cell)
        joint_candidates.append((oid, candidate_ids))
        parent = tuple(obj.replace("#1", "I") for obj in audit.skeleton[node])
        hypothetical = build_hypothetical(parent, letter, cell)
        proof = hypothetical and find_physical_leaf_witness(
            audit.by_path,
            hypothetical,
        )
        if proof is not None:
            direction, leaf, _mapping = proof
            edges.append(
                edge(
                    node,
                    letter,
                    cell,
                    "macro_leaf",
                    "-".join(leaf),
                    "joint_global_witness",
                    f"{direction} order-preserving structural embedding",
                    _mapping,
                )
            )
            kinds["direct_witness"] += 1
            joint_unique += 1
        elif candidates:
            joint_ambiguous += 1
        else:
            joint_missing += 1

    counts = Counter(edge.target_kind for edge in edges)
    induction_targets = sum(
        row.target_id == "-".join(INDUCTION_PATH) for row in edges
    )
    return ExecutableCoverageAudit(
        phase1_obligation_count=len(audit.obligations),
        direct_elastic_edge_count=kinds["direct_elastic"],
        direct_witness_edge_count=kinds["direct_witness"],
        surplus_redispatch_edge_count=kinds["surplus_redispatch"],
        joint_class_obligation_count=len(audit.jointly_discharged),
        joint_unique_target_count=joint_unique,
        joint_ambiguous_target_count=joint_ambiguous,
        joint_missing_target_count=joint_missing,
        induction_target_count=induction_targets,
        target_kind_counts=tuple(sorted(counts.items())),
        edges=tuple(sorted(edges, key=lambda row: row.obligation_id)),
        joint_candidates=tuple(joint_candidates),
        failures=tuple(failures),
    )


def render(audit: ExecutableCoverageAudit, verbose: bool = False) -> None:
    print(f"phase-1 coverage obligations: {audit.phase1_obligation_count}")
    print(f"direct elastic edges: {audit.direct_elastic_edge_count}")
    print(f"direct witness edges: {audit.direct_witness_edge_count}")
    print(f"surplus redispatch edges: {audit.surplus_redispatch_edge_count}")
    print(f"typed executable edges: {len(audit.edges)}")
    print(f"joint-class obligations: {audit.joint_class_obligation_count}")
    print(f"joint unique targets: {audit.joint_unique_target_count}")
    print(f"joint ambiguous targets: {audit.joint_ambiguous_target_count}")
    print(f"joint missing targets: {audit.joint_missing_target_count}")
    print(f"induction targets: {audit.induction_target_count}")
    print(
        "target kinds: "
        + ", ".join(
            f"{kind}={count}" for kind, count in audit.target_kind_counts
        )
    )
    print(f"unresolved executable coverage edges: {len(audit.failures)}")
    if verbose:
        for obligation, candidates in audit.joint_candidates:
            print(f"  JOINT: {obligation} -> {','.join(candidates) or '-'}")
        for failure in audit.failures:
            print(f"  FAILURE: {failure}")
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
    audit = collect_executable_coverage_audit(args.certificate)
    render(audit, args.verbose)
    return 0 if audit.complete else 1


if __name__ == "__main__":
    raise SystemExit(main())
