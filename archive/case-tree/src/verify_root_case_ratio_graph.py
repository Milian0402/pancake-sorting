#!/usr/bin/env python3
"""Independently verify the nine-root-case quotient TSV."""

from __future__ import annotations

import argparse
import csv
from collections import Counter, defaultdict
from pathlib import Path

from verify_published_certificate import (
    EXPECTED_STAR_CASE,
    parse_certificate,
    read_certificate,
)


ROOT_CASES = tuple(str(index) for index in range(1, 10))
EXPECTED_EDGES = 18_264
EXPECTED_EXACT_OBSTRUCTIONS = ("3-3a-o", "3-3h-j")


def independently_visible_case(state: str) -> tuple[str, ...]:
    objects = tuple(state.replace("|", " ").split())
    top = objects[0]
    if "~" in top or not top.isupper():
        return ()
    letters = {letter for token in objects for letter in token if letter.isupper()}
    partners = (chr(ord(top) - 1), chr(ord(top) + 1))
    certain: set[str] = set()
    for partner in partners:
        if partner not in letters:
            continue
        holder = next(token for token in objects if partner in token)
        if holder == partner:
            certain.add("1")
        elif holder.startswith(partner):
            certain.add("2")
    if all(
        partner in letters
        and "~" in (holder := next(token for token in objects if partner in token))
        and holder.endswith(partner)
        for partner in partners
    ):
        certain.add("3")
    if len(certain) > 1:
        raise ValueError(f"ambiguous independently visible case: {certain}")
    return tuple(sorted(certain))


def independently_possible_targets(state: str) -> tuple[tuple[str, ...], str, bool]:
    visible = independently_visible_case(state)
    if visible:
        return visible, "visible_exact", True
    top = state.replace("|", " ").split()[0]
    if top == "_":
        return ROOT_CASES, "hidden_top_overapprox", False
    if "~" in top or "*" in top:
        return ROOT_CASES[3:], "block_top_overapprox", False
    return ROOT_CASES[:3], "singleton_top_overapprox", False


def verify(
    graph: Path,
    certificate: Path = Path("data/published_18_11_certificate.txt.gz"),
) -> dict[str, object]:
    cases = {
        case.name: case
        for case in parse_certificate(read_certificate(certificate).decode("ascii"))
        if case.name != EXPECTED_STAR_CASE
    }
    rows_by_leaf: dict[str, list[dict[str, str]]] = defaultdict(list)
    outcome_ids: set[str] = set()
    with graph.open(newline="", encoding="utf-8") as handle:
        reader = csv.DictReader(handle, delimiter="\t")
        required = {
            "source",
            "target",
            "outcome_id",
            "leaf_name",
            "final_state",
            "target_basis",
            "target_entailment_proved",
            "exact_obstruction",
            "delta_blocks",
            "delta_singletons",
            "flips",
            "published_surplus",
            "exposure",
        }
        if reader.fieldnames is None or not required.issubset(reader.fieldnames):
            raise ValueError(f"unexpected root-case graph header: {reader.fieldnames}")
        for line_number, row in enumerate(reader, 2):
            leaf_name = row["leaf_name"]
            if leaf_name not in cases:
                raise ValueError(f"line {line_number}: unknown physical leaf")
            if row["outcome_id"] in outcome_ids:
                raise ValueError(f"line {line_number}: duplicate outcome ID")
            outcome_ids.add(row["outcome_id"])
            rows_by_leaf[leaf_name].append(row)
    if len(outcome_ids) != EXPECTED_EDGES:
        raise ValueError(f"root-case edge census changed: {len(outcome_ids)}")
    if set(rows_by_leaf) != set(cases):
        raise ValueError("root-case graph does not cover every physical leaf")

    exact_obstructions: list[str] = []
    basis_edges: Counter[str] = Counter()
    tight_edges = 0
    for leaf_name, rows in rows_by_leaf.items():
        case = cases[leaf_name]
        targets, basis, proved = independently_possible_targets(case.states[-1])
        actual_targets = tuple(sorted(row["target"].removeprefix("case-") for row in rows))
        if actual_targets != targets:
            raise ValueError(f"{leaf_name}: target set changed: {actual_targets}")
        expected_source = f"case-{leaf_name[0]}"
        vector = (case.delta_blocks, case.delta_singletons, case.flips)
        surplus = -(24 * vector[0] + 18 * vector[1] + 11 * vector[2])
        edge_exposure = -vector[1] - 5 * vector[0]
        for row in rows:
            if row["source"] != expected_source:
                raise ValueError(f"{leaf_name}: source mode changed")
            if row["final_state"] != case.states[-1]:
                raise ValueError(f"{leaf_name}: final state changed")
            if row["target_basis"] != basis:
                raise ValueError(f"{leaf_name}: target basis changed")
            if (row["target_entailment_proved"] == "True") != proved:
                raise ValueError(f"{leaf_name}: target proof flag changed")
            if tuple(map(int, (row["delta_blocks"], row["delta_singletons"], row["flips"]))) != vector:
                raise ValueError(f"{leaf_name}: macro vector changed")
            if int(row["published_surplus"]) != surplus or int(row["exposure"]) != edge_exposure:
                raise ValueError(f"{leaf_name}: transformed weights changed")
            expected_obstruction = (
                proved
                and row["target"] == expected_source
                and surplus == 0
                and edge_exposure > 0
            )
            if (row["exact_obstruction"] == "True") != expected_obstruction:
                raise ValueError(f"{leaf_name}: exact-obstruction flag changed")
            if expected_obstruction:
                exact_obstructions.append(leaf_name)
            basis_edges[basis] += 1
            tight_edges += int(surplus == 0)

    if tuple(sorted(exact_obstructions)) != EXPECTED_EXACT_OBSTRUCTIONS:
        raise ValueError(f"exact obstruction set changed: {exact_obstructions}")
    return {
        "verified": True,
        "states": 9,
        "physical_leaves": len(cases),
        "edges": len(outcome_ids),
        "tight_edges": tight_edges,
        "target_basis_edges": dict(sorted(basis_edges.items())),
        "exact_obstruction_leaves": list(EXPECTED_EXACT_OBSTRUCTIONS),
    }


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("graph", type=Path)
    parser.add_argument(
        "--certificate",
        type=Path,
        default=Path("data/published_18_11_certificate.txt.gz"),
    )
    args = parser.parse_args()
    for key, value in verify(args.graph, args.certificate).items():
        print(f"{key}: {value}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
