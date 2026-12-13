#!/usr/bin/env python3
"""Independently verify the repaired full graph and exact-target frontier."""

from __future__ import annotations

import argparse
import csv
from collections import Counter, defaultdict
from pathlib import Path

from verify_case3_obstruction_replacements import (
    REPLACEMENTS,
    verify as verify_replacements,
)
from verify_published_certificate import (
    EXPECTED_STAR_CASE,
    parse_certificate,
    read_certificate,
)
from verify_root_case_ratio_graph import independently_possible_targets


EXPECTED_EDGES = 18_280
EXPECTED_EXACT_EDGES = 274


def read_rows(path: Path) -> list[dict[str, str]]:
    with path.open(newline="", encoding="utf-8") as handle:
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
            raise ValueError(f"unexpected repaired graph header: {reader.fieldnames}")
        return list(reader)


def verify(
    graph: Path,
    exact_subgraph: Path,
    certificate: Path = Path("data/published_18_11_certificate.txt.gz"),
) -> dict[str, object]:
    replacement_report = verify_replacements(certificate)
    if not replacement_report["arbitrary_spectators_proved"]:
        raise ValueError("independent replacement proof became incomplete")
    cases = {
        case.name: case
        for case in parse_certificate(read_certificate(certificate).decode("ascii"))
        if case.name != EXPECTED_STAR_CASE
    }
    rows = read_rows(graph)
    if len(rows) != EXPECTED_EDGES:
        raise ValueError(f"repaired edge census changed: {len(rows)}")
    if len({row["outcome_id"] for row in rows}) != len(rows):
        raise ValueError("duplicate repaired outcome IDs")
    by_leaf: dict[str, list[dict[str, str]]] = defaultdict(list)
    for row in rows:
        by_leaf[row["leaf_name"]].append(row)
    if set(by_leaf) != set(cases):
        raise ValueError("repaired graph does not cover every physical leaf")

    exact_ids: set[str] = set()
    basis_counts: Counter[str] = Counter()
    for leaf_name, leaf_rows in by_leaf.items():
        case = cases[leaf_name]
        if leaf_name in REPLACEMENTS:
            cuts, expected_final = REPLACEMENTS[leaf_name]
            targets = tuple(str(index) for index in range(1, 10))
            basis = "replacement_hidden_top"
            proved = False
            vector = (-1, 0, 2)
            surplus, edge_exposure = 2, 5
            expected_action = "case3-two-flip-replacement:" + ",".join(
                map(str, cuts)
            )
        else:
            targets, basis, proved = independently_possible_targets(case.states[-1])
            expected_final = case.states[-1]
            vector = (case.delta_blocks, case.delta_singletons, case.flips)
            surplus = -(24 * vector[0] + 18 * vector[1] + 11 * vector[2])
            edge_exposure = -vector[1] - 5 * vector[0]
            expected_action = None
        actual_targets = tuple(
            sorted(row["target"].removeprefix("case-") for row in leaf_rows)
        )
        if actual_targets != targets:
            raise ValueError(f"{leaf_name}: repaired targets changed")
        for row in leaf_rows:
            if row["source"] != f"case-{leaf_name[0]}":
                raise ValueError(f"{leaf_name}: repaired source changed")
            if row["final_state"] != expected_final or row["target_basis"] != basis:
                raise ValueError(f"{leaf_name}: repaired target evidence changed")
            if (row["target_entailment_proved"] == "True") != proved:
                raise ValueError(f"{leaf_name}: repaired proof flag changed")
            actual_vector = tuple(
                map(
                    int,
                    (
                        row["delta_blocks"],
                        row["delta_singletons"],
                        row["flips"],
                    ),
                )
            )
            if actual_vector != vector:
                raise ValueError(f"{leaf_name}: repaired vector changed")
            if int(row["published_surplus"]) != surplus or int(row["exposure"]) != edge_exposure:
                raise ValueError(f"{leaf_name}: repaired weights changed")
            if row["exact_obstruction"] != "False":
                raise ValueError(f"{leaf_name}: exact obstruction survived")
            if expected_action is not None and row["action"] != expected_action:
                raise ValueError(f"{leaf_name}: replacement action changed")
            basis_counts[basis] += 1
            if proved:
                exact_ids.add(row["outcome_id"])

    exact_rows = read_rows(exact_subgraph)
    if len(exact_rows) != EXPECTED_EXACT_EDGES:
        raise ValueError(f"exact-target frontier census changed: {len(exact_rows)}")
    if {row["outcome_id"] for row in exact_rows} != exact_ids:
        raise ValueError("exact-target frontier is not the proved full-graph subset")
    return {
        "verified": True,
        "states": 9,
        "physical_leaves": len(cases),
        "full_edges": len(rows),
        "exact_target_frontier_edges": len(exact_rows),
        "unproved_target_edges": len(rows) - len(exact_rows),
        "replacement_leaves": sorted(REPLACEMENTS),
        "target_basis_edges": dict(sorted(basis_counts.items())),
    }


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("graph", type=Path)
    parser.add_argument("exact_subgraph", type=Path)
    parser.add_argument(
        "--certificate",
        type=Path,
        default=Path("data/published_18_11_certificate.txt.gz"),
    )
    args = parser.parse_args()
    report = verify(args.graph, args.exact_subgraph, args.certificate)
    for key, value in report.items():
        print(f"{key}: {value}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
