#!/usr/bin/env python3
"""Compile the complete nine-root-case ratio quotient.

The source mode of a published leaf is its Gates-Papadimitriou root section.
Visible final-state evidence gives an exact target root case.  When the archive
does not expose enough of the next top run, the graph includes every root case
compatible with the top shape.  This is the smallest sound quotient that keeps
the nine root cases but no finer attachment state.

The graph is deliberately ordered so an exact visibly proved obstruction is
the ratio analyzer's retained witness, rather than an over-approximation edge.
"""

from __future__ import annotations

import argparse
import csv
import json
from collections import Counter
from dataclasses import asdict, dataclass
from pathlib import Path
from typing import Any

from audit_surplus_successor import classify_successor_case
from compile_published_controller import compile_controller


ROOT_CASES = tuple(str(index) for index in range(1, 10))
EXPECTED_PHYSICAL_LEAVES = 2_295
EXPECTED_EDGES = 18_264
EXPECTED_TIGHT_EDGES = 4_486
EXPECTED_BASIS_EDGE_COUNTS = {
    "block_top_overapprox": 162,
    "hidden_top_overapprox": 17_775,
    "singleton_top_overapprox": 51,
    "visible_exact": 276,
}
EXPECTED_BASIS_LEAF_COUNTS = {
    "block_top_overapprox": 27,
    "hidden_top_overapprox": 1_975,
    "singleton_top_overapprox": 17,
    "visible_exact": 276,
}
EXPECTED_EXACT_OBSTRUCTIONS = ("3-3a-o", "3-3h-j")


@dataclass(frozen=True, slots=True)
class RootCaseRatioEdge:
    source: str
    target: str
    action: str
    outcome_id: str
    leaf_name: str
    initial_state: str
    final_state: str
    target_basis: str
    target_entailment_proved: bool
    exact_obstruction: bool
    delta_blocks: int
    delta_singletons: int
    flips: int
    published_surplus: int
    exposure: int


def published_surplus(leaf: dict[str, Any]) -> int:
    return -(
        24 * int(leaf["delta_blocks"])
        + 18 * int(leaf["delta_singletons"])
        + 11 * int(leaf["flips"])
    )


def exposure(leaf: dict[str, Any]) -> int:
    return -int(leaf["delta_singletons"]) - 5 * int(leaf["delta_blocks"])


def possible_target_cases(final_state: str) -> tuple[tuple[str, ...], str, bool]:
    objects = tuple(final_state.replace("|", " ").split())
    visible = tuple(sorted(classify_successor_case(objects)))
    if len(visible) > 1:
        raise ValueError(f"ambiguous visible target evidence: {visible}")
    if visible:
        return visible, "visible_exact", True
    top = objects[0]
    if top == "_":
        return ROOT_CASES, "hidden_top_overapprox", False
    if "~" in top or "*" in top:
        return ROOT_CASES[3:], "block_top_overapprox", False
    return ROOT_CASES[:3], "singleton_top_overapprox", False


def compile_root_case_graph(bundle: dict[str, Any]) -> tuple[RootCaseRatioEdge, ...]:
    rows: list[RootCaseRatioEdge] = []
    physical_leaves = 0
    for leaf in bundle["leaves"]:
        if leaf["kind"] == "induction":
            continue
        if leaf["kind"] != "physical":
            raise ValueError(f"unknown leaf kind at {leaf['node_id']}")
        physical_leaves += 1
        targets, basis, proved = possible_target_cases(leaf["final_state"])
        surplus = published_surplus(leaf)
        edge_exposure = exposure(leaf)
        for target_case in targets:
            exact_obstruction = (
                proved
                and target_case == leaf["section"]
                and surplus == 0
                and edge_exposure > 0
            )
            rows.append(
                RootCaseRatioEdge(
                    source=f"case-{leaf['section']}",
                    target=f"case-{target_case}",
                    action=f"published-leaf:{leaf['node_id']}",
                    outcome_id=f"{leaf['node_id']}->case-{target_case}",
                    leaf_name=leaf["name"],
                    initial_state=leaf["initial_state"],
                    final_state=leaf["final_state"],
                    target_basis=basis,
                    target_entailment_proved=proved,
                    exact_obstruction=exact_obstruction,
                    delta_blocks=int(leaf["delta_blocks"]),
                    delta_singletons=int(leaf["delta_singletons"]),
                    flips=int(leaf["flips"]),
                    published_surplus=surplus,
                    exposure=edge_exposure,
                )
            )
    if physical_leaves != EXPECTED_PHYSICAL_LEAVES:
        raise ValueError(f"physical leaf census changed: {physical_leaves}")
    result = tuple(
        sorted(
            rows,
            key=lambda row: (
                row.exact_obstruction,
                row.target_entailment_proved,
                row.outcome_id,
            ),
        )
    )
    verify_rows(result)
    return result


def verify_rows(rows: tuple[RootCaseRatioEdge, ...]) -> None:
    if len(rows) != EXPECTED_EDGES:
        raise ValueError(f"root-case edge census changed: {len(rows)}")
    if len({row.outcome_id for row in rows}) != len(rows):
        raise ValueError("duplicate root-case outcome IDs")
    vertices = {row.source for row in rows} | {row.target for row in rows}
    if vertices != {f"case-{case}" for case in ROOT_CASES}:
        raise ValueError(f"root-case vertex set changed: {sorted(vertices)}")
    if any(row.published_surplus < 0 for row in rows):
        raise ValueError("root-case graph violates the published baseline")
    basis_edges = Counter(row.target_basis for row in rows)
    if dict(sorted(basis_edges.items())) != EXPECTED_BASIS_EDGE_COUNTS:
        raise ValueError(f"target-basis edge census changed: {dict(basis_edges)}")
    basis_leaves = Counter()
    seen: set[str] = set()
    for row in rows:
        if row.leaf_name not in seen:
            seen.add(row.leaf_name)
            basis_leaves[row.target_basis] += 1
    if dict(sorted(basis_leaves.items())) != EXPECTED_BASIS_LEAF_COUNTS:
        raise ValueError(f"target-basis leaf census changed: {dict(basis_leaves)}")
    tight = [row for row in rows if row.published_surplus == 0]
    if len(tight) != EXPECTED_TIGHT_EDGES:
        raise ValueError(f"tight root-case edge census changed: {len(tight)}")
    exact_obstructions = tuple(
        row.leaf_name for row in rows if row.exact_obstruction
    )
    if exact_obstructions != EXPECTED_EXACT_OBSTRUCTIONS:
        raise ValueError(f"exact obstruction census changed: {exact_obstructions}")
    if not rows[-1].exact_obstruction:
        raise ValueError("ratio witness ordering lost the exact obstruction")


def summarize(rows: tuple[RootCaseRatioEdge, ...]) -> dict[str, Any]:
    basis_edges = Counter(row.target_basis for row in rows)
    exact_obstructions = [
        {
            "leaf": row.leaf_name,
            "mode": row.source,
            "published_surplus": row.published_surplus,
            "exposure": row.exposure,
        }
        for row in rows
        if row.exact_obstruction
    ]
    return {
        "status": "nine-root-case quotient rejected by exact P2 self-loop",
        "states": 9,
        "physical_leaves": EXPECTED_PHYSICAL_LEAVES,
        "edges": len(rows),
        "tight_edges": sum(row.published_surplus == 0 for row in rows),
        "target_basis_edges": dict(sorted(basis_edges.items())),
        "exact_visible_target_edges": sum(
            row.target_entailment_proved for row in rows
        ),
        "exact_zero_surplus_positive_exposure_self_loops": exact_obstructions,
        "proof_boundary": (
            "root-case state alone is too coarse; attachment state or a "
            "replacement action is required"
        ),
    }


def write_tsv(rows: tuple[RootCaseRatioEdge, ...], path: Path) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("w", encoding="utf-8", newline="") as handle:
        writer = csv.DictWriter(
            handle,
            fieldnames=list(RootCaseRatioEdge.__annotations__),
            delimiter="\t",
            lineterminator="\n",
        )
        writer.writeheader()
        writer.writerows(asdict(row) for row in rows)


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument(
        "certificate",
        type=Path,
        nargs="?",
        default=Path("data/published_18_11_certificate.txt.gz"),
    )
    parser.add_argument("--graph-out", type=Path)
    parser.add_argument("--summary-out", type=Path)
    args = parser.parse_args()
    rows = compile_root_case_graph(compile_controller(args.certificate))
    rendered = json.dumps(summarize(rows), indent=2, sort_keys=True) + "\n"
    print(rendered, end="")
    if args.graph_out is not None:
        write_tsv(rows, args.graph_out)
    if args.summary_out is not None:
        args.summary_out.parent.mkdir(parents=True, exist_ok=True)
        args.summary_out.write_text(rendered, encoding="utf-8")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
