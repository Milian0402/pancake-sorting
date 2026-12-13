#!/usr/bin/env python3
"""Independently verify a near-record facet ratio proof or obstruction.

This checker intentionally does not import the ratio analyzer, Bellman-Ford,
or its graph model. It reads the signed-delta TSV and checks the emitted proof
object directly with exact rational arithmetic.
"""
from __future__ import annotations

import argparse
import csv
import json
import math
from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path
from typing import Any


@dataclass(frozen=True, slots=True)
class Edge:
    index: int
    source: str
    target: str
    delta_blocks: int
    delta_singletons: int
    flips: int

    @property
    def published_surplus(self) -> int:
        return -(
            24 * self.delta_blocks
            + 18 * self.delta_singletons
            + 11 * self.flips
        )

    @property
    def exposure(self) -> int:
        return -self.delta_singletons - 5 * self.delta_blocks


def read_graph(path: Path) -> tuple[set[str], list[Edge]]:
    states: set[str] = set()
    edges: list[Edge] = []
    with path.open(newline="") as handle:
        reader = csv.DictReader(handle, delimiter="\t")
        required = {
            "source",
            "target",
            "delta_blocks",
            "delta_singletons",
            "flips",
        }
        if reader.fieldnames is None or not required.issubset(reader.fieldnames):
            raise ValueError(f"unexpected ratio graph header: {reader.fieldnames}")
        for line_number, row in enumerate(reader, 2):
            source = row["source"]
            target = row["target"]
            if not source or not target:
                raise ValueError(f"line {line_number}: missing source or target")
            flips = int(row["flips"])
            if flips < 0:
                raise ValueError(f"line {line_number}: negative flip count")
            states.update((source, target))
            edges.append(
                Edge(
                    len(edges),
                    source,
                    target,
                    int(row["delta_blocks"]),
                    int(row["delta_singletons"]),
                    flips,
                )
            )
    if not edges:
        raise ValueError("ratio graph has no edges")
    return states, edges


def _credits(raw: Any, states: set[str], label: str) -> dict[str, Fraction]:
    if not isinstance(raw, dict) or set(raw) != states:
        raise ValueError(f"{label} does not cover every graph state")
    values = {state: Fraction(value) for state, value in raw.items()}
    if min(values.values(), default=Fraction(0)) < 0:
        raise ValueError(f"{label} must be nonnegative")
    return values


def _check_inequalities(
    edges: list[Edge],
    credits: dict[str, Fraction],
    weight,
    label: str,
) -> None:
    for edge in edges:
        reduced = (
            Fraction(weight(edge))
            + credits[edge.source]
            - credits[edge.target]
        )
        if reduced < 0:
            raise ValueError(
                f"{label} fails on edge {edge.index} "
                f"{edge.source}->{edge.target}: {reduced}"
            )


def _cycle(
    raw: Any, edges_by_id: dict[int, Edge], label: str
) -> tuple[list[Edge], int, int]:
    if not isinstance(raw, dict) or not isinstance(raw.get("edges"), list):
        raise ValueError(f"{label} has no edge witness")
    try:
        edges = [edges_by_id[int(index)] for index in raw["edges"]]
    except (KeyError, TypeError, ValueError) as error:
        raise ValueError(f"{label} references an unknown edge") from error
    if not edges:
        raise ValueError(f"{label} is empty")
    for index, edge in enumerate(edges):
        following = edges[(index + 1) % len(edges)]
        if edge.target != following.source:
            raise ValueError(f"{label} is not a directed cycle")
    states = [edge.source for edge in edges] + [edges[-1].target]
    if raw.get("states") != states:
        raise ValueError(f"{label} state witness does not match its edges")
    published_surplus = sum(edge.published_surplus for edge in edges)
    exposure = sum(edge.exposure for edge in edges)
    if raw.get("published_surplus") != published_surplus:
        raise ValueError(f"{label} published surplus is inconsistent")
    if raw.get("exposure") != exposure:
        raise ValueError(f"{label} exposure is inconsistent")
    return edges, published_surplus, exposure


def _report_payload(path: Path) -> dict[str, Any]:
    report = json.loads(path.read_text())
    payload = report.get("ratio_graph", report)
    if not isinstance(payload, dict):
        raise ValueError("ratio report is not an object")
    return payload


def verify(graph_path: Path, report_path: Path) -> dict[str, Any]:
    states, edges = read_graph(graph_path)
    edges_by_id = {edge.index: edge for edge in edges}
    report = _report_payload(report_path)
    if report.get("states") != len(states) or report.get("edges") != len(edges):
        raise ValueError("ratio report dimensions do not match the graph")

    if report.get("baseline_feasible") is False:
        _, published_surplus, _ = _cycle(
            report.get("negative_published_surplus_cycle"),
            edges_by_id,
            "negative published-surplus obstruction",
        )
        if published_surplus >= 0:
            raise ValueError("claimed negative published-surplus cycle is not negative")
        return {
            "status": "negative published-surplus obstruction verified",
            "states": len(states),
            "edges": len(edges),
            "proof_verified": False,
            "obstruction_verified": True,
        }

    if report.get("baseline_feasible") is not True:
        raise ValueError("ratio report omits the baseline gate")
    if report.get("zero_surplus_gate") is False:
        _, published_surplus, exposure = _cycle(
            report.get("zero_surplus_positive_exposure_cycle"),
            edges_by_id,
            "zero-surplus obstruction",
        )
        if published_surplus != 0 or exposure <= 0:
            raise ValueError("claimed zero-surplus obstruction has the wrong vector")
        return {
            "status": "zero-surplus positive-exposure obstruction verified",
            "states": len(states),
            "edges": len(edges),
            "proof_verified": False,
            "obstruction_verified": True,
        }
    if report.get("zero_surplus_gate") is not True:
        raise ValueError("ratio report omits the zero-surplus gate")

    certificate = report.get("certificate")
    if not isinstance(certificate, dict):
        raise ValueError("ratio report has no certificate")
    baseline_credit = _credits(
        certificate.get("baseline_credit"), states, "baseline credit"
    )
    _check_inequalities(
        edges,
        baseline_credit,
        lambda edge: edge.published_surplus,
        "baseline credit",
    )

    tight_ids = [
        edge.index
        for edge in edges
        if Fraction(edge.published_surplus)
        + baseline_credit[edge.source]
        - baseline_credit[edge.target]
        == 0
    ]
    if certificate.get("zero_surplus_edge_ids") != tight_ids:
        raise ValueError("zero-surplus edge set does not match baseline credit")
    tight_edges = [edges_by_id[index] for index in tight_ids]
    zero_credit = _credits(
        certificate.get("zero_surplus_exposure_credit"),
        states,
        "zero-surplus exposure credit",
    )
    _check_inequalities(
        tight_edges,
        zero_credit,
        lambda edge: -edge.exposure,
        "zero-surplus exposure credit",
    )

    ratio = Fraction(report.get("maximum_positive_cycle_ratio"))
    if ratio < 0:
        raise ValueError("maximum positive cycle ratio must be nonnegative")
    ratio_credit = _credits(
        certificate.get("ratio_credit"), states, "ratio credit"
    )
    _check_inequalities(
        edges,
        ratio_credit,
        lambda edge: ratio * edge.published_surplus - edge.exposure,
        "ratio credit",
    )

    witnesses = report.get("separating_cycles")
    if not isinstance(witnesses, list):
        raise ValueError("ratio report omits separating cycles")
    witness_ratios: list[Fraction] = []
    for index, raw in enumerate(witnesses):
        _, published_surplus, exposure = _cycle(
            raw, edges_by_id, f"separating cycle {index}"
        )
        if published_surplus <= 0 or exposure <= 0:
            raise ValueError("separating cycle is outside the positive-ratio domain")
        witness_ratio = Fraction(exposure, published_surplus)
        if raw.get("ratio") != str(witness_ratio):
            raise ValueError("separating cycle ratio is inconsistent")
        witness_ratios.append(witness_ratio)
    if any(
        before >= after
        for before, after in zip(witness_ratios, witness_ratios[1:])
    ):
        raise ValueError("separating cycle ratios are not strictly increasing")
    if ratio > 0 and (not witness_ratios or witness_ratios[-1] != ratio):
        raise ValueError("no cycle witnesses the claimed maximum ratio")
    if ratio == 0 and witness_ratios:
        raise ValueError("zero maximum ratio must not have positive witnesses")

    stable_from = int(report.get("stable_regime_from"))
    if stable_from < 1:
        raise ValueError("stable regime must start at a positive integer")
    minimum_m = max(stable_from, math.ceil(ratio))
    if report.get("minimum_stable_integer_m") != minimum_m:
        raise ValueError("minimum stable integer m is inconsistent")
    expected_coefficient = str(Fraction(18 * minimum_m - 1, 11 * minimum_m))
    if report.get("coefficient_at_minimum_stable_m") != expected_coefficient:
        raise ValueError("reported coefficient is inconsistent")

    termination = report.get("termination")
    if not isinstance(termination, dict):
        raise ValueError("ratio report omits termination")
    if termination.get("zero_flip_acyclic") is False:
        cycle_edges, _, _ = _cycle(
            termination.get("cycle"), edges_by_id, "zero-flip cycle"
        )
        if any(edge.flips != 0 for edge in cycle_edges):
            raise ValueError("termination obstruction contains a physical flip")
        if report.get("proof_ready") is not False:
            raise ValueError("termination failure cannot be proof-ready")
        return {
            "status": "zero-flip termination obstruction verified",
            "states": len(states),
            "edges": len(edges),
            "ratio": str(ratio),
            "proof_verified": False,
            "obstruction_verified": True,
        }
    if termination.get("zero_flip_acyclic") is not True:
        raise ValueError("termination gate has no verdict")
    raw_rank = termination.get("rank")
    if not isinstance(raw_rank, dict) or set(raw_rank) != states:
        raise ValueError("termination rank does not cover every state")
    rank = {state: int(value) for state, value in raw_rank.items()}
    for edge in edges:
        if edge.flips == 0 and rank[edge.source] <= rank[edge.target]:
            raise ValueError(f"termination rank fails on edge {edge.index}")
    if termination.get("cycle") is not None:
        raise ValueError("acyclic zero-flip graph must not include a cycle")
    if report.get("proof_ready") is not True:
        raise ValueError("complete certificates must be marked proof-ready")

    return {
        "status": "near-record ratio proof verified",
        "states": len(states),
        "edges": len(edges),
        "ratio": str(ratio),
        "minimum_stable_integer_m": minimum_m,
        "coefficient": expected_coefficient,
        "proof_verified": True,
        "obstruction_verified": False,
    }


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("graph", type=Path)
    parser.add_argument("report", type=Path)
    args = parser.parse_args()
    result = verify(args.graph, args.report)
    print(json.dumps(result, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
