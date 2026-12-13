#!/usr/bin/env python3
"""Solve the bounded-credit inequalities for a finite compound-case graph.

For every directed transition ``u -> v`` with verified amortized weight ``w``
we need integer credits ``q`` satisfying

    w + q[u] - q[v] >= 0,

or equivalently ``q[v] <= q[u] + w``.  This is a system of difference
constraints.  It is feasible exactly when the transition graph has no negative
weight directed cycle.  Bellman-Ford therefore produces either:

* an integer credit certificate, or
* an explicit negative-cycle obstruction.

This tool does not validate pancake macros.  ``verify_credit_certificate.py``
checks the graph and the resulting inequalities independently; macro replay is
a separate mandatory layer.
"""

from __future__ import annotations

import argparse
import csv
import hashlib
import json
from dataclasses import dataclass
from pathlib import Path
from typing import Iterable


@dataclass(frozen=True)
class Transition:
    source: str
    target: str
    weight: int
    transition_id: str
    macro: str
    evidence: str


def load_nodes(path: str | Path) -> dict[str, str]:
    nodes: dict[str, str] = {}
    with Path(path).open(newline="") as handle:
        for row_number, row in enumerate(csv.DictReader(handle, delimiter="\t"), 2):
            node = row["node"].strip()
            status = row.get("status", "open").strip() or "open"
            if not node:
                raise ValueError(f"{path}:{row_number}: empty node")
            if node in nodes:
                raise ValueError(f"{path}:{row_number}: duplicate node {node}")
            if status not in {"open", "terminal"}:
                raise ValueError(
                    f"{path}:{row_number}: status must be open or terminal"
                )
            nodes[node] = status
    if not nodes:
        raise ValueError(f"{path}: no nodes")
    return nodes


def load_transitions(path: str | Path) -> list[Transition]:
    transitions: list[Transition] = []
    seen: set[str] = set()
    with Path(path).open(newline="") as handle:
        for row_number, row in enumerate(csv.DictReader(handle, delimiter="\t"), 2):
            source = row["source"].strip()
            target = row["target"].strip()
            transition_id = row.get("transition_id", "").strip() or f"e{row_number-1}"
            if transition_id in seen:
                raise ValueError(
                    f"{path}:{row_number}: duplicate transition id {transition_id}"
                )
            seen.add(transition_id)
            try:
                weight = int(row["weight"])
            except Exception as error:
                raise ValueError(
                    f"{path}:{row_number}: invalid integer weight"
                ) from error
            transitions.append(
                Transition(
                    source=source,
                    target=target,
                    weight=weight,
                    transition_id=transition_id,
                    macro=row.get("macro", ""),
                    evidence=row.get("evidence", ""),
                )
            )
    return transitions


def validate_graph(
    nodes: dict[str, str], transitions: Iterable[Transition], *, require_coverage: bool
) -> None:
    outgoing = {node: 0 for node in nodes}
    for transition in transitions:
        if transition.source not in nodes:
            raise ValueError(
                f"transition {transition.transition_id}: unknown source {transition.source}"
            )
        if transition.target not in nodes:
            raise ValueError(
                f"transition {transition.transition_id}: unknown target {transition.target}"
            )
        outgoing[transition.source] += 1
    if require_coverage:
        missing = sorted(
            node
            for node, status in nodes.items()
            if status == "open" and outgoing[node] == 0
        )
        if missing:
            raise ValueError(
                "open nodes without an outgoing verified transition: "
                + ", ".join(missing)
            )


def graph_digest(nodes: dict[str, str], transitions: Iterable[Transition]) -> str:
    payload = {
        "nodes": sorted(nodes.items()),
        "transitions": sorted(
            (
                transition.transition_id,
                transition.source,
                transition.target,
                transition.weight,
                transition.macro,
                transition.evidence,
            )
            for transition in transitions
        ),
    }
    return hashlib.sha256(
        json.dumps(payload, separators=(",", ":"), sort_keys=True).encode()
    ).hexdigest()


def solve(
    nodes: dict[str, str], transitions: list[Transition]
) -> tuple[dict[str, int] | None, list[Transition] | None]:
    ordered_nodes = sorted(nodes)
    distance = {node: 0 for node in ordered_nodes}
    predecessor: dict[str, Transition] = {}
    updated: str | None = None

    for _ in range(len(ordered_nodes)):
        updated = None
        for transition in transitions:
            candidate = distance[transition.source] + transition.weight
            if candidate < distance[transition.target]:
                distance[transition.target] = candidate
                predecessor[transition.target] = transition
                updated = transition.target
        if updated is None:
            minimum = min(distance.values())
            credits = {node: distance[node] - minimum for node in ordered_nodes}
            return credits, None

    assert updated is not None
    cycle_node = updated
    for _ in range(len(ordered_nodes)):
        transition = predecessor.get(cycle_node)
        if transition is None:
            raise RuntimeError("negative-cycle recovery lost its predecessor chain")
        cycle_node = transition.source

    backwards: list[Transition] = []
    current = cycle_node
    while True:
        transition = predecessor.get(current)
        if transition is None:
            raise RuntimeError("negative-cycle recovery reached a node without predecessor")
        backwards.append(transition)
        current = transition.source
        if current == cycle_node:
            break
        if len(backwards) > len(ordered_nodes) + 1:
            raise RuntimeError("negative-cycle recovery did not close")

    cycle = list(reversed(backwards))
    for left, right in zip(cycle, cycle[1:] + cycle[:1]):
        if left.target != right.source:
            raise RuntimeError("recovered cycle is not directed")
    if sum(transition.weight for transition in cycle) >= 0:
        raise RuntimeError("recovered cycle is not negative")
    return None, cycle


def write_credits(
    path: str | Path,
    nodes: dict[str, str],
    credits: dict[str, int],
    digest: str,
) -> None:
    with Path(path).open("w", newline="") as handle:
        writer = csv.DictWriter(
            handle,
            fieldnames=["node", "status", "credit", "graph_sha256"],
            delimiter="\t",
            lineterminator="\n",
        )
        writer.writeheader()
        for node in sorted(nodes):
            writer.writerow(
                {
                    "node": node,
                    "status": nodes[node],
                    "credit": credits[node],
                    "graph_sha256": digest,
                }
            )


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("nodes")
    parser.add_argument("transitions")
    parser.add_argument("credits")
    parser.add_argument("--negative-cycle")
    parser.add_argument("--allow-uncovered", action="store_true")
    args = parser.parse_args()

    nodes = load_nodes(args.nodes)
    transitions = load_transitions(args.transitions)
    validate_graph(nodes, transitions, require_coverage=not args.allow_uncovered)
    digest = graph_digest(nodes, transitions)
    credits, cycle = solve(nodes, transitions)

    if credits is not None:
        write_credits(args.credits, nodes, credits, digest)
        print(
            json.dumps(
                {
                    "feasible": True,
                    "nodes": len(nodes),
                    "transitions": len(transitions),
                    "max_credit": max(credits.values()),
                    "graph_sha256": digest,
                },
                sort_keys=True,
            )
        )
        return 0

    assert cycle is not None
    report = {
        "feasible": False,
        "graph_sha256": digest,
        "cycle_weight": sum(transition.weight for transition in cycle),
        "cycle": [
            {
                "transition_id": transition.transition_id,
                "source": transition.source,
                "target": transition.target,
                "weight": transition.weight,
                "macro": transition.macro,
                "evidence": transition.evidence,
            }
            for transition in cycle
        ],
    }
    if args.negative_cycle:
        Path(args.negative_cycle).write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report, sort_keys=True))
    return 1


if __name__ == "__main__":
    raise SystemExit(main())
