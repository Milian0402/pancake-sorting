#!/usr/bin/env python3
"""Independent verifier for a finite amortized pancake transition graph.

The verifier checks graph coverage, binds the credit file to the exact graph by
SHA-256, and checks every integer inequality

    weight + credit[source] - credit[target] >= 0.

It intentionally does not import the solver.  It also does not trust transition
weights: a complete theorem artifact must first generate them by independent
macro replay and reference that evidence in the transition table.
"""

from __future__ import annotations

import argparse
import csv
import hashlib
import json
from pathlib import Path


def load_nodes(path: str | Path) -> dict[str, str]:
    nodes: dict[str, str] = {}
    with Path(path).open(newline="") as handle:
        for row_number, row in enumerate(csv.DictReader(handle, delimiter="\t"), 2):
            node = row["node"].strip()
            status = row.get("status", "open").strip() or "open"
            if not node or node in nodes:
                raise ValueError(f"{path}:{row_number}: invalid or duplicate node")
            if status not in {"open", "terminal"}:
                raise ValueError(f"{path}:{row_number}: invalid status {status}")
            nodes[node] = status
    return nodes


def load_transitions(path: str | Path) -> list[dict[str, object]]:
    transitions: list[dict[str, object]] = []
    identifiers: set[str] = set()
    with Path(path).open(newline="") as handle:
        for row_number, row in enumerate(csv.DictReader(handle, delimiter="\t"), 2):
            transition_id = row.get("transition_id", "").strip() or f"e{row_number-1}"
            if transition_id in identifiers:
                raise ValueError(f"{path}:{row_number}: duplicate transition id")
            identifiers.add(transition_id)
            transitions.append(
                {
                    "transition_id": transition_id,
                    "source": row["source"].strip(),
                    "target": row["target"].strip(),
                    "weight": int(row["weight"]),
                    "macro": row.get("macro", ""),
                    "evidence": row.get("evidence", ""),
                }
            )
    return transitions


def graph_digest(nodes: dict[str, str], transitions: list[dict[str, object]]) -> str:
    payload = {
        "nodes": sorted(nodes.items()),
        "transitions": sorted(
            (
                transition["transition_id"],
                transition["source"],
                transition["target"],
                transition["weight"],
                transition["macro"],
                transition["evidence"],
            )
            for transition in transitions
        ),
    }
    return hashlib.sha256(
        json.dumps(payload, separators=(",", ":"), sort_keys=True).encode()
    ).hexdigest()


def load_credits(path: str | Path) -> tuple[dict[str, int], set[str]]:
    credits: dict[str, int] = {}
    digests: set[str] = set()
    with Path(path).open(newline="") as handle:
        for row_number, row in enumerate(csv.DictReader(handle, delimiter="\t"), 2):
            node = row["node"].strip()
            if node in credits:
                raise ValueError(f"{path}:{row_number}: duplicate credit for {node}")
            credits[node] = int(row["credit"])
            digests.add(row.get("graph_sha256", "").strip())
    return credits, digests


def verify(
    nodes: dict[str, str],
    transitions: list[dict[str, object]],
    credits: dict[str, int],
    digests: set[str],
    *,
    require_evidence: bool,
) -> dict[str, object]:
    if set(credits) != set(nodes):
        missing = sorted(set(nodes) - set(credits))
        extra = sorted(set(credits) - set(nodes))
        raise ValueError(f"credit-node mismatch: missing={missing}, extra={extra}")

    digest = graph_digest(nodes, transitions)
    if digests != {digest}:
        raise ValueError(
            f"credit graph digest mismatch: expected {digest}, found {sorted(digests)}"
        )

    outgoing = {node: 0 for node in nodes}
    minimum_slack: int | None = None
    for transition in transitions:
        source = str(transition["source"])
        target = str(transition["target"])
        if source not in nodes or target not in nodes:
            raise ValueError(
                f"transition {transition['transition_id']} references an unknown node"
            )
        if require_evidence and not str(transition["evidence"]).strip():
            raise ValueError(
                f"transition {transition['transition_id']} has no replay evidence"
            )
        outgoing[source] += 1
        slack = int(transition["weight"]) + credits[source] - credits[target]
        if slack < 0:
            raise ValueError(
                f"transition {transition['transition_id']} violates its credit inequality "
                f"by {-slack}"
            )
        minimum_slack = slack if minimum_slack is None else min(minimum_slack, slack)

    uncovered = sorted(
        node for node, status in nodes.items() if status == "open" and outgoing[node] == 0
    )
    if uncovered:
        raise ValueError("uncovered open nodes: " + ", ".join(uncovered))

    return {
        "nodes": len(nodes),
        "transitions": len(transitions),
        "maximum_credit": max(credits.values(), default=0),
        "minimum_slack": minimum_slack,
        "graph_sha256": digest,
    }


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("nodes")
    parser.add_argument("transitions")
    parser.add_argument("credits")
    parser.add_argument("--require-evidence", action="store_true")
    args = parser.parse_args()

    nodes = load_nodes(args.nodes)
    transitions = load_transitions(args.transitions)
    credits, digests = load_credits(args.credits)
    result = verify(
        nodes,
        transitions,
        credits,
        digests,
        require_evidence=args.require_evidence,
    )
    print(json.dumps(result, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
