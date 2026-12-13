#!/usr/bin/env python3
"""Independent verifier for an action policy and bounded-credit certificate."""

from __future__ import annotations

import argparse
import csv
import hashlib
import json
from pathlib import Path


def read_rows(path: str | Path) -> list[dict[str, str]]:
    with Path(path).open(newline="") as handle:
        return list(csv.DictReader(handle, delimiter="\t"))


def digest(nodes, outcomes, policy) -> str:
    payload = {
        "nodes": sorted(nodes.items()),
        "outcomes": sorted(
            (
                row["transition_id"],
                row["source"],
                row["action"],
                row["target"],
                int(row["weight"]),
                row.get("macro", ""),
                row.get("evidence", ""),
            )
            for row in outcomes
        ),
        "policy": sorted(policy.items()),
    }
    return hashlib.sha256(
        json.dumps(payload, separators=(",", ":"), sort_keys=True).encode()
    ).hexdigest()


def verify(nodes_path, outcomes_path, policy_path, credits_path, *, require_evidence):
    node_rows = read_rows(nodes_path)
    nodes = {row["node"]: row.get("status", "open") or "open" for row in node_rows}
    if len(nodes) != len(node_rows):
        raise ValueError("duplicate nodes")
    outcomes = read_rows(outcomes_path)

    policy_rows = read_rows(policy_path)
    policy = {row["source"]: row["action"] for row in policy_rows}
    if len(policy) != len(policy_rows):
        raise ValueError("duplicate policy source")
    expected_sources = {node for node, status in nodes.items() if status == "open"}
    if set(policy) != expected_sources:
        raise ValueError(
            f"policy source mismatch: missing={sorted(expected_sources-set(policy))}, "
            f"extra={sorted(set(policy)-expected_sources)}"
        )

    credit_rows = read_rows(credits_path)
    credits = {row["node"]: int(row["credit"]) for row in credit_rows}
    if len(credits) != len(credit_rows) or set(credits) != set(nodes):
        raise ValueError("credit-node mismatch")

    expected_digest = digest(nodes, outcomes, policy)
    policy_digests = {row.get("policy_sha256", "") for row in policy_rows}
    credit_digests = {row.get("policy_sha256", "") for row in credit_rows}
    if policy_digests != {expected_digest} or credit_digests != {expected_digest}:
        raise ValueError("policy digest mismatch")

    known_actions = {(row["source"], row["action"]) for row in outcomes}
    missing_actions = sorted(
        (source, action)
        for source, action in policy.items()
        if (source, action) not in known_actions
    )
    if missing_actions:
        raise ValueError(f"policy selects unknown actions: {missing_actions}")

    selected = [
        row for row in outcomes if policy.get(row["source"]) == row["action"]
    ]
    minimum_slack = None
    selected_sources = {row["source"] for row in selected}
    if selected_sources != expected_sources:
        raise ValueError("one or more selected actions has no outcomes")
    for row in selected:
        source, target = row["source"], row["target"]
        if source not in nodes or target not in nodes:
            raise ValueError(f"unknown node in {row['transition_id']}")
        if require_evidence and not row.get("evidence", "").strip():
            raise ValueError(f"missing evidence in {row['transition_id']}")
        slack = int(row["weight"]) + credits[source] - credits[target]
        if slack < 0:
            raise ValueError(
                f"credit inequality fails for {row['transition_id']} by {-slack}"
            )
        minimum_slack = slack if minimum_slack is None else min(minimum_slack, slack)

    return {
        "nodes": len(nodes),
        "selected_actions": len(policy),
        "selected_outcomes": len(selected),
        "minimum_slack": minimum_slack,
        "maximum_credit": max(credits.values(), default=0),
        "policy_sha256": expected_digest,
    }


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("nodes")
    parser.add_argument("outcomes")
    parser.add_argument("policy")
    parser.add_argument("credits")
    parser.add_argument("--require-evidence", action="store_true")
    args = parser.parse_args()
    result = verify(
        args.nodes,
        args.outcomes,
        args.policy,
        args.credits,
        require_evidence=args.require_evidence,
    )
    print(json.dumps(result, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
