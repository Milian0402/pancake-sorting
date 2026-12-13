#!/usr/bin/env python3
"""Synthesize a macro policy and bounded credits under adversarial outcomes.

At a symbolic state the algorithm chooses one compound macro (an ``action``),
but hidden gap contents can make that macro land in several target states.  All
rows with the same ``source`` and ``action`` are therefore conjunctive outcomes.
Different actions at one source are alternatives.

For a selected policy we require, for every possible outcome ``u -> v``,

    weight + q[u] - q[v] >= 0.

A fixed policy is feasible exactly when its selected outcome graph has no
negative directed cycle.  This solver performs an exact backtracking search
over actions, pruning any partial policy that already contains a negative
cycle, then emits the selected policy and integer credits.

The solver is intended for a small finite boundary-state graph.  Macro replay
and outcome coverage must be established before invoking it.
"""

from __future__ import annotations

import argparse
import csv
import hashlib
import json
from collections import defaultdict
from dataclasses import dataclass
from pathlib import Path

from solve_credit_certificate import Transition, load_nodes, solve


@dataclass(frozen=True)
class Outcome:
    source: str
    action: str
    target: str
    weight: int
    transition_id: str
    macro: str
    evidence: str

    def as_transition(self) -> Transition:
        return Transition(
            self.source,
            self.target,
            self.weight,
            self.transition_id,
            self.macro,
            self.evidence,
        )


def load_outcomes(path: str | Path) -> list[Outcome]:
    outcomes: list[Outcome] = []
    identifiers: set[str] = set()
    with Path(path).open(newline="") as handle:
        for row_number, row in enumerate(csv.DictReader(handle, delimiter="\t"), 2):
            transition_id = row.get("transition_id", "").strip() or f"o{row_number-1}"
            if transition_id in identifiers:
                raise ValueError(f"{path}:{row_number}: duplicate transition id")
            identifiers.add(transition_id)
            source = row["source"].strip()
            action = row["action"].strip()
            target = row["target"].strip()
            if not source or not action or not target:
                raise ValueError(f"{path}:{row_number}: empty source/action/target")
            outcomes.append(
                Outcome(
                    source=source,
                    action=action,
                    target=target,
                    weight=int(row["weight"]),
                    transition_id=transition_id,
                    macro=row.get("macro", ""),
                    evidence=row.get("evidence", ""),
                )
            )
    return outcomes


def group_actions(
    nodes: dict[str, str], outcomes: list[Outcome]
) -> dict[str, dict[str, list[Outcome]]]:
    actions: dict[str, dict[str, list[Outcome]]] = defaultdict(lambda: defaultdict(list))
    for outcome in outcomes:
        if outcome.source not in nodes:
            raise ValueError(f"outcome {outcome.transition_id}: unknown source")
        if outcome.target not in nodes:
            raise ValueError(f"outcome {outcome.transition_id}: unknown target")
        actions[outcome.source][outcome.action].append(outcome)
    missing = sorted(
        node for node, status in nodes.items() if status == "open" and not actions[node]
    )
    if missing:
        raise ValueError("open nodes without actions: " + ", ".join(missing))
    return {source: dict(by_action) for source, by_action in actions.items()}


def policy_digest(
    nodes: dict[str, str], outcomes: list[Outcome], policy: dict[str, str]
) -> str:
    payload = {
        "nodes": sorted(nodes.items()),
        "outcomes": sorted(
            (
                outcome.transition_id,
                outcome.source,
                outcome.action,
                outcome.target,
                outcome.weight,
                outcome.macro,
                outcome.evidence,
            )
            for outcome in outcomes
        ),
        "policy": sorted(policy.items()),
    }
    return hashlib.sha256(
        json.dumps(payload, separators=(",", ":"), sort_keys=True).encode()
    ).hexdigest()


def selected_outcomes(
    actions: dict[str, dict[str, list[Outcome]]], policy: dict[str, str]
) -> list[Outcome]:
    return [
        outcome
        for source, action in policy.items()
        for outcome in actions[source][action]
    ]


def synthesize(
    nodes: dict[str, str],
    outcomes: list[Outcome],
    *,
    max_policies: int | None = None,
) -> tuple[dict[str, str] | None, dict[str, int] | None, int]:
    actions = group_actions(nodes, outcomes)
    open_nodes = [node for node, status in nodes.items() if status == "open"]
    open_nodes.sort(
        key=lambda node: (
            len(actions[node]),
            sum(len(rows) for rows in actions[node].values()),
            node,
        )
    )
    attempted = 0
    policy: dict[str, str] = {}

    def search(index: int) -> tuple[dict[str, str], dict[str, int]] | None:
        nonlocal attempted
        if max_policies is not None and attempted >= max_policies:
            return None
        if index == len(open_nodes):
            attempted += 1
            transitions = [
                outcome.as_transition() for outcome in selected_outcomes(actions, policy)
            ]
            credits, cycle = solve(nodes, transitions)
            if cycle is None and credits is not None:
                return dict(policy), credits
            return None

        source = open_nodes[index]
        choices = sorted(
            actions[source],
            key=lambda action: (
                min(outcome.weight for outcome in actions[source][action]),
                sum(outcome.weight for outcome in actions[source][action]),
                action,
            ),
            reverse=True,
        )
        for action in choices:
            policy[source] = action
            partial = [
                outcome.as_transition() for outcome in selected_outcomes(actions, policy)
            ]
            _, cycle = solve(nodes, partial)
            if cycle is None:
                result = search(index + 1)
                if result is not None:
                    return result
            del policy[source]
        return None

    result = search(0)
    if result is None:
        return None, None, attempted
    selected, credits = result
    return selected, credits, attempted


def write_policy(path: str | Path, policy: dict[str, str], digest: str) -> None:
    with Path(path).open("w", newline="") as handle:
        writer = csv.DictWriter(
            handle,
            fieldnames=["source", "action", "policy_sha256"],
            delimiter="\t",
            lineterminator="\n",
        )
        writer.writeheader()
        for source in sorted(policy):
            writer.writerow(
                {
                    "source": source,
                    "action": policy[source],
                    "policy_sha256": digest,
                }
            )


def write_credits(path: str | Path, credits: dict[str, int], digest: str) -> None:
    with Path(path).open("w", newline="") as handle:
        writer = csv.DictWriter(
            handle,
            fieldnames=["node", "credit", "policy_sha256"],
            delimiter="\t",
            lineterminator="\n",
        )
        writer.writeheader()
        for node in sorted(credits):
            writer.writerow(
                {"node": node, "credit": credits[node], "policy_sha256": digest}
            )


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("nodes")
    parser.add_argument("outcomes")
    parser.add_argument("policy")
    parser.add_argument("credits")
    parser.add_argument("--max-policies", type=int)
    args = parser.parse_args()

    nodes = load_nodes(args.nodes)
    outcomes = load_outcomes(args.outcomes)
    policy, credits, attempted = synthesize(
        nodes, outcomes, max_policies=args.max_policies
    )
    if policy is None or credits is None:
        print(
            json.dumps(
                {
                    "feasible": False,
                    "nodes": len(nodes),
                    "outcomes": len(outcomes),
                    "policies_completed": attempted,
                },
                sort_keys=True,
            )
        )
        return 1
    digest = policy_digest(nodes, outcomes, policy)
    write_policy(args.policy, policy, digest)
    write_credits(args.credits, credits, digest)
    print(
        json.dumps(
            {
                "feasible": True,
                "nodes": len(nodes),
                "outcomes": len(outcomes),
                "selected_actions": len(policy),
                "policies_completed": attempted,
                "maximum_credit": max(credits.values(), default=0),
                "policy_sha256": digest,
            },
            sort_keys=True,
        )
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
