#!/usr/bin/env python3
"""Falsification-oriented analysis of a bounded compound-transition corpus.

The input transition rows have already been replayed by
``verify_compound_transitions.py``.  A target that has a direct paying
certificate is collapsed to ``RESET`` and its verified slack is added to the
incoming transition.  ``RESET`` means the global case classifier starts again
at zero flip cost.

The report answers two precise, bounded questions:

* which hard states can reach a directly paying leaf using the supplied macros;
* whether the supplied macros could support bounded credits when classification
  can re-enter any hard state.

It does not infer that deeper macros or block-interior cuts are impossible.
"""

from __future__ import annotations

import argparse
import csv
import json
from collections import Counter, defaultdict, deque
from pathlib import Path


RESET = "RESET"


def load_status(path: str | Path) -> tuple[set[str], dict[str, int]]:
    hard: set[str] = set()
    paying_slack: dict[str, int] = {}
    with Path(path).open(newline="") as handle:
        for row in csv.DictReader(handle, delimiter="\t"):
            if row["verified_status"] == "pass":
                paying_slack[row["id"]] = int(row["slack"])
            else:
                hard.add(row["id"])
    return hard, paying_slack


def load_edges(
    path: str | Path, hard: set[str], paying_slack: dict[str, int]
) -> list[dict[str, object]]:
    edges: list[dict[str, object]] = []
    with Path(path).open(newline="") as handle:
        for row in csv.DictReader(handle, delimiter="\t"):
            target = row["target"]
            weight = int(row["weight"])
            if target not in hard:
                if target not in paying_slack:
                    raise ValueError(f"target {target} is neither hard nor paying")
                weight += paying_slack[target]
                target = RESET
            edges.append(
                {
                    "transition_id": row["transition_id"],
                    "source": row["source"],
                    "target": target,
                    "weight": weight,
                    "macro": row["macro"],
                    "evidence": row["evidence"],
                }
            )
    return edges


def reverse_reachable(hard: set[str], edges: list[dict[str, object]]) -> set[str]:
    reverse: dict[str, list[str]] = defaultdict(list)
    for edge in edges:
        reverse[str(edge["target"])].append(str(edge["source"]))
    reached = {RESET}
    queue = deque([RESET])
    while queue:
        target = queue.popleft()
        for source in reverse[target]:
            if source not in reached:
                reached.add(source)
                queue.append(source)
    return reached & hard


def strongly_connected_components(
    nodes: set[str], edges: list[dict[str, object]]
) -> list[list[str]]:
    adjacency: dict[str, list[str]] = defaultdict(list)
    for edge in edges:
        source = str(edge["source"])
        target = str(edge["target"])
        if source in nodes and target in nodes:
            adjacency[source].append(target)

    index = 0
    indices: dict[str, int] = {}
    lowlink: dict[str, int] = {}
    stack: list[str] = []
    on_stack: set[str] = set()
    components: list[list[str]] = []

    def visit(node: str) -> None:
        nonlocal index
        indices[node] = lowlink[node] = index
        index += 1
        stack.append(node)
        on_stack.add(node)
        for target in adjacency[node]:
            if target not in indices:
                visit(target)
                lowlink[node] = min(lowlink[node], lowlink[target])
            elif target in on_stack:
                lowlink[node] = min(lowlink[node], indices[target])
        if lowlink[node] == indices[node]:
            component = []
            while True:
                member = stack.pop()
                on_stack.remove(member)
                component.append(member)
                if member == node:
                    break
            components.append(sorted(component))

    for node in sorted(nodes):
        if node not in indices:
            visit(node)
    return sorted(components, key=lambda component: (len(component), component))


def analyze(
    hard: set[str], paying_slack: dict[str, int], edges: list[dict[str, object]]
) -> dict[str, object]:
    sources = {str(edge["source"]) for edge in edges}
    missing_sources = sorted(hard - sources)
    reached = reverse_reachable(hard, edges)
    trapped = hard - reached
    trapped_edges = [
        edge
        for edge in edges
        if edge["source"] in trapped and edge["target"] in trapped
    ]
    all_negative = all(int(edge["weight"]) < 0 for edge in edges)
    trapped_all_negative = all(int(edge["weight"]) < 0 for edge in trapped_edges)

    # In a finite trapped subgraph, choosing one supplied outgoing edge per
    # state necessarily produces a directed cycle.  If every supplied edge is
    # negative, that policy cycle is negative and bounded credits cannot exist.
    bounded_policy_no_go = bool(trapped) and not missing_sources and trapped_all_negative

    reset_edges = [edge for edge in edges if edge["target"] == RESET]
    report = {
        "hard_states": len(hard),
        "paying_targets": len(paying_slack),
        "verified_transitions": len(edges),
        "sources_covered": len(sources & hard),
        "missing_sources": missing_sources,
        "states_reaching_paying_leaf": len(reached),
        "states_not_reaching_paying_leaf": len(trapped),
        "trapped_states": sorted(trapped),
        "transition_weight_counts": {
            str(weight): count
            for weight, count in sorted(
                Counter(int(edge["weight"]) for edge in edges).items()
            )
        },
        "all_supplied_weights_negative": all_negative,
        "direct_to_reset_sources": len(
            {str(edge["source"]) for edge in reset_edges}
        ),
        "direct_to_reset_weight_range": (
            [
                min(int(edge["weight"]) for edge in reset_edges),
                max(int(edge["weight"]) for edge in reset_edges),
            ]
            if reset_edges
            else None
        ),
        "trapped_scc_sizes": sorted(
            (len(component) for component in strongly_connected_components(trapped, edges)),
            reverse=True,
        ),
        "bounded_policy_no_go_for_supplied_corpus": bounded_policy_no_go,
        "interpretation": (
            "Within this bounded whole-token macro corpus, every trapped policy "
            "cycle is negative. A proof needs a macro outside the corpus, most "
            "plausibly a block-interior or parameterized chain move."
            if bounded_policy_no_go
            else "The supplied corpus is not sufficient to infer a policy obstruction."
        ),
    }
    return report


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("verified_case_status")
    parser.add_argument("verified_transitions")
    parser.add_argument("report")
    parser.add_argument("--expect-hard", type=int)
    parser.add_argument("--expect-transitions", type=int)
    args = parser.parse_args()

    hard, paying_slack = load_status(args.verified_case_status)
    edges = load_edges(args.verified_transitions, hard, paying_slack)
    report = analyze(hard, paying_slack, edges)
    if args.expect_hard is not None and report["hard_states"] != args.expect_hard:
        raise SystemExit(
            f"expected {args.expect_hard} hard states, found {report['hard_states']}"
        )
    if (
        args.expect_transitions is not None
        and report["verified_transitions"] != args.expect_transitions
    ):
        raise SystemExit(
            f"expected {args.expect_transitions} transitions, "
            f"found {report['verified_transitions']}"
        )
    Path(args.report).write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
