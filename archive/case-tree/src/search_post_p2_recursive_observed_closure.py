#!/usr/bin/env python3
"""Search finite observation trees followed by exact fixed continuations.

Every internal node chooses one free target endpoint to observe.  The
adversary chooses any sound canonical child.  A policy closes only when every
child recursively reaches either a paying fixed cut word or a spanning target
cycle.  Fixed-word refutations are exact inside the committed-component
language; resource limits always propagate as unknown, never as success.

This is a discovery tool.  Retained trees still need independent replay.
"""
from __future__ import annotations

import argparse
import json
import time
from dataclasses import dataclass
from pathlib import Path
from typing import Any

from search_post_p2_exact_closure import build_groups
from search_post_p2_observed_closure import (
    Case,
    InfeasibleCase,
    case_key,
    case_row,
    expand_at,
    free_endpoints,
    search_case,
    state_to_case,
)

SCALE = 64
OBSERVATION_COST_MICRO = 8


def required_gain(debt: int, observations: int) -> int:
    """Integer gain sufficient for debt plus the conservative micro charge."""
    required_micro = SCALE * debt + OBSERVATION_COST_MICRO * observations
    return (required_micro + SCALE - 1) // SCALE


def terminal(case: Case) -> bool:
    tokens = [token for token in case.tokens if token is not None]
    return case.cycle or (len(tokens) == 1 and not any(t is None for t in case.tokens))


@dataclass(slots=True)
class Budget:
    deadline: float
    node_cap: int
    nodes: int = 0

    def take(self) -> bool:
        if self.nodes >= self.node_cap or time.monotonic() >= self.deadline:
            return False
        self.nodes += 1
        return True

    def seconds_left(self, per_search: float) -> float:
        return max(0.001, min(per_search, self.deadline - time.monotonic()))


class PolicySearch:
    def __init__(
        self,
        *,
        debt: int,
        state_cap: int,
        seconds_per_fixed_search: float,
        total_seconds: float,
        policy_node_cap: int,
    ) -> None:
        self.debt = debt
        self.state_cap = state_cap
        self.seconds_per_fixed_search = seconds_per_fixed_search
        self.budget = Budget(time.monotonic() + total_seconds, policy_node_cap)
        self.fixed_cache: dict[tuple[tuple[Any, ...], int], dict[str, Any]] = {}
        self.policy_cache: dict[
            tuple[tuple[Any, ...], int, int], dict[str, Any]
        ] = {}

    def fixed(self, case: Case, observations: int) -> dict[str, Any]:
        required = required_gain(self.debt, observations)
        key = (case_key(case), required)
        cached = self.fixed_cache.get(key)
        if cached is not None:
            return cached
        if time.monotonic() >= self.budget.deadline:
            return {"status": "resource_limit", "reason": "total time cap"}
        result = search_case(
            case,
            required,
            state_cap=self.state_cap,
            seconds_cap=self.budget.seconds_left(self.seconds_per_fixed_search),
        )
        self.fixed_cache[key] = result
        return result

    def solve(
        self,
        case: Case,
        *,
        observations: int,
        remaining: int,
        forced_endpoint: int | None = None,
    ) -> dict[str, Any]:
        cache_key = (case_key(case), observations, remaining)
        if forced_endpoint is None and cache_key in self.policy_cache:
            return self.policy_cache[cache_key]
        if not self.budget.take():
            return {"status": "resource_limit", "reason": "policy budget"}

        if terminal(case):
            result = {
                "status": "paying",
                "action": "terminal",
                "observations": observations,
                "terminal_credit": self.debt,
            }
            if forced_endpoint is None:
                self.policy_cache[cache_key] = result
            return result

        fixed = self.fixed(case, observations)
        if fixed["status"] == "paying":
            result = {
                "status": "paying",
                "action": "cuts",
                "observations": observations,
                "required_gain": required_gain(self.debt, observations),
                "witness": fixed,
            }
            if forced_endpoint is None:
                self.policy_cache[cache_key] = result
            return result
        if remaining == 0:
            result = {
                "status": fixed["status"],
                "action": "none",
                "observations": observations,
                "fixed": fixed,
            }
            if forced_endpoint is None:
                self.policy_cache[cache_key] = result
            return result

        endpoints = (
            (forced_endpoint,)
            if forced_endpoint is not None
            else tuple(
                endpoint
                for _fanout, endpoint in sorted(
                    (len(expand_at(case, endpoint)), endpoint)
                    for endpoint in free_endpoints(case)
                )
            )
        )
        attempts: list[dict[str, Any]] = []
        any_unknown = fixed["status"] == "resource_limit"
        for endpoint in endpoints:
            children = expand_at(case, endpoint)
            child_rows: list[dict[str, Any]] = []
            endpoint_unknown = False
            endpoint_refuted = False
            for index, child in enumerate(children):
                child_result = self.solve(
                    child,
                    observations=observations + 1,
                    remaining=remaining - 1,
                )
                child_rows.append(
                    {
                        "index": index,
                        "case": case_row(child),
                        "result": child_result,
                    }
                )
                if child_result["status"] == "refuted":
                    endpoint_refuted = True
                    break
                if child_result["status"] == "resource_limit":
                    endpoint_unknown = True
            complete = (
                len(child_rows) == len(children)
                and all(row["result"]["status"] == "paying" for row in child_rows)
            )
            attempt = {
                "endpoint": endpoint,
                "children": len(children),
                "checked_children": len(child_rows),
                "status": (
                    "paying"
                    if complete
                    else "refuted"
                    if endpoint_refuted
                    else "resource_limit"
                ),
                "rows": child_rows,
            }
            attempts.append(attempt)
            if complete:
                result = {
                    "status": "paying",
                    "action": "observe",
                    "observations": observations,
                    "endpoint": endpoint,
                    "children": child_rows,
                }
                if forced_endpoint is None:
                    self.policy_cache[cache_key] = result
                return result
            any_unknown |= endpoint_unknown or not endpoint_refuted

        result = {
            "status": "resource_limit" if any_unknown else "refuted",
            "action": "none",
            "observations": observations,
            "fixed": fixed,
            "attempts": attempts,
        }
        if forced_endpoint is None:
            self.policy_cache[cache_key] = result
        return result


def summarize(result: dict[str, Any]) -> dict[str, int | str]:
    counts = {"observe_nodes": 0, "cut_leaves": 0, "terminal_leaves": 0}
    maximum_observations = 0

    def walk(node: dict[str, Any]) -> None:
        nonlocal maximum_observations
        maximum_observations = max(maximum_observations, int(node.get("observations", 0)))
        action = node.get("action")
        if action == "observe":
            counts["observe_nodes"] += 1
            for row in node["children"]:
                walk(row["result"])
        elif action == "cuts":
            counts["cut_leaves"] += 1
        elif action == "terminal":
            counts["terminal_leaves"] += 1

    walk(result)
    return {
        "status": str(result["status"]),
        **counts,
        "maximum_observations": maximum_observations,
    }


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--leaf", required=True)
    parser.add_argument(
        "--certificate",
        type=Path,
        default=Path("data/published_18_11_certificate.txt.gz"),
    )
    parser.add_argument("--observation-depth", type=int, default=2)
    parser.add_argument("--first-endpoint", type=int)
    parser.add_argument("--state-cap", type=int, default=250_000)
    parser.add_argument("--seconds-per-fixed-search", type=float, default=2.0)
    parser.add_argument("--total-seconds", type=float, default=60.0)
    parser.add_argument("--policy-node-cap", type=int, default=1_000)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    if args.observation_depth < 0:
        raise ValueError("negative observation depth")

    selected = None
    for state, debt, names in build_groups(args.certificate):
        if args.leaf in names:
            selected = state, debt, names
            break
    if selected is None:
        raise ValueError(f"unknown deficient leaf {args.leaf}")
    state, debt, names = selected
    try:
        case = state_to_case(state)
    except InfeasibleCase as error:
        report = {
            "schema": "post-p2-recursive-observation-search-v1",
            "leaf": args.leaf,
            "group_leaves": list(names),
            "status": "infeasible",
            "reason": str(error),
        }
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
        print(json.dumps(report, indent=2, sort_keys=True))
        return 0

    searcher = PolicySearch(
        debt=debt,
        state_cap=args.state_cap,
        seconds_per_fixed_search=args.seconds_per_fixed_search,
        total_seconds=args.total_seconds,
        policy_node_cap=args.policy_node_cap,
    )
    result = searcher.solve(
        case,
        observations=0,
        remaining=args.observation_depth,
        forced_endpoint=args.first_endpoint,
    )
    report = {
        "schema": "post-p2-recursive-observation-search-v1",
        "leaf": args.leaf,
        "group_leaves": list(names),
        "debt": debt,
        "initial_objects": list(state),
        "case": case_row(case),
        "observation_depth": args.observation_depth,
        "state_cap": args.state_cap,
        "seconds_per_fixed_search": args.seconds_per_fixed_search,
        "total_seconds": args.total_seconds,
        "policy_node_cap": args.policy_node_cap,
        "policy_nodes": searcher.budget.nodes,
        "fixed_searches": len(searcher.fixed_cache),
        "summary": summarize(result),
        "result": result,
    }
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(json.dumps({key: value for key, value in report.items() if key != "result"}, indent=2, sort_keys=True))
    return 0 if result["status"] == "paying" else 1


if __name__ == "__main__":
    raise SystemExit(main())
