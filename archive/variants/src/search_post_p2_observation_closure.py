#!/usr/bin/env python3
"""Search adaptive target-neighbour policies for all deficient exits.

A policy may use a fixed committed-component word, or observe one free target
endpoint and choose a child policy from the complete ``_expand_at`` fanout.
Only total policies are retained.  Search/resource failure on one child rejects
that endpoint but is never reported as a mathematical obstruction.

Observation cost is charged in exact 1/64 score units.  The search operates on
canonical ``cyclic_cases.Case`` objects, so its cuts have the same meaning as
the physical lifting verifier.
"""
from __future__ import annotations

import argparse
import json
import time
from functools import lru_cache
from pathlib import Path
from typing import Any

from cyclic_cases import Case, _expand_at, canonical, case_key, free_endpoints
from search_post_p2_exact_closure import (
    SCALE,
    build_groups,
    case_payload,
    search_case,
)

OBSERVATION_COST_MICRO = 8


def policy_observations(policy: dict[str, Any]) -> int:
    if policy["kind"] == "path":
        return 0
    if policy["kind"] == "observe":
        return 1 + max(
            policy_observations(child["policy"])
            for child in policy["children"]
        )
    raise ValueError(f"unknown policy kind {policy.get('kind')!r}")


def policy_max_depth(policy: dict[str, Any]) -> int:
    if policy["kind"] == "path":
        return int(policy["result"]["depth"])
    return max(
        policy_max_depth(child["policy"])
        for child in policy["children"]
    )


def policy_min_margin_micro(policy: dict[str, Any]) -> int:
    if policy["kind"] == "path":
        return int(policy["result"]["net_margin_micro"])
    return min(
        policy_min_margin_micro(child["policy"])
        for child in policy["children"]
    )


def solve_case(
    source: Case,
    debt_micro: int,
    *,
    max_observations: int,
    state_cap: int,
    seconds_cap: float,
) -> tuple[dict[str, Any] | None, dict[str, Any]]:
    source = canonical(source)
    path_cache: dict[tuple, dict[str, object]] = {}
    solve_cache: dict[tuple, dict[str, Any] | None] = {}
    diagnostics: dict[str, Any] = {
        "fixed_searches": 0,
        "observation_nodes": 0,
        "observation_endpoints_tried": 0,
        "observation_children_tried": 0,
        "path_statuses": {},
    }

    def fixed(case: Case, observations_used: int) -> dict[str, object]:
        key = (case_key(case), observations_used)
        if key not in path_cache:
            required = debt_micro + observations_used * OBSERVATION_COST_MICRO
            result = search_case(
                case,
                required,
                state_cap=state_cap,
                seconds_cap=seconds_cap,
            )
            path_cache[key] = result
            diagnostics["fixed_searches"] += 1
            statuses = diagnostics["path_statuses"]
            status = str(result["status"])
            statuses[status] = int(statuses.get(status, 0)) + 1
        return path_cache[key]

    def solve(
        case: Case,
        observations_used: int,
        remaining: int,
        ancestry: frozenset[tuple],
    ) -> dict[str, Any] | None:
        case = canonical(case)
        key = (case_key(case), observations_used, remaining)
        if key in solve_cache:
            return solve_cache[key]

        direct = fixed(case, observations_used)
        if direct["status"] == "paying":
            answer = {
                "kind": "path",
                "case": case_payload(case),
                "observations_used": observations_used,
                "result": direct,
            }
            solve_cache[key] = answer
            return answer

        if remaining == 0 or case.cycle:
            solve_cache[key] = None
            return None

        diagnostics["observation_nodes"] += 1
        options: list[tuple[int, int, list[Case]]] = []
        for endpoint in free_endpoints(case):
            children = _expand_at(case, endpoint)
            options.append((len(children), endpoint, children))
        options.sort(key=lambda item: (item[0], item[1]))

        for _fanout, endpoint, children in options:
            diagnostics["observation_endpoints_tried"] += 1
            child_rows: list[dict[str, Any]] = []
            valid = True
            for index, child in enumerate(children):
                diagnostics["observation_children_tried"] += 1
                child = canonical(child)
                child_key = case_key(child)
                if child_key in ancestry:
                    valid = False
                    break
                child_policy = solve(
                    child,
                    observations_used + 1,
                    remaining - 1,
                    ancestry | {child_key},
                )
                if child_policy is None:
                    valid = False
                    break
                child_rows.append(
                    {
                        "index": index,
                        "case": case_payload(child),
                        "policy": child_policy,
                    }
                )
            if valid:
                answer = {
                    "kind": "observe",
                    "case": case_payload(case),
                    "observations_used": observations_used,
                    "endpoint": endpoint,
                    "fanout": len(children),
                    "children": child_rows,
                }
                solve_cache[key] = answer
                return answer

        solve_cache[key] = None
        return None

    policy = solve(
        source,
        0,
        max_observations,
        frozenset({case_key(source)}),
    )
    diagnostics["path_cache_entries"] = len(path_cache)
    diagnostics["solve_cache_entries"] = len(solve_cache)
    return policy, diagnostics


def build_report(
    certificate: Path,
    *,
    max_observations: int,
    state_cap: int,
    seconds_cap: float,
    start_group: int,
    stop_group: int | None,
) -> dict[str, Any]:
    groups, translation_failures = build_groups(certificate)
    stop = len(groups) if stop_group is None else min(stop_group, len(groups))
    selected = list(enumerate(groups))[start_group:stop]
    rows: list[dict[str, Any]] = []
    started = time.monotonic()

    for ordinal, (group_index, (case, debt, leaves)) in enumerate(selected, 1):
        policy, diagnostics = solve_case(
            case,
            SCALE * debt,
            max_observations=max_observations,
            state_cap=state_cap,
            seconds_cap=seconds_cap,
        )
        row: dict[str, Any] = {
            "group_index": group_index,
            "leaves": list(leaves),
            "leaf_count": len(leaves),
            "debt": debt,
            "source": case_payload(case),
            "diagnostics": diagnostics,
        }
        if policy is None:
            row["status"] = "unresolved"
        else:
            row.update(
                {
                    "status": "paying_policy",
                    "observation_depth": policy_observations(policy),
                    "maximum_path_depth": policy_max_depth(policy),
                    "minimum_margin_micro": policy_min_margin_micro(policy),
                    "policy": policy,
                }
            )
        rows.append(row)
        print(
            json.dumps(
                {
                    "progress": f"{ordinal}/{len(selected)}",
                    "group_index": group_index,
                    "leaf_count": len(leaves),
                    "status": row["status"],
                    "observation_depth": row.get("observation_depth"),
                    "fixed_searches": diagnostics["fixed_searches"],
                },
                sort_keys=True,
            ),
            flush=True,
        )

    depth_counts: dict[str, int] = {}
    for row in rows:
        if row["status"] != "paying_policy":
            continue
        depth = str(row["observation_depth"])
        depth_counts[depth] = depth_counts.get(depth, 0) + 1

    report = {
        "schema": "post-p2-adaptive-observation-search-v1",
        "observation_cost_micro": OBSERVATION_COST_MICRO,
        "maximum_observations": max_observations,
        "total_groups": len(groups),
        "translation_failures": list(translation_failures),
        "start_group": start_group,
        "stop_group": stop,
        "selected_groups": len(selected),
        "selected_leaves": sum(len(leaves) for _, (_, _, leaves) in selected),
        "paying_groups": sum(row["status"] == "paying_policy" for row in rows),
        "paying_leaves": sum(
            int(row["leaf_count"])
            for row in rows
            if row["status"] == "paying_policy"
        ),
        "unresolved_groups": sum(row["status"] == "unresolved" for row in rows),
        "unresolved_leaves": sum(
            int(row["leaf_count"])
            for row in rows
            if row["status"] == "unresolved"
        ),
        "observation_depth_counts": dict(sorted(depth_counts.items())),
        "minimum_margin_micro": min(
            (
                int(row["minimum_margin_micro"])
                for row in rows
                if row["status"] == "paying_policy"
            ),
            default=None,
        ),
        "maximum_path_depth": max(
            (
                int(row["maximum_path_depth"])
                for row in rows
                if row["status"] == "paying_policy"
            ),
            default=None,
        ),
        "seconds": time.monotonic() - started,
        "rows": rows,
    }
    return report


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument(
        "--certificate",
        type=Path,
        default=Path(__file__).resolve().parents[2] / "case-tree" / "data" / "published_18_11_certificate.txt.gz",
    )
    parser.add_argument("--max-observations", type=int, default=2)
    parser.add_argument("--state-cap", type=int, default=1_000_000)
    parser.add_argument("--seconds-cap", type=float, default=300.0)
    parser.add_argument("--start-group", type=int, default=0)
    parser.add_argument("--stop-group", type=int)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    if args.max_observations < 0:
        raise ValueError("max observations must be nonnegative")
    report = build_report(
        args.certificate,
        max_observations=args.max_observations,
        state_cap=args.state_cap,
        seconds_cap=args.seconds_cap,
        start_group=args.start_group,
        stop_group=args.stop_group,
    )
    rendered = json.dumps(report, indent=2, sort_keys=True) + "\n"
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(rendered, encoding="utf-8")
    print(
        json.dumps(
            {key: value for key, value in report.items() if key != "rows"},
            indent=2,
            sort_keys=True,
        )
    )
    return 0 if report["unresolved_groups"] == 0 and not report["translation_failures"] else 2


if __name__ == "__main__":
    raise SystemExit(main())
