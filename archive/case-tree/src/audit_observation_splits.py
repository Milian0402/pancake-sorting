#!/usr/bin/env python3
"""Expand and score one-step target-adjacency observations.

The exact end-potential search is deliberately deterministic: it finds one
fixed flip word for one symbolic case.  A local controller may first inspect a
free endpoint and then use a different fixed word for each possible target
neighbor.  This helper makes that finite split explicit and checks every
reported word with the independent gap-end verifier.
"""

from __future__ import annotations

import argparse
import csv
import sys
from collections import defaultdict
from pathlib import Path

from cyclic_cases import Case, _expand_at, free_endpoints, load_cases, write_cases
from verify_gap_end_certificates import parse_path, verify_path


def expand_rows(
    cases: list[tuple[str, str, Case]], selected: set[str] | None = None
) -> list[tuple[str, str, Case]]:
    rows: list[tuple[str, str, Case]] = []
    for case_id, _parents, case in cases:
        if selected is not None and case_id not in selected:
            continue
        for endpoint in free_endpoints(case):
            for child_index, child in enumerate(_expand_at(case, endpoint)):
                child_id = f"{case_id}@e{endpoint}@c{child_index}"
                rows.append((child_id, f"{case_id}@e{endpoint}", child))
    return rows


def load_result_rows(path: Path) -> dict[str, dict[str, str]]:
    rows: dict[str, dict[str, str]] = {}
    with path.open(newline="") as handle:
        for row in csv.DictReader(handle, delimiter="\t"):
            case_id = row["id"]
            if case_id in rows:
                raise ValueError(f"duplicate result id: {case_id}")
            rows[case_id] = row
    return rows


def group_key(child_id: str) -> str:
    key, separator, child = child_id.rpartition("@c")
    if not separator or not key or not child.isdigit():
        raise ValueError(f"invalid observation child id: {child_id}")
    return key


def score(
    cases_path: Path,
    results_path: Path,
    *,
    singleton_weight: int,
    block_weight: int,
    end_credit: int,
    flip_cost: int,
    required_micro: int,
    observation_cost_micro: int,
) -> tuple[list[dict[str, object]], int]:
    cases = {case_id: case for case_id, _parents, case in load_cases(cases_path)}
    results = load_result_rows(results_path)
    grouped: dict[str, list[str]] = defaultdict(list)
    for case_id in cases:
        grouped[group_key(case_id)].append(case_id)

    summaries: list[dict[str, object]] = []
    complete = 0
    for key in sorted(grouped):
        passed = 0
        minimum_slack: int | None = None
        failures: list[str] = []
        for case_id in grouped[key]:
            row = results.get(case_id)
            if row is None or row["status"] != "pass":
                failures.append(case_id)
                continue
            path = parse_path(row["path"])
            if len(path) != int(row["depth"]):
                failures.append(case_id)
                continue
            verification = verify_path(
                cases[case_id].tokens,
                cases[case_id].edges,
                path,
                singleton_weight=singleton_weight,
                block_weight=block_weight,
                end_credit=end_credit,
                flip_cost=flip_cost,
            )
            residual_micro = verification.slack * 64 - observation_cost_micro
            if residual_micro < required_micro:
                failures.append(case_id)
                continue
            passed += 1
            minimum_slack = (
                verification.slack
                if minimum_slack is None
                else min(minimum_slack, verification.slack)
            )
        is_complete = not failures
        complete += int(is_complete)
        summaries.append(
            {
                "split": key,
                "children": len(grouped[key]),
                "passed": passed,
                "unresolved": len(failures),
                "minimum_slack": "" if minimum_slack is None else minimum_slack,
                "complete": int(is_complete),
            }
        )
    return summaries, complete


def main() -> int:
    parser = argparse.ArgumentParser()
    subparsers = parser.add_subparsers(dest="command", required=True)

    expand_parser = subparsers.add_parser("expand")
    expand_parser.add_argument("cases", type=Path)
    expand_parser.add_argument("output", type=Path)
    expand_parser.add_argument("--id", action="append", dest="ids")

    score_parser = subparsers.add_parser("score")
    score_parser.add_argument("cases", type=Path)
    score_parser.add_argument("results", type=Path)
    score_parser.add_argument("--singleton", type=int, required=True)
    score_parser.add_argument("--block", type=int, required=True)
    score_parser.add_argument("--end-credit", type=int, required=True)
    score_parser.add_argument("--flip-cost", type=int, required=True)
    score_parser.add_argument("--required-micro", type=int, default=0)
    score_parser.add_argument("--observation-cost-micro", type=int, default=8)

    filter_parser = subparsers.add_parser("filter")
    filter_parser.add_argument("cases", type=Path)
    filter_parser.add_argument("results", type=Path)
    filter_parser.add_argument("output", type=Path)
    filter_parser.add_argument("--status", default="unresolved")
    filter_parser.add_argument("--prefix", action="append", dest="prefixes")

    select_parser = subparsers.add_parser("select")
    select_parser.add_argument("cases", type=Path)
    select_parser.add_argument("output", type=Path)
    select_parser.add_argument("--id", action="append", dest="ids", required=True)

    args = parser.parse_args()
    if args.command == "expand":
        rows = expand_rows(load_cases(args.cases), set(args.ids) if args.ids else None)
        write_cases(args.output, rows)
        print(f"children={len(rows)}")
        return 0

    if args.command == "filter":
        results = load_result_rows(args.results)
        rows = [
            row
            for row in load_cases(args.cases)
            if results[row[0]]["status"] == args.status
            and (
                args.prefixes is None
                or any(row[0].startswith(prefix) for prefix in args.prefixes)
            )
        ]
        write_cases(args.output, rows)
        print(f"cases={len(rows)}")
        return 0

    if args.command == "select":
        selected = set(args.ids)
        rows = [row for row in load_cases(args.cases) if row[0] in selected]
        missing = selected - {row[0] for row in rows}
        if missing:
            raise ValueError(f"unknown case ids: {sorted(missing)}")
        write_cases(args.output, rows)
        print(f"cases={len(rows)}")
        return 0

    summaries, complete = score(
        args.cases,
        args.results,
        singleton_weight=args.singleton,
        block_weight=args.block,
        end_credit=args.end_credit,
        flip_cost=args.flip_cost,
        required_micro=args.required_micro,
        observation_cost_micro=args.observation_cost_micro,
    )
    writer = csv.DictWriter(
        sys.stdout,
        fieldnames=(
            "split",
            "children",
            "passed",
            "unresolved",
            "minimum_slack",
            "complete",
        ),
        delimiter="\t",
        lineterminator="\n",
    )
    writer.writeheader()
    writer.writerows(summaries)
    print(f"complete_splits={complete}", file=sys.stderr)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
