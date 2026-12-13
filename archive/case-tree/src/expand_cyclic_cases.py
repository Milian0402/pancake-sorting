#!/usr/bin/env python3
"""Expand cyclic-adjacency symbolic pancake cases by one exhaustive branch."""

from __future__ import annotations

import argparse
from collections import defaultdict

from cyclic_cases import Case, case_key, expand, load_cases, write_cases


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("parents")
    parser.add_argument("children")
    parser.add_argument("--max-children", type=int, default=500_000)
    args = parser.parse_args()

    by_case: dict[Case, set[str]] = defaultdict(set)
    expanded = 0
    inconsistent = 0
    fanout = []
    for parent_id, _, case in load_cases(args.parents):
        children, endpoint = expand(case)
        if endpoint is None:
            inconsistent += int(not case.cycle)
            continue
        expanded += 1
        fanout.append(len(children))
        for child in children:
            by_case[child].add(parent_id)
        if len(by_case) > args.max_children:
            raise SystemExit(f"more than {args.max_children} unique children")

    rows = []
    for index, case in enumerate(sorted(by_case, key=case_key)):
        rows.append((f"c{index}", ",".join(sorted(by_case[case])), case))
    write_cases(args.children, rows)
    mean = sum(fanout) / len(fanout) if fanout else 0.0
    print(
        f"parents={expanded + inconsistent} expanded={expanded} "
        f"inconsistent={inconsistent} children={len(rows)} mean_fanout={mean:.3f}"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
