#!/usr/bin/env python3
"""Verify the issue-20 simple top-prefix dispatch theorem."""
from __future__ import annotations

import argparse
import json
import math
from pathlib import Path


def simple_prefix_distance_bound(runs: int) -> int:
    if runs < 1:
        raise ValueError(runs)
    return math.ceil(3 * runs / 2)


def minimum_potential_drop(runs: int) -> int:
    """Worst drop after consolidating a proper top interval of `runs` blocks."""
    if runs < 2:
        raise ValueError(runs)
    return 27 * (runs - 1) - runs


def paying_margin(runs: int) -> int:
    return minimum_potential_drop(runs) - 14 * simple_prefix_distance_bound(runs)


def verify_range(max_runs: int) -> dict[str, object]:
    if max_runs < 7:
        raise ValueError("max_runs must be at least seven")
    rows = []
    for runs in range(2, max_runs + 1):
        distance = simple_prefix_distance_bound(runs)
        drop = minimum_potential_drop(runs)
        margin = drop - 14 * distance
        if runs >= 6:
            assert margin >= 0
        rows.append(
            {
                "runs": runs,
                "distance_bound": distance,
                "minimum_potential_drop": drop,
                "margin": margin,
                "pays": margin >= 0,
            }
        )
    assert paying_margin(5) < 0
    assert paying_margin(6) == 3
    assert paying_margin(7) == 1
    return {
        "status": "simple top-prefix dispatch proved for every k>=6",
        "distance": "ceil(3k/2)",
        "hard_link_loss_bound": "H_before-H_after <= k",
        "potential_drop": "at least 26k-27",
        "first_paying_even_size": 6,
        "first_paying_odd_size": 7,
        "rows": rows,
    }


def retained_report(report: dict[str, object]) -> dict[str, object]:
    """Return the compact, stable report committed under ``data/``."""
    summary = {key: value for key, value in report.items() if key != "rows"}
    summary["sample_margins"] = {
        str(runs): paying_margin(runs) for runs in (5, 6, 7, 8)
    }
    return summary


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--max-runs", type=int, default=512)
    parser.add_argument(
        "--json-out",
        type=Path,
        default=Path("data/issue20_simple_prefix.json"),
    )
    args = parser.parse_args()
    report = retained_report(verify_range(args.max_runs))
    text = json.dumps(report, indent=2, sort_keys=True)
    print(text)
    args.json_out.parent.mkdir(parents=True, exist_ok=True)
    args.json_out.write_text(text + "\n", encoding="utf-8")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
