#!/usr/bin/env python3
"""Check the exact potential arithmetic used by the published pancake proofs.

This module deliberately verifies only statements that can be reconstructed
from the published Gates-Papadimitriou moves and Chitturi et al. compound-move
examples without trusting any search implementation in this repository.

For a row with changes ``delta_s`` and ``delta_b`` (after minus before), the
scaled slack is

    -A*delta_s - B*delta_b - C*flips.

A nonnegative value means that the potential drop pays for the macro.  The
published 18/11 proof uses (A,B,C)=(18,24,11).  The frozen candidate uses
(13,18,8), which exposes exactly one unit of debt in base cases 3, 8 and 9.
"""

from __future__ import annotations

import argparse
import csv
import json
from pathlib import Path


PUBLISHED = (18, 24, 11)
CANDIDATE = (13, 18, 8)
BASE_NAMES = tuple(f"case_{index}" for index in range(1, 10))
EXPECTED_PUBLISHED = (1, 7, -2, 7, 13, 2, 2, -2, -2)
EXPECTED_CANDIDATE = (0, 5, -1, 5, 10, 2, 2, -1, -1)


def slack(row: dict[str, str], weights: tuple[int, int, int]) -> int:
    singleton, block, flip = weights
    return (
        -singleton * int(row["delta_s"])
        - block * int(row["delta_b"])
        - flip * int(row["flips"])
    )


def verify(path: str | Path) -> dict[str, object]:
    with Path(path).open(newline="") as handle:
        rows = list(csv.DictReader(handle, delimiter="\t"))
    by_name = {row["name"]: row for row in rows}
    if len(by_name) != len(rows):
        raise ValueError("duplicate accounting row")
    missing = sorted(set(BASE_NAMES) - set(by_name))
    if missing:
        raise ValueError("missing base cases: " + ", ".join(missing))

    published_slacks = tuple(slack(by_name[name], PUBLISHED) for name in BASE_NAMES)
    candidate_slacks = tuple(slack(by_name[name], CANDIDATE) for name in BASE_NAMES)
    if published_slacks != EXPECTED_PUBLISHED:
        raise ValueError(
            f"published base slacks disagree: {published_slacks} != {EXPECTED_PUBLISHED}"
        )
    if candidate_slacks != EXPECTED_CANDIDATE:
        raise ValueError(
            f"candidate base slacks disagree: {candidate_slacks} != {EXPECTED_CANDIDATE}"
        )

    for row in rows:
        actual_18 = slack(row, PUBLISHED)
        actual_13 = slack(row, CANDIDATE)
        if actual_18 != int(row["slack_18_24_11"]):
            raise ValueError(f"{row['name']}: wrong published slack")
        if actual_13 != int(row["slack_13_18_8"]):
            raise ValueError(f"{row['name']}: wrong candidate slack")

    compound = {
        name: {
            "published": slack(by_name[name], PUBLISHED),
            "candidate": slack(by_name[name], CANDIDATE),
        }
        for name in ("compound_3_3", "compound_8_8")
    }
    if compound["compound_3_3"] != {"published": 7, "candidate": 6}:
        raise ValueError("3-3 compound accounting disagrees")
    if compound["compound_8_8"] != {"published": 9, "candidate": 7}:
        raise ValueError("8-8 compound accounting disagrees")

    # Envelope: every block contains at least two pancakes, so s+2b<=n.
    # Consequently 18s+24b <= 18s+36b <= 18n.  A terminal block has
    # scaled potential 24; the cyclic terminal correction costs at most four.
    terminal_constant_numerator = -24 + 4 * 11
    if terminal_constant_numerator != 20:
        raise AssertionError("published terminal constant arithmetic changed")

    return {
        "published_weights": {
            "singleton": 18,
            "block": 24,
            "flip": 11,
        },
        "candidate_weights": {
            "singleton": 13,
            "block": 18,
            "flip": 8,
        },
        "published_base_slacks": dict(zip(BASE_NAMES, published_slacks)),
        "candidate_base_slacks": dict(zip(BASE_NAMES, candidate_slacks)),
        "candidate_debt_cases": [
            name for name, value in zip(BASE_NAMES, candidate_slacks) if value < 0
        ],
        "compound_slacks": compound,
        "published_conditional_bound": "floor((18*n-24)/11)+4",
        "published_additive_numerator_over_11": terminal_constant_numerator,
    }


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("accounting")
    parser.add_argument("--json-out")
    args = parser.parse_args()
    report = verify(args.accounting)
    text = json.dumps(report, indent=2, sort_keys=True) + "\n"
    if args.json_out:
        Path(args.json_out).write_text(text)
    print(text, end="")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
