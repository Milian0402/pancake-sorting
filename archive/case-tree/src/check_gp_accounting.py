#!/usr/bin/env python3
"""Check the numerical accounting behind the fixed 13/8 proof target.

Positive ``drop_*`` values mean initial count minus final count.  Every row is
checked against

    slack = A * drop_singletons + B * drop_blocks - C * flips.

The table transcribes the nine Gates-Papadimitriou local cases and the published
3-3 and 8-8 compound macros.  It is an arithmetic control, not a coverage proof:
the missing result is still a finite transition system showing that every
occurrence of a debt case is routed into a repaying compound case.
"""

from __future__ import annotations

import argparse
import csv
import json
from pathlib import Path


def check(path: str | Path, *, singleton: int, block: int, flip: int) -> dict[str, object]:
    rows = []
    with Path(path).open(newline="") as handle:
        for row_number, row in enumerate(csv.DictReader(handle, delimiter="\t"), 2):
            try:
                drop_singletons = int(row["drop_singletons"])
                drop_blocks = int(row["drop_blocks"])
                flips = int(row["flips"])
                expected_13_8 = int(row["expected_slack_13_8"])
                expected_18_11 = int(row["expected_slack_18_11"])
            except Exception as error:
                raise ValueError(f"{path}:{row_number}: invalid integer field") from error
            actual = singleton * drop_singletons + block * drop_blocks - flip * flips
            expected = {
                (13, 18, 8): expected_13_8,
                (18, 24, 11): expected_18_11,
            }.get((singleton, block, flip))
            if expected is not None and actual != expected:
                raise ValueError(
                    f"{path}:{row_number}: {row['macro_id']} expected {expected}, got {actual}"
                )
            rows.append((row["macro_id"], row["kind"], actual))

    base = {macro_id: slack for macro_id, kind, slack in rows if kind == "base"}
    compound = {
        macro_id: slack for macro_id, kind, slack in rows if kind == "compound"
    }
    expected_base = {f"case_{index}" for index in range(1, 10)}
    if set(base) != expected_base:
        raise ValueError(f"base-case inventory mismatch: {sorted(base)}")
    if set(compound) != {"compound_3_3", "compound_8_8"}:
        raise ValueError(f"compound inventory mismatch: {sorted(compound)}")

    debt_cases = sorted(macro_id for macro_id, slack in base.items() if slack < 0)
    zero_cases = sorted(macro_id for macro_id, slack in base.items() if slack == 0)
    if (singleton, block, flip) == (13, 18, 8):
        if debt_cases != ["case_3", "case_8", "case_9"]:
            raise ValueError(f"unexpected 13/8 debt cases: {debt_cases}")
        if zero_cases != ["case_1"]:
            raise ValueError(f"unexpected 13/8 zero cases: {zero_cases}")
        if compound["compound_3_3"] != 6 or compound["compound_8_8"] != 7:
            raise ValueError("compound repayment slack changed")
    elif (singleton, block, flip) == (18, 24, 11):
        if debt_cases != ["case_3", "case_8", "case_9"]:
            raise ValueError(f"unexpected 18/11 debt cases: {debt_cases}")
        if zero_cases:
            raise ValueError(f"unexpected 18/11 zero cases: {zero_cases}")
        if compound["compound_3_3"] != 7 or compound["compound_8_8"] != 9:
            raise ValueError("published compound repayment slack changed")

    return {
        "weights": {"singleton": singleton, "block": block, "flip": flip},
        "base_slack": base,
        "compound_slack": compound,
        "debt_cases": debt_cases,
        "zero_cases": zero_cases,
    }


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("table")
    parser.add_argument("--singleton", type=int, default=13)
    parser.add_argument("--block", type=int, default=18)
    parser.add_argument("--flip", type=int, default=8)
    args = parser.parse_args()
    result = check(
        args.table,
        singleton=args.singleton,
        block=args.block,
        flip=args.flip,
    )
    print(json.dumps(result, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
