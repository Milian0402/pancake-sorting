#!/usr/bin/env python3
"""Verify the bounded state credit induced by the one-return 9-9i escape."""

from __future__ import annotations

import argparse
import json
from pathlib import Path
from typing import Any

from verify_one_return_9_9i_escape import ONE_RETURN_DEBT, verify_report


ORDINARY_CREDIT = ONE_RETURN_DEBT
CATALYST_CREDIT = 0


def verify_credit(path: Path) -> dict[str, Any]:
    """Check a two-level difference-constraint certificate.

    The exact archived return has score +11 and moves from an ordinary outer
    mode to one of twelve catalyst modes. A selected fixed escape has score
    minus its independently verified continuation slack and returns to the
    ordinary outer controller. Credits q(ordinary)=11 and q(catalyst)=0 make
    both edge types nonpositive:

        11 + q(catalyst) - q(ordinary) = 0,
        -slack + q(ordinary) - q(catalyst) = 11 - slack <= 0.
    """
    base = verify_report(path)
    report = json.loads(path.read_text(encoding="utf-8"))
    rows = report["modes"]

    return_reduced_score = (
        ONE_RETURN_DEBT + CATALYST_CREDIT - ORDINARY_CREDIT
    )
    if return_reduced_score != 0:
        raise ValueError("the exact return is not tight under the state credit")

    escape_reduced_scores = []
    for row in rows:
        slack = int(row["continuation_slack"])
        reduced = -slack + ORDINARY_CREDIT - CATALYST_CREDIT
        if reduced > 0:
            raise ValueError(f"{row['mode']}: escape violates the state credit")
        escape_reduced_scores.append(reduced)

    maximum_reduced_score = max([return_reduced_score, *escape_reduced_scores])
    if maximum_reduced_score != 0:
        raise ValueError("the return edge should witness tightness")

    minimum_two_edge_margin = min(
        int(row["continuation_slack"]) - ONE_RETURN_DEBT for row in rows
    )
    if minimum_two_edge_margin != base["minimum_combined_margin"]:
        raise ValueError("credit and direct combined accounting disagree")

    return {
        "verified": True,
        "ordinary_credit": ORDINARY_CREDIT,
        "catalyst_credit": CATALYST_CREDIT,
        "credit_span": ORDINARY_CREDIT - CATALYST_CREDIT,
        "return_reduced_score": return_reduced_score,
        "maximum_escape_reduced_score": max(escape_reduced_scores),
        "maximum_reduced_score": maximum_reduced_score,
        "minimum_two_edge_margin": minimum_two_edge_margin,
        "catalyst_modes": base["modes"],
    }


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("report", type=Path)
    args = parser.parse_args()
    print(json.dumps(verify_credit(args.report), indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
