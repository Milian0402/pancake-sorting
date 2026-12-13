#!/usr/bin/env python3
"""Fast authoritative ledger for the current near-record proof frontier."""
from __future__ import annotations

import argparse
import json
from pathlib import Path

from audit_hard_recurrence import verify as verify_hard_recurrence
from verify_persistent_9_9i_certificate import verify as verify_two_return


def build_report(root: Path) -> dict[str, object]:
    root = root.resolve()
    two_return = verify_two_return(root / "data")
    recurrence = verify_hard_recurrence(root)
    counterexample = two_return["physical_completion_counterexample"]

    if two_return["physical_certificate_sound"] is not False:
        raise AssertionError("two-return physical scope unexpectedly passed")
    if counterexample["actual_slack"] != -2910:
        raise AssertionError("completion counterexample changed")
    if recurrence["physical_nonrecurrence_proved"] is not False:
        raise AssertionError("recurrence audit unexpectedly passed")

    obligations = [
        {
            "kind": "persistent-9-9i-completion-state",
            "witness": "exact-double-0",
            "symbolic_slack": counterexample["symbolic_slack"],
            "physical_slack": counterexample["actual_slack"],
            "required": two_return["smallest_open_lemma"],
        },
        {
            "kind": "hard-episode-recurrence",
            "leaves": ["8-8c-a", "8-8c-n"],
            "required": recurrence["exact_successor_obligation"],
        },
    ]
    return {
        "schema": "pancake-proof-status-v1",
        "status": "INCOMPLETE",
        "record_theorem_proved": False,
        "claimed_bound": None,
        "candidate_bound": "f(n) <= 1799*n/1100 + O(1)",
        "published_bound": "f(n) <= 18*n/11 + O(1)",
        "candidate_improvement": "1/1100",
        "two_return_artifact": two_return,
        "hard_recurrence_audit": recurrence,
        "open_obligations": obligations,
        "smallest_precise_frontier": (
            "construct a completion-aware, reachable successor state for every "
            "hidden P2 exit, then prove the resulting episode graph has no "
            "negative cycle and a strict global rank"
        ),
    }


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--root", type=Path, default=Path(__file__).resolve().parents[1])
    parser.add_argument("--json-out", type=Path)
    parser.add_argument("--expect-incomplete", action="store_true")
    args = parser.parse_args()
    report = build_report(args.root)
    rendered = json.dumps(report, indent=2, sort_keys=True) + "\n"
    print(rendered, end="")
    if args.json_out is not None:
        args.json_out.parent.mkdir(parents=True, exist_ok=True)
        args.json_out.write_text(rendered, encoding="utf-8")
    if args.expect_incomplete:
        return 0 if report["record_theorem_proved"] is False else 3
    return 0 if report["record_theorem_proved"] is True else 2


if __name__ == "__main__":
    raise SystemExit(main())
