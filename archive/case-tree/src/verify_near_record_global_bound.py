#!/usr/bin/env python3
"""Canonical fail-closed gate for the candidate 1799/1100 bound.

The detailed verifier checks every currently implemented bridge. This wrapper
publishes a theorem only when that verifier has no open obligation. A locally
verified physical contraction is not enough to amortize the two hard policies:
their exact post-reset successors must also rule out negative recurrent cycles.
"""
from __future__ import annotations

import argparse
import json
from pathlib import Path

from check_environment import build_report as build_environment_report
from verify_near_record_global_bound_repaired import (
    HARD_LEAVES,
    build_report as build_detailed_report,
)


def build_report(root: Path, *, full: bool = False) -> dict[str, object]:
    detailed = build_detailed_report(root.resolve(), full=full)
    proved = detailed.get("record_theorem_proved") is True
    obligations = detailed.get("open_obligations")
    if not isinstance(obligations, list):
        raise AssertionError("detailed gate omitted its obligation list")
    if proved != (detailed.get("status") == "PROVED" and not obligations):
        raise AssertionError("detailed gate status is internally inconsistent")

    recurrence = detailed.get("hard_recurrence_audit")
    if not isinstance(recurrence, dict):
        raise AssertionError("hard recurrence audit is missing")
    if recurrence.get("record_theorem_use_permitted") is not False:
        raise AssertionError("hard recurrence audit did not fail closed")
    if proved:
        raise AssertionError(
            "theorem was enabled while proof obligations remain unresolved"
        )
    if [row.get("kind") for row in obligations] != [
        "persistent-9-9i-completion-state",
        "hard-episode-recurrence",
    ]:
        raise AssertionError("canonical open-obligation frontier changed")
    if obligations[0].get("mode") != "exact-double-0":
        raise AssertionError("completion counterexample mode changed")
    if set(obligations[1].get("leaves", ())) != HARD_LEAVES:
        raise AssertionError("hard recurrence leaf set changed")

    report = dict(detailed)
    report["schema"] = "near-record-global-bound-complete-v3"
    report["canonical_gate"] = {
        "historical_claim": "PROVED",
        "current_status": "INCOMPLETE",
        "physical_anchor_close_repaired": True,
        "history_to_policy_row_transport_repaired": True,
        "controller_execution_transport_repaired": True,
        "terminal_cycle_representation_proved": True,
        "persistent_two_return_completion_sound": False,
        "completion_counterexample_verified": True,
        "hard_recurrence_classified": False,
        "universal_root_negative_cycle_obstruction": True,
        "fail_closed": True,
    }
    return report


def main() -> int:
    root = Path(__file__).resolve().parents[1]
    parser = argparse.ArgumentParser()
    parser.add_argument("--full", action="store_true")
    parser.add_argument("--json-out", type=Path)
    parser.add_argument(
        "--expect-incomplete",
        action="store_true",
        help="return success only when the theorem remains fail-closed",
    )
    args = parser.parse_args()
    environment = build_environment_report(root)
    if environment.get("formal_ready") is not True:
        print(
            json.dumps(
                {
                    "status": "ENVIRONMENT_INCOMPLETE",
                    "required": "install the exact toolchain pinned in lean-toolchain",
                    "environment": environment,
                },
                indent=2,
                sort_keys=True,
            )
        )
        return 4
    report = build_report(root, full=args.full)
    rendered = json.dumps(report, indent=2, sort_keys=True) + "\n"
    print(rendered, end="")
    if args.json_out is not None:
        args.json_out.write_text(rendered, encoding="utf-8")
    if args.expect_incomplete:
        return 0 if report["record_theorem_proved"] is False else 3
    return 0 if report["record_theorem_proved"] is True else 2


if __name__ == "__main__":
    raise SystemExit(main())
