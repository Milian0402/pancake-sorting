from __future__ import annotations

import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))

from audit_persistent_9_9i_concrete_completions import audit_bundle  # noqa: E402
from verify_persistent_9_9i_counterexample import verify  # noqa: E402


def test_direct_target_completions_reject_the_coarse_controller() -> None:
    report = audit_bundle(ROOT / "data")
    assert report["modes"] == 286
    assert report["certificate_branches"] == 470
    assert report["completion_replays"] == 3026
    assert report["fixed_good"] == 89
    assert report["fixed_blocked"] == 190
    assert report["observed_good"] == 169
    assert report["observed_blocked"] == 22
    assert report["total_good"] == 258
    assert report["total_blocked"] == 212
    assert report["fixed_conditionally_trivial"] == 120
    assert report["observed_conditionally_trivial"] == 13
    assert report["controller_sound"] is False
    assert report["first_blocker"]["branch"] == "exact-double-0"
    assert report["worst_blocker"]["branch"] == "exact-double-144"
    assert report["worst_blocker"]["batch_margin_micro"] == -225792

    committed = json.loads(
        (ROOT / "data" / "persistent_9_9i_concrete_completion_summary.json").read_text(
            encoding="utf-8"
        )
    )
    assert committed == json.loads(
        json.dumps({key: report[key] for key in committed}, sort_keys=True)
    )


def test_standalone_counterexample_replays_without_shared_logic() -> None:
    witness = verify()
    assert witness["branch"] == "exact-double-0"
    assert witness["physical_cuts"] == (10, 7, 10, 6, 14, 6, 13)
    assert witness["escape_gain"] == -2910
    assert witness["two_return_batch_gain"] == -2932
