from __future__ import annotations

import copy
from pathlib import Path
import sys

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))

import verify_near_record_global_bound as canonical_gate


def test_canonical_global_gate_stays_closed_on_hard_recurrence(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    root = Path(__file__).resolve().parents[1]
    report = canonical_gate.build_report(root, full=False)

    assert report["schema"] == "near-record-global-bound-complete-v3"
    assert report["status"] == "INCOMPLETE"
    assert report["record_theorem_proved"] is False
    assert report["claimed_bound"] is None
    assert report["candidate_bound"] == "f(n) <= 1799*n/1100 + O(1)"
    assert [row["kind"] for row in report["open_obligations"]] == [
        "persistent-9-9i-completion-state",
        "hard-episode-recurrence",
    ]
    two_return = report["persistent_9_9i_two_return"]
    assert two_return["physical_certificate_sound"] is False
    assert two_return["physical_completion_counterexample"]["actual_slack"] == -2910

    canonical = report["canonical_gate"]
    assert canonical["physical_anchor_close_repaired"]
    assert canonical["persistent_two_return_completion_sound"] is False
    assert canonical["completion_counterexample_verified"]
    assert canonical["hard_recurrence_classified"] is False
    assert canonical["universal_root_negative_cycle_obstruction"]
    assert canonical["fail_closed"]

    recurrence = report["hard_recurrence_audit"]
    assert recurrence["universal_root_reweighting_feasible"] is False
    assert recurrence["physical_same_hard_successor_constructed"] is False
    assert recurrence["physical_nonrecurrence_proved"] is False
    assert all(
        witness["conservative_same_root_cycle_gain"] == -401
        for witness in recurrence["witnesses"]
    )

    scheduler_scope = report["episode_scheduler"]["proof_scope"]
    assert scheduler_scope["exceptional_hard_episode_no_repeat"] is False
    assert scheduler_scope["complete_episode_accounting_telescopes"] is False
    assert scheduler_scope["record_theorem_use_permitted"] is False

    forged = copy.deepcopy(report)
    forged["record_theorem_proved"] = True
    forged["status"] = "PROVED"
    forged["open_obligations"] = []
    monkeypatch.setattr(
        canonical_gate,
        "build_detailed_report",
        lambda _root, *, full=False: forged,
    )
    with pytest.raises(AssertionError, match="proof obligations remain unresolved"):
        canonical_gate.build_report(root, full=False)
