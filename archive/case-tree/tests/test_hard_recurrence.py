from __future__ import annotations

from pathlib import Path
import sys


sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))

from audit_hard_recurrence import verify


def test_hard_root_reset_stays_fail_closed_until_exact_successors_exist() -> None:
    report = verify()
    assert report["status"] == "blocked"
    assert report["record_theorem_use_permitted"] is False
    assert report["universal_root_reweighting_feasible"] is False
    assert report["physical_same_hard_successor_constructed"] is False
    assert report["physical_nonrecurrence_proved"] is False
    assert {
        witness["leaf"] for witness in report["witnesses"]
    } == {"8-8c-a", "8-8c-n"}
    assert all(
        witness["root_to_close_gain"] == 0
        and witness["continuation_gain"] == -401
        and witness["conservative_same_root_cycle_gain"] == -401
        for witness in report["witnesses"]
    )
