from __future__ import annotations

from pathlib import Path

from verify_persistent_9_9i_certificate import verify

ROOT = Path(__file__).resolve().parents[1]


def test_committed_two_return_artifact_is_symbolic_only() -> None:
    report = verify(ROOT / "data")
    assert report["status"] == "refuted-physical-interface"
    symbolic = report["symbolic_certificate"]
    assert symbolic["status"] == "verified-symbolic-only"
    assert symbolic["modes"] == 286
    assert symbolic["fixed_modes"] == 279
    assert symbolic["observed_modes"] == 7
    assert symbolic["observed_children"] == 191
    assert symbolic["physical_certificate_sound"] is False
    counterexample = report["physical_completion_counterexample"]
    assert counterexample["symbolic_slack"] == 92
    assert counterexample["actual_slack"] == -2910
    assert report["record_theorem_use_permitted"] is False
