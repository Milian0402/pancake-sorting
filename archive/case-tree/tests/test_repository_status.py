from __future__ import annotations

import json
from pathlib import Path
import subprocess
import sys

from verify_repository_status import build_report

ROOT = Path(__file__).resolve().parents[1]


def test_status_ledger_is_fail_closed_and_exact() -> None:
    report = build_report(ROOT)
    assert report["status"] == "INCOMPLETE"
    assert report["record_theorem_proved"] is False
    assert report["claimed_bound"] is None
    assert [row["kind"] for row in report["open_obligations"]] == [
        "persistent-9-9i-completion-state",
        "hard-episode-recurrence",
    ]
    witness = report["open_obligations"][0]
    assert witness["symbolic_slack"] == 92
    assert witness["physical_slack"] == -2910


def test_committed_status_regenerates_exactly() -> None:
    expected = json.loads((ROOT / "data" / "proof_status.json").read_text())
    assert build_report(ROOT) == expected


def test_status_cli_has_explicit_fail_closed_exit_contract() -> None:
    base = [sys.executable, str(ROOT / "src" / "verify_repository_status.py")]
    incomplete = subprocess.run(base, cwd=ROOT, check=False, capture_output=True)
    expected = subprocess.run(
        [*base, "--expect-incomplete"], cwd=ROOT, check=False, capture_output=True
    )
    assert incomplete.returncode == 2
    assert expected.returncode == 0
