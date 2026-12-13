from __future__ import annotations

import json
from pathlib import Path
import subprocess
import sys

from verify_persistent_9_9i_completion_obstruction import (
    EXPECTED_ACTUAL_BATCH_MARGIN_MICRO,
    EXPECTED_ACTUAL_SLACK,
    EXPECTED_HIDDEN_INITIAL_DEBIT,
    EXPECTED_PHYSICAL_CUTS,
    EXPECTED_SYMBOLIC_SLACK,
    verify,
)

ROOT = Path(__file__).resolve().parents[1]


def test_legal_completion_refutes_the_coarse_certificate() -> None:
    report = verify(ROOT / "data")
    assert report["status"] == "counterexample"
    assert tuple(report["physical_cuts"]) == EXPECTED_PHYSICAL_CUTS
    assert report["symbolic_slack"] == EXPECTED_SYMBOLIC_SLACK == 92
    assert report["hidden_initial_debit"] == EXPECTED_HIDDEN_INITIAL_DEBIT == 3002
    assert report["actual_slack"] == EXPECTED_ACTUAL_SLACK == -2910
    assert report["actual_batch_margin_micro"] == EXPECTED_ACTUAL_BATCH_MARGIN_MICRO
    assert report["symbolic_batch_margin_micro"] > 0
    assert report["actual_batch_margin_micro"] < 0


def test_committed_counterexample_regenerates_exactly() -> None:
    expected = json.loads(
        (ROOT / "data" / "persistent_9_9i_completion_counterexample.json").read_text()
    )
    assert verify(ROOT / "data") == expected


def test_standalone_cli() -> None:
    completed = subprocess.run(
        [
            sys.executable,
            str(ROOT / "src" / "verify_persistent_9_9i_completion_obstruction.py"),
            "--data-dir",
            str(ROOT / "data"),
        ],
        text=True,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        check=False,
    )
    assert completed.returncode == 0, completed.stdout
    report = json.loads(completed.stdout)
    assert report["mode_id"] == "exact-double-0"
    assert report["completion_edges"] == [[2, 3], [7, 8], [10, 12]]
