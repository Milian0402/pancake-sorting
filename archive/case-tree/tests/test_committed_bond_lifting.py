from __future__ import annotations

import importlib.util
import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
MODULE_PATH = ROOT / "src" / "verify_committed_bond_lifting.py"
SUMMARY_PATH = ROOT / "data" / "committed_bond_lifting_summary.json"
SPEC = importlib.util.spec_from_file_location("verify_committed_bond_lifting", MODULE_PATH)
assert SPEC is not None and SPEC.loader is not None
MODULE = importlib.util.module_from_spec(SPEC)
sys.modules[SPEC.name] = MODULE
SPEC.loader.exec_module(MODULE)


def test_committed_bond_lifting_witness() -> None:
    report = MODULE.build_report(maximum_n=6)
    expected = json.loads(SUMMARY_PATH.read_text(encoding="utf-8"))
    assert report == expected

    witness = report["exact_double_0"]
    assert report["status"] == "committed-bond lifting witness verified"
    assert witness["target_completions"] == 8
    assert witness["marked_gain_min"] == witness["marked_gain_max"] == 92
    assert witness["maximal_run_gain_min"] == -2910
    assert witness["maximal_run_blockers"] == 3
    assert witness["displayed_counterexample"]["discrepancy"] == 3002
    assert report["two_return_batch"]["net_margin_micro"] == 4472
    assert report["gap_transport"] == {
        "materializations": 304,
        "replayed_steps": 2128,
        "empty_nonempty_patterns": 256,
        "multi_run_patterns": 48,
        "conditionally_trivial_steps": 0,
    }
    assert report["trivial_cut_transport"] == {
        "object_states": 77,
        "checked_prefixes": 77,
        "free_commitments": 21,
    }
