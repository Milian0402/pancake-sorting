from __future__ import annotations

import importlib.util
import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
MODULE_PATH = ROOT / "src" / "verify_committed_bond_exact_returns.py"
DATA_PATH = ROOT / "data" / "committed_bond_exact_returns.json"
SPEC = importlib.util.spec_from_file_location("verify_committed_bond_exact_returns", MODULE_PATH)
assert SPEC is not None and SPEC.loader is not None
MODULE = importlib.util.module_from_spec(SPEC)
sys.modules[SPEC.name] = MODULE
SPEC.loader.exec_module(MODULE)


def test_two_exact_returns_use_the_same_committed_potential() -> None:
    report = MODULE.build_report()
    assert report == json.loads(DATA_PATH.read_text(encoding="utf-8"))
    assert report["stage_gains"] == [-11, -11]
    assert report["total_return_debt"] == 22
    assert report["no_committed_bond_split"] is True
