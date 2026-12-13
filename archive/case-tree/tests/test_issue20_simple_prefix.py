from __future__ import annotations

import importlib.util
import json
import sys
from pathlib import Path
from types import ModuleType

ROOT = Path(__file__).resolve().parents[1]


def load_checker() -> ModuleType:
    path = ROOT / "src/verify_issue20_simple_prefix.py"
    spec = importlib.util.spec_from_file_location("issue20_simple_prefix_test", path)
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = module
    spec.loader.exec_module(module)
    return module


def test_exact_threshold_and_margins() -> None:
    check = load_checker()
    assert check.paying_margin(5) == -9
    assert check.paying_margin(6) == 3
    assert check.paying_margin(7) == 1
    assert check.paying_margin(8) == 13
    assert all(check.paying_margin(runs) >= 0 for runs in range(6, 1000))


def test_retained_range() -> None:
    check = load_checker()
    report = check.verify_range(128)
    assert report["first_paying_even_size"] == 6
    assert report["first_paying_odd_size"] == 7
    assert all(row["pays"] for row in report["rows"] if row["runs"] >= 6)


def test_retained_report_matches_committed_data() -> None:
    check = load_checker()
    actual = check.retained_report(check.verify_range(512))
    expected = json.loads(
        (ROOT / "data/issue20_simple_prefix.json").read_text(encoding="utf-8")
    )
    assert actual == expected
