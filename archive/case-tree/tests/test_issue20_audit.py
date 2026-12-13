from __future__ import annotations

import importlib.util
import shutil
import subprocess
import sys
from pathlib import Path
from types import ModuleType

import pytest


ROOT = Path(__file__).resolve().parents[1]


def load_module(name: str, path: Path) -> ModuleType:
    spec = importlib.util.spec_from_file_location(name, path)
    assert spec and spec.loader
    module = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = module
    spec.loader.exec_module(module)
    return module


def test_local_flip_ledger_and_boundary_formulas() -> None:
    audit = load_module("issue20_local_audit_test", ROOT / "src/issue20_local_audit.py")
    result = audit.audit_local(6)
    assert result["permutations"] == 864
    assert result["boundary_formula_checks"] > 0
    assert result["opening_states"] > 0


def test_post_opening_charging_witness() -> None:
    audit = load_module("issue20_local_audit_witness", ROOT / "src/issue20_local_audit.py")
    witness = audit.post_opening_counterexample()
    assert witness["drops"] == (0, 29)
    assert witness["surplus"] == 1


def test_short_witness_search_reproduces_required_ledger() -> None:
    search = load_module(
        "issue20_short_charge_test", ROOT / "src/search_issue20_short_charge.py"
    )
    witness = search.find_witness(max_n=7, required_raw=15, required_kappa=14)
    assert witness is not None
    assert witness["n"] == 7
    assert witness["raw_drop"] == 15
    assert witness["correction_drop"] == 14


def test_retained_n11_kernel_replays(tmp_path: Path) -> None:
    verifier = load_module(
        "issue20_kernel_verifier_test", ROOT / "src/verify_issue20_kernel.py"
    )
    summary = verifier.replay_kernel(
        ROOT / "data/issue20_n11_kernel.tsv",
        tmp_path / "replay.tsv",
        tmp_path / "summary.json",
    )
    assert summary["kernel_count"] == 6
    assert summary["all_zero_slack"] is True
    assert summary["all_terminal"] is True


def test_target_dihedral_scanner_builds_and_closes_n8(tmp_path: Path) -> None:
    compiler = shutil.which("c++")
    if compiler is None:
        pytest.skip("a C++ compiler is required for the issue #20 scanner test")

    binary = tmp_path / "issue20_frontier"
    subprocess.run(
        [
            compiler,
            "-std=c++20",
            "-O2",
            "-Wall",
            "-Wextra",
            "-Wpedantic",
            "-Wconversion",
            "-Wshadow",
            "-Werror",
            str(ROOT / "src/issue20_frontier.cpp"),
            "-o",
            str(binary),
        ],
        check=True,
        capture_output=True,
        text=True,
    )
    result = subprocess.run(
        [str(binary), "8", "8"],
        check=False,
        capture_output=True,
        text=True,
        timeout=30,
    )

    assert result.returncode == 0, result.stdout + result.stderr
    assert result.stdout.strip() == (
        "n=8 orbits=2520 represented=40320 closing_depth=7 "
        "failures=0 last_closing=6 last_closing_equal=0"
    )
