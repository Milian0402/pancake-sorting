from __future__ import annotations

import importlib.util
import subprocess
import sys
from pathlib import Path
from types import ModuleType

ROOT = Path(__file__).resolve().parents[1]


def load_checker() -> ModuleType:
    path = ROOT / "src/verify_issue20_breakpoint_simple.py"
    spec = importlib.util.spec_from_file_location("issue20_breakpoint_simple_test", path)
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = module
    spec.loader.exec_module(module)
    return module


def test_breakpoint_cycle_definition_and_simple_bound() -> None:
    check = load_checker()
    for blocks in range(2, 7):
        identity = tuple(range(1, blocks + 1))
        assert check.breakpoint_cycle_lengths(identity) == (1,) * (blocks + 1)
        assert check.is_simple(identity)
        assert check.simple_distance_upper_bound(identity) == 0

    report = check.verify_simple_formula(5)
    assert report["signed_states"] == 4280
    assert report["simple_states"] > 0
    assert report["contracted_simple_states"] > 0
    assert report["exact_distance_checks"] == report["simple_states"]


def test_arbitrary_size_payment_algebra() -> None:
    check = load_checker()
    for blocks in range(6, 300):
        for hard in (0, blocks // 2, blocks - 1):
            distance, budget = check.simple_payment_bound(blocks, hard)
            assert distance <= budget


def test_small_all_block_base_cases() -> None:
    check = load_checker()
    rows = check.verify_base_cases(5)
    assert [row.maximum_cyclic_distance for row in rows] == [1, 3, 5, 7]
    assert all(row.failures == 0 for row in rows)
    assert [row.minimum_issue20_slack for row in rows] == [1, 1, 0, 0]

    # The physical atom lengths can change H. Check the complete finite maxima
    # against the smallest possible budget, attained at H=B-1.
    for row in rows:
        worst_h_budget = check.issue20_terminal_budget(
            row.blocks,
            row.blocks - 1,
        )
        assert row.maximum_cyclic_distance <= worst_h_budget


def test_linear_extraction_counterexample(tmp_path: Path) -> None:
    source = ROOT / "src/issue20_linear_extraction.cpp"
    binary = tmp_path / "issue20_linear_extraction"
    build = subprocess.run(
        [
            "c++",
            "-std=c++20",
            "-O2",
            "-Wall",
            "-Wextra",
            "-Wpedantic",
            "-Wconversion",
            "-Wshadow",
            "-Werror",
            str(source),
            "-o",
            str(binary),
        ],
        text=True,
        capture_output=True,
        check=False,
    )
    assert build.returncode == 0, build.stderr
    run = subprocess.run(
        [str(binary), "5"],
        text=True,
        capture_output=True,
        check=False,
    )
    assert run.returncode == 0, run.stderr
    assert "5\t46080\t8\t9\t312" in run.stdout
    assert "1,-2,-3,-4,-5,6" in run.stdout
