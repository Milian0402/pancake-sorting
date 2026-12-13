from __future__ import annotations

import importlib.util
import itertools
import subprocess
import sys
from pathlib import Path
from types import ModuleType

ROOT = Path(__file__).resolve().parents[1]


def load_checker() -> ModuleType:
    path = ROOT / "src/check_issue20_state_potential.py"
    spec = importlib.util.spec_from_file_location("issue20_state_potential_test", path)
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = module
    spec.loader.exec_module(module)
    return module


def test_state_potential_identity_envelope_and_opening() -> None:
    check = load_checker()
    for size in range(4, 8):
        for state in itertools.permutations(range(size)):
            value = check.features(state)
            assert check.state_potential(value) == check.relation_to_original(value)
            assert check.state_potential(value) <= 30 * size + 66
            if value.no_block:
                _, after, drop = check.opening_move(state)
                assert check.features(after).block == 1
                assert drop >= 75
            if value.singleton == 0 and value.block == 1:
                assert check.state_potential(value) == -113


def test_direct_coverage_and_all_block_bound() -> None:
    check = load_checker()
    report = check.audit(max_n=7, max_depth=10, max_amano_blocks=12)
    assert [row["closing_depth"] for row in report["direct"]] == [1, 3, 3, 5]
    assert all(row["all_block"]["min_slack"] >= 0 for row in report["direct"])
    assert report["amano"]["surplus"] == 123


def test_amano_generic_cells_pay_without_queue_state() -> None:
    check = load_checker()
    result = check.check_amano(20)
    assert result["generic_cells"] == sum(
        blocks // 2 - 2 for blocks in range(4, 21, 2)
    )
    assert result["surplus"] == 123


def test_strict_cpp_quotient_and_all_block_audit(tmp_path: Path) -> None:
    source = ROOT / "src/issue20_state_potential.cpp"
    binary = tmp_path / "issue20_state_potential"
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
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        check=False,
    )
    assert build.returncode == 0, build.stderr

    run = subprocess.run(
        [str(binary), "8", "10", "--all-block"],
        text=True,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        check=False,
    )
    assert run.returncode == 0, (run.stdout, run.stderr)
    assert (
        "coverage,n=8,orbits=2520,represented=40320,closing_depth=6,"
        "failures=0"
    ) in run.stdout
    assert (
        "all_block,n=8,orbits=64,represented=1024,max_distance=5,"
        "min_slack=2,equality=0,failures=0"
    ) in run.stdout
