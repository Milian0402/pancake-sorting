from __future__ import annotations

import shutil
import subprocess
from pathlib import Path

import pytest


ROOT = Path(__file__).resolve().parents[1]


def build_scanner(source: str, output: Path) -> Path:
    compiler = shutil.which("c++")
    if compiler is None:
        pytest.skip("a C++ compiler is required for native scanner tests")
    subprocess.run(
        [compiler, "-std=c++17", "-O2", str(ROOT / "src" / source), "-o", str(output)],
        check=True,
        capture_output=True,
        text=True,
    )
    return output


@pytest.fixture(scope="module")
def exhaustive_dihedral(tmp_path_factory: pytest.TempPathFactory) -> Path:
    return build_scanner(
        "exhaustive_dihedral.cpp",
        tmp_path_factory.mktemp("native-scanners") / "exhaustive_dihedral",
    )


@pytest.fixture(scope="module")
def compact_scan_hardlink_lengths(tmp_path_factory: pytest.TempPathFactory) -> Path:
    return build_scanner(
        "compact_scan_hardlink_lengths.cpp",
        tmp_path_factory.mktemp("native-scanners") / "compact_scan_hardlink_lengths",
    )


def test_exhaustive_scanner_does_not_confuse_potential_with_terminality(
    exhaustive_dihedral: Path,
) -> None:
    result = subprocess.run(
        [str(exhaustive_dihedral), "5", "2", "1", "5", "0", "1"],
        capture_output=True,
        text=True,
        timeout=30,
    )

    # The unique failing orbit contains (0, 2, 4, 1, 3). Its five singleton
    # runs happen to have the same potential as a terminal one-block state.
    fields = result.stdout.strip().splitlines()[-1].split(",")
    assert result.returncode == 1, result.stdout + result.stderr
    assert fields[8:] == ["1", "1"]


def test_compact_scanner_does_not_confuse_potential_with_terminality(
    compact_scan_hardlink_lengths: Path,
) -> None:
    result = subprocess.run(
        [
            str(compact_scan_hardlink_lengths),
            "3",
            "1",
            "5",
            "0",
            "1",
            "1",
            "1",
            "1",
            "1",
            "1",
        ],
        capture_output=True,
        text=True,
        timeout=30,
    )

    fields = result.stdout.strip().splitlines()[-1].split(",")
    assert result.returncode == 1, result.stdout + result.stderr
    assert fields[8:10] == ["10", "1"]
