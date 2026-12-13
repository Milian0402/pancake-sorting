from __future__ import annotations

import shutil
import subprocess
from pathlib import Path

import pytest


ROOT = Path(__file__).resolve().parents[1]


def test_one_peel_geometry_and_smoke_census(tmp_path: Path) -> None:
    compiler = shutil.which("c++")
    if compiler is None:
        pytest.skip("a C++ compiler is required for the one-peel audit")

    binary = tmp_path / "check_one_peel_route"
    subprocess.run(
        [
            compiler,
            "-std=c++17",
            "-O2",
            str(ROOT / "src" / "check_one_peel_route.cpp"),
            "-o",
            str(binary),
        ],
        check=True,
        capture_output=True,
        text=True,
    )
    result = subprocess.run(
        [str(binary), "--smoke"],
        check=True,
        capture_output=True,
        text=True,
        timeout=30,
    )

    assert "1\t27\t27\t27\t-504" in result.stdout
    assert "2\t557\t572\t557\t-401" in result.stdout
    assert "3\t9922\t10472\t9922\t-905" in result.stdout
    assert result.stdout.rstrip().endswith("status\tsmoke_pass")
