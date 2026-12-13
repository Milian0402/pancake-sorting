from __future__ import annotations

import shutil
import subprocess
from pathlib import Path

import pytest


ROOT = Path(__file__).resolve().parents[1]


def test_q4_whole_cycle_audit(tmp_path: Path) -> None:
    compiler = shutil.which("c++")
    if compiler is None:
        pytest.skip("a C++ compiler is required for native Hunter-cell tests")

    binary = tmp_path / "hunter_two_pair_cells_exact"
    subprocess.run(
        [
            compiler,
            "-std=c++20",
            "-O2",
            str(ROOT / "src" / "hunter_two_pair_cells_exact.cpp"),
            "-o",
            str(binary),
        ],
        check=True,
        capture_output=True,
        text=True,
    )
    result = subprocess.run(
        [str(binary), "4"],
        check=True,
        capture_output=True,
        text=True,
        timeout=10,
    )

    lines = result.stdout.strip().splitlines()
    assert len(lines) == 11
    header = lines[0].split("\t")
    rows = [dict(zip(header, line.split("\t"), strict=True)) for line in lines[1:]]
    assert {row["complete_states"] for row in rows} == {"645120"}
    assert {row["worst"] for row in rows} == {"10"}
    assert {row["slack"] for row in rows} == {"2"}
