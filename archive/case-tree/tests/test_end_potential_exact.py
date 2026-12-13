from __future__ import annotations

import shutil
import subprocess
from pathlib import Path

import pytest


ROOT = Path(__file__).resolve().parents[1]


def test_explicit_depth_cap_is_complete_through_that_depth(tmp_path: Path) -> None:
    compiler = shutil.which("c++")
    if compiler is None:
        pytest.skip("a C++ compiler is required for native exact-search tests")
    binary = tmp_path / "end_potential_exact"
    subprocess.run(
        [
            compiler,
            "-std=c++20",
            "-O2",
            str(ROOT / "src" / "end_potential_exact.cpp"),
            "-o",
            str(binary),
        ],
        check=True,
        capture_output=True,
        text=True,
    )
    cases = tmp_path / "cases.tsv"
    cases.write_text(
        "id\tparents\ttokens\tedges\tmarker\n"
        "guard\t\t0,1;2,3;4,4;5,6;7,8;9,9;g\t1-4,3-9\t\n",
        encoding="utf-8",
    )

    def search(depth: int, order: str = "bfs") -> list[str]:
        results = tmp_path / f"results-{depth}-{order}.tsv"
        completed = subprocess.run(
            [
                str(binary),
                str(cases),
                str(results),
                "--singleton",
                "1799",
                "--block",
                "2395",
                "--end-credit",
                "0",
                "--flip-cost",
                "1100",
                "--maximum-depth",
                str(depth),
                "--search-order",
                order,
                "--threads",
                "1",
            ],
            check=False,
            capture_output=True,
            text=True,
            timeout=10,
        )
        assert completed.returncode == 0, completed.stderr
        return results.read_text(encoding="utf-8").splitlines()[1].split("\t")

    assert search(2)[1] == "unresolved"
    assert search(2, "best")[1] == "unresolved"
    passing = search(3)
    assert passing[1:4] == ["pass", "3", "1,2,4"]
    best_passing = search(3, "best")
    assert best_passing[1] == "pass"
    assert int(best_passing[2]) <= 3
