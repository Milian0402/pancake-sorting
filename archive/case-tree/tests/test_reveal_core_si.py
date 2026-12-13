from __future__ import annotations

import shutil
import subprocess
from pathlib import Path

import pytest


ROOT = Path(__file__).resolve().parents[1]


def test_strategy_iteration_closes_and_verifies_a_certificate(
    tmp_path: Path,
) -> None:
    compiler = shutil.which("c++")
    if compiler is None:
        pytest.skip("a C++ compiler is required for native reveal-core tests")

    binary = tmp_path / "reveal_core"
    subprocess.run(
        [
            compiler,
            "-std=c++20",
            "-O2",
            str(ROOT / "src" / "reveal_core.cpp"),
            "-o",
            str(binary),
        ],
        check=True,
        capture_output=True,
        text=True,
    )
    certificate = tmp_path / "certificate.tsv"
    result = subprocess.run(
        [
            str(binary),
            "lazy",
            "2",
            "3",
            "1",
            "3",
            "16",
            "100000",
            "2048",
            "-",
            str(certificate),
            "clean",
            "si",
        ],
        check=False,
        capture_output=True,
        text=True,
        timeout=10,
    )

    assert result.returncode == 0, result.stderr
    assert '"verdict": "feasible"' in result.stdout
    assert certificate.exists()

    verified = subprocess.run(
        [
            "python3",
            str(ROOT / "src" / "verify_reveal_game.py"),
            "--singleton",
            "2",
            "--block",
            "3",
            "--flip-cost",
            "1",
            "--scale",
            "64",
            "--clean",
            str(certificate),
        ],
        check=False,
        capture_output=True,
        text=True,
        timeout=10,
    )
    assert verified.returncode == 0, verified.stderr
    assert '"ratio": "2/1"' in verified.stdout


def test_strategy_iteration_rejects_a_known_infeasible_gate(
    tmp_path: Path,
) -> None:
    compiler = shutil.which("c++")
    if compiler is None:
        pytest.skip("a C++ compiler is required for native reveal-core tests")

    binary = tmp_path / "reveal_core"
    subprocess.run(
        [
            compiler,
            "-std=c++20",
            "-O2",
            str(ROOT / "src" / "reveal_core.cpp"),
            "-o",
            str(binary),
        ],
        check=True,
        capture_output=True,
        text=True,
    )
    certificate = tmp_path / "must-not-exist.tsv"
    result = subprocess.run(
        [
            str(binary),
            "lazy",
            "3",
            "4",
            "2",
            "2",
            "16",
            "100000",
            "2048",
            "-",
            str(certificate),
            "clean",
            "si",
        ],
        check=False,
        capture_output=True,
        text=True,
        timeout=10,
    )
    assert result.returncode == 1, result.stderr
    assert '"verdict": "infeasible"' in result.stdout
    assert not certificate.exists()


def test_local_prober_emits_its_winning_policy(tmp_path: Path) -> None:
    compiler = shutil.which("c++")
    if compiler is None:
        pytest.skip("a C++ compiler is required for native reveal-core tests")

    binary = tmp_path / "reveal_core"
    subprocess.run(
        [
            compiler,
            "-std=c++20",
            "-O2",
            str(ROOT / "src" / "reveal_core.cpp"),
            "-o",
            str(binary),
        ],
        check=True,
        capture_output=True,
        text=True,
    )
    cases = tmp_path / "guard.tsv"
    cases.write_text(
        "id\ttokens\tedges\tmarker\n"
        "guard\t0,1;2,3;4,4;5,6;7,8;9,9;g\t1-4,3-9\t\n",
        encoding="utf-8",
    )
    result = subprocess.run(
        [
            str(binary),
            "local",
            "1799",
            "2395",
            "1100",
            "8",
            "3",
            "1000000",
            "2",
            "0",
            str(cases),
            "256",
            "none",
            "emit",
        ],
        check=False,
        capture_output=True,
        text=True,
        timeout=10,
    )
    assert result.returncode == 0, result.stderr
    assert "guard\tpayable" in result.stdout
    assert "LOCAL_NODE\t0" in result.stdout
    assert "LOCAL_EDGE\t0" in result.stdout
    assert "LOCAL_LEAF\t" in result.stdout
    assert "LOCAL_POLICY\t" in result.stdout


def test_local_prober_reads_a_fail_closed_need_from_each_row(tmp_path: Path) -> None:
    compiler = shutil.which("c++")
    if compiler is None:
        pytest.skip("a C++ compiler is required for native reveal-core tests")

    binary = tmp_path / "reveal_core"
    subprocess.run(
        [
            compiler,
            "-std=c++20",
            "-O2",
            str(ROOT / "src" / "reveal_core.cpp"),
            "-o",
            str(binary),
        ],
        check=True,
        capture_output=True,
        text=True,
    )
    cases = tmp_path / "row-needs.tsv"
    cases.write_text(
        "id\ttokens\tedges\tmarker\tneed_micro\n"
        "pays\t0,0;1,1;g\t0-1\t\t0\n"
        "fails\t0,0;1,1;g\t0-1\t\t1000000000\n",
        encoding="utf-8",
    )
    result = subprocess.run(
        [
            str(binary),
            "local",
            "1799",
            "2395",
            "1100",
            "4",
            "1",
            "1000",
            "0",
            "row",
            str(cases),
            "64",
            "none",
        ],
        check=False,
        capture_output=True,
        text=True,
        timeout=10,
    )
    assert result.returncode == 0, result.stderr
    assert "pays\tpayable\t0" in result.stdout
    assert "fails\tdeficit\t1000000000" in result.stdout


def test_local_terminal_escape_is_explicit_and_emitted(tmp_path: Path) -> None:
    compiler = shutil.which("c++")
    if compiler is None:
        pytest.skip("a C++ compiler is required for native reveal-core tests")

    binary = tmp_path / "reveal_core"
    subprocess.run(
        [
            compiler,
            "-std=c++20",
            "-O2",
            str(ROOT / "src" / "reveal_core.cpp"),
            "-o",
            str(binary),
        ],
        check=True,
        capture_output=True,
        text=True,
    )
    cases = tmp_path / "terminal.tsv"
    cases.write_text(
        "id\ttokens\tedges\tmarker\tneed_micro\n"
        "terminal\t0,1\t\t\t1000000000\n",
        encoding="utf-8",
    )
    result = subprocess.run(
        [
            str(binary),
            "local",
            "1799",
            "2395",
            "1100",
            "4",
            "0",
            "100",
            "1",
            "row",
            str(cases),
            "64",
            "none",
            "terminal",
            "emit",
        ],
        check=False,
        capture_output=True,
        text=True,
        timeout=10,
    )
    assert result.returncode == 0, result.stderr
    assert "terminal\tpayable\t1000000000" in result.stdout
    assert "LOCAL_TERMINAL\t0" in result.stdout


def test_local_value_search_agrees_on_a_small_paying_and_deficit_pair(
    tmp_path: Path,
) -> None:
    compiler = shutil.which("c++")
    if compiler is None:
        pytest.skip("a C++ compiler is required for native reveal-core tests")

    binary = tmp_path / "reveal_core"
    subprocess.run(
        [
            compiler,
            "-std=c++20",
            "-O2",
            str(ROOT / "src" / "reveal_core.cpp"),
            "-o",
            str(binary),
        ],
        check=True,
        capture_output=True,
        text=True,
    )
    cases = tmp_path / "values.tsv"
    cases.write_text(
        "id\ttokens\tedges\tmarker\tneed_micro\n"
        "pays\t0,0;1,1;g\t0-1\t\t0\n"
        "fails\t0,0;1,1;g\t0-1\t\t1000000000\n",
        encoding="utf-8",
    )
    common = [
        str(binary),
        "local",
        "1799",
        "2395",
        "1100",
        "4",
        "1",
        "10000",
        "0",
        "row",
        str(cases),
        "64",
        "none",
    ]
    threshold = subprocess.run(
        common,
        check=True,
        capture_output=True,
        text=True,
        timeout=10,
    )
    values = subprocess.run(
        common + ["value"],
        check=True,
        capture_output=True,
        text=True,
        timeout=10,
    )
    threshold_verdicts = [line.split("\t")[:2] for line in threshold.stdout.splitlines()]
    value_verdicts = [line.split("\t")[:2] for line in values.stdout.splitlines()]
    assert value_verdicts == threshold_verdicts
