from __future__ import annotations

import json
import sys
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))

from verify_near_record_facet import (  # noqa: E402
    analyze_facet_ratio_graph,
    read_facet_ratio_graph,
)
from verify_near_record_ratio_proof import verify  # noqa: E402


HEADER = "source\ttarget\tdelta_blocks\tdelta_singletons\tflips\n"


def make_report(tmp_path: Path, rows: str) -> tuple[Path, Path, dict]:
    graph = tmp_path / "graph.tsv"
    graph.write_text(HEADER + rows)
    vertices, edges = read_facet_ratio_graph(graph)
    payload = analyze_facet_ratio_graph(vertices, edges)
    report = tmp_path / "report.json"
    report.write_text(json.dumps({"ratio_graph": payload}, indent=2) + "\n")
    return graph, report, payload


def test_independent_verifier_accepts_exact_ratio_100_proof(
    tmp_path: Path,
) -> None:
    graph, report, _ = make_report(
        tmp_path,
        "slow\tslow\t0\t-1100\t1799\n"
        "fast\tfast\t-2\t-1\t5\n",
    )
    result = verify(graph, report)
    assert result == {
        "status": "near-record ratio proof verified",
        "states": 2,
        "edges": 2,
        "ratio": "100",
        "minimum_stable_integer_m": 100,
        "coefficient": "1799/1100",
        "proof_verified": True,
        "obstruction_verified": False,
    }


def test_independent_verifier_rejects_tampered_credit(tmp_path: Path) -> None:
    graph, report, payload = make_report(
        tmp_path,
        "slow\tslow\t0\t-1100\t1799\n"
        "fast\tfast\t-2\t-1\t5\n",
    )
    del payload["certificate"]["ratio_credit"]["slow"]
    report.write_text(json.dumps(payload))
    with pytest.raises(ValueError, match="does not cover every graph state"):
        verify(graph, report)


def test_independent_verifier_accepts_negative_baseline_obstruction(
    tmp_path: Path,
) -> None:
    graph, report, _ = make_report(tmp_path, "bad\tbad\t0\t0\t1\n")
    result = verify(graph, report)
    assert result["status"] == (
        "negative published-surplus obstruction verified"
    )
    assert result["obstruction_verified"]


def test_independent_verifier_accepts_zero_surplus_obstruction(
    tmp_path: Path,
) -> None:
    graph, report, _ = make_report(tmp_path, "p2\tp2\t-2\t-1\t6\n")
    result = verify(graph, report)
    assert result["status"] == (
        "zero-surplus positive-exposure obstruction verified"
    )
    assert result["obstruction_verified"]


def test_independent_verifier_accepts_zero_flip_cycle_obstruction(
    tmp_path: Path,
) -> None:
    graph, report, _ = make_report(
        tmp_path,
        "a\tb\t0\t0\t0\n"
        "b\ta\t0\t0\t0\n",
    )
    result = verify(graph, report)
    assert result["status"] == "zero-flip termination obstruction verified"
    assert result["ratio"] == "0"
    assert result["obstruction_verified"]
