from __future__ import annotations

import csv
import json
import sys
from functools import lru_cache
from pathlib import Path

import pytest


ROOT = Path(__file__).resolve().parents[1]
SRC = ROOT / "src"
if str(SRC) not in sys.path:
    sys.path.insert(0, str(SRC))

from compile_published_controller import compile_controller
from compile_root_case_ratio_graph import (
    compile_root_case_graph,
    summarize,
    write_tsv,
)
from verify_near_record_facet import (
    analyze_facet_ratio_graph,
    read_facet_ratio_graph,
)
from verify_near_record_ratio_proof import verify as verify_ratio_result
from verify_root_case_ratio_graph import verify as verify_root_case_graph


CERTIFICATE = ROOT / "data/published_18_11_certificate.txt.gz"


@lru_cache(maxsize=1)
def rows():
    return compile_root_case_graph(compile_controller(CERTIFICATE))


def test_nine_case_quotient_is_complete_and_has_exact_self_loops() -> None:
    report = summarize(rows())

    assert report == {
        "status": "nine-root-case quotient rejected by exact P2 self-loop",
        "states": 9,
        "physical_leaves": 2_295,
        "edges": 18_264,
        "tight_edges": 4_486,
        "target_basis_edges": {
            "block_top_overapprox": 162,
            "hidden_top_overapprox": 17_775,
            "singleton_top_overapprox": 51,
            "visible_exact": 276,
        },
        "exact_visible_target_edges": 276,
        "exact_zero_surplus_positive_exposure_self_loops": [
            {
                "leaf": "3-3a-o",
                "mode": "case-3",
                "published_surplus": 0,
                "exposure": 11,
            },
            {
                "leaf": "3-3h-j",
                "mode": "case-3",
                "published_surplus": 0,
                "exposure": 11,
            },
        ],
        "proof_boundary": (
            "root-case state alone is too coarse; attachment state or a "
            "replacement action is required"
        ),
    }


def test_graph_and_ratio_obstruction_verify_independently(tmp_path: Path) -> None:
    graph = tmp_path / "root_case_ratio_graph.tsv"
    write_tsv(rows(), graph)

    graph_report = verify_root_case_graph(graph, CERTIFICATE)
    assert graph_report["verified"]
    assert graph_report["exact_obstruction_leaves"] == ["3-3a-o", "3-3h-j"]

    vertices, edges = read_facet_ratio_graph(graph)
    ratio = analyze_facet_ratio_graph(vertices, edges)
    assert ratio["baseline_feasible"]
    assert not ratio["zero_surplus_gate"]
    assert not ratio["proof_ready"]
    obstruction = ratio["zero_surplus_positive_exposure_cycle"]
    assert obstruction["states"] == ["case-3", "case-3"]
    assert obstruction["published_surplus"] == 0
    assert obstruction["exposure"] == 11
    assert rows()[obstruction["edges"][0]].exact_obstruction

    report = tmp_path / "root_case_ratio_report.json"
    report.write_text(json.dumps({"ratio_graph": ratio}) + "\n")
    checked = verify_ratio_result(graph, report)
    assert checked["obstruction_verified"]


def test_independent_verifier_rejects_a_missing_target(tmp_path: Path) -> None:
    graph = tmp_path / "root_case_ratio_graph.tsv"
    write_tsv(rows(), graph)
    with graph.open(newline="", encoding="utf-8") as handle:
        reader = csv.DictReader(handle, delimiter="\t")
        fieldnames = reader.fieldnames
        assert fieldnames is not None
        graph_rows = list(reader)
    graph_rows.pop(0)
    with graph.open("w", newline="", encoding="utf-8") as handle:
        writer = csv.DictWriter(handle, fieldnames=fieldnames, delimiter="\t")
        writer.writeheader()
        writer.writerows(graph_rows)
    with pytest.raises(ValueError, match="edge census"):
        verify_root_case_graph(graph, CERTIFICATE)
