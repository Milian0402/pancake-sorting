from __future__ import annotations

import json
import sys
from functools import lru_cache
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))

from compile_published_controller import compile_controller  # noqa: E402
from compile_published_ratio_graph import (  # noqa: E402
    compile_ratio_graph,
    summarize,
    write_tsv,
)
from verify_near_record_facet import (  # noqa: E402
    analyze_facet_ratio_graph,
    read_facet_ratio_graph,
)
from verify_near_record_ratio_proof import verify  # noqa: E402


@lru_cache(maxsize=1)
def compiled_rows():
    bundle = compile_controller(
        ROOT / "data" / "published_18_11_certificate.txt.gz"
    )
    return compile_ratio_graph(bundle)


def test_coarse_graph_is_complete_and_fail_closed() -> None:
    rows = compiled_rows()
    report = summarize(rows)
    assert report["states"] == 1
    assert report["outcomes"] == 2_295
    assert report["typed_induction_rules_omitted_from_recurrence"] == 1
    assert report["tight_outcomes"] == 558
    assert report["zero_surplus_positive_exposure_outcomes"] == 308
    assert report["tight_exit_top_visibility"] == {
        "anonymous_gap": 491,
        "singleton": 67,
    }
    assert report["tight_visible_root_case_evidence"] == {
        "1": 64,
        "2": 1,
        "3": 2,
        "none": 491,
    }
    assert report["tight_vector_census"] == [
        {
            "delta_blocks": -4,
            "delta_singletons": -2,
            "flips": 12,
            "count": 1,
        },
        {
            "delta_blocks": -2,
            "delta_singletons": -1,
            "flips": 6,
            "count": 302,
        },
        {
            "delta_blocks": -1,
            "delta_singletons": -6,
            "flips": 12,
            "count": 5,
        },
        {
            "delta_blocks": 1,
            "delta_singletons": -5,
            "flips": 6,
            "count": 250,
        },
    ]


def test_real_published_graph_returns_a_verified_zero_surplus_obstruction(
    tmp_path: Path,
) -> None:
    graph_path = tmp_path / "published_ratio_graph.tsv"
    write_tsv(compiled_rows(), graph_path)
    vertices, edges = read_facet_ratio_graph(graph_path)
    ratio_report = analyze_facet_ratio_graph(vertices, edges)
    assert ratio_report["baseline_feasible"]
    assert not ratio_report["zero_surplus_gate"]
    obstruction = ratio_report["zero_surplus_positive_exposure_cycle"]
    assert obstruction["published_surplus"] == 0
    assert obstruction["exposure"] in {11, 22}

    report_path = tmp_path / "published_ratio_report.json"
    report_path.write_text(json.dumps({"ratio_graph": ratio_report}) + "\n")
    independently_checked = verify(graph_path, report_path)
    assert independently_checked["status"] == (
        "zero-surplus positive-exposure obstruction verified"
    )
    assert independently_checked["obstruction_verified"]
