from __future__ import annotations

import json
import sys
from functools import lru_cache
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
SRC = ROOT / "src"
if str(SRC) not in sys.path:
    sys.path.insert(0, str(SRC))

from audit_case3_obstruction_replacements import collect_case3_replacement_audit
from compile_published_controller import compile_controller
from compile_repaired_root_case_ratio_graph import (
    compile_repaired_graph,
    exact_target_frontier,
    summarize,
    write_tsv,
)
from verify_case3_obstruction_replacements import verify as verify_replacements
from verify_near_record_facet import (
    analyze_facet_ratio_graph,
    read_facet_ratio_graph,
)
from verify_near_record_ratio_proof import verify as verify_ratio_proof
from verify_repaired_root_case_ratio_graph import verify as verify_repaired_graph


CERTIFICATE = ROOT / "data/published_18_11_certificate.txt.gz"


@lru_cache(maxsize=1)
def repaired_rows():
    return compile_repaired_graph(compile_controller(CERTIFICATE), CERTIFICATE)


def test_two_flip_replacements_close_both_exact_case3_loops() -> None:
    audit = collect_case3_replacement_audit(CERTIFICATE)
    assert audit.complete
    assert audit.replacement_count == 2
    assert audit.total_flips == 4
    assert audit.minimum_published_surplus == 2
    assert audit.minimum_near_record_gain == 195
    assert audit.maximum_exposure_to_surplus_ratio == "5/2"
    assert audit.arbitrary_spectators_proved
    assert [row.cuts for row in audit.replacements] == [(10, 11), (8, 9)]
    assert all(
        (row.delta_blocks, row.delta_singletons, row.flips, row.exposure)
        == (-1, 0, 2, 5)
        for row in audit.replacements
    )
    assert all(row.cut_gap_forced_positive for row in audit.replacements)
    assert all(
        row.first_junction_gap_branches
        == (
            "positive_nonmerge",
            "positive_singleton_merge",
            "positive_block_merge",
        )
        for row in audit.replacements
    )

    independent = verify_replacements(CERTIFICATE)
    assert independent["verified"]
    assert independent["arbitrary_spectators_proved"]


def test_repaired_graph_separates_exact_frontier_from_hidden_targets() -> None:
    report = summarize(repaired_rows())
    assert report["status"] == (
        "exact visible P2 loops repaired; hidden-target quotient still open"
    )
    assert report["full_edges"] == 18_280
    assert report["full_graph_status"] == (
        "rejected: zero-surplus positive-exposure cycle"
    )
    assert report["replacement_leaves"] == ["3-3a-o", "3-3h-j"]
    assert report["exact_target_frontier_edges"] == 274
    assert report["exact_target_frontier_maximum_ratio"] == "8"
    assert report["exact_target_frontier_minimum_stable_m"] == 60
    assert report["exact_target_frontier_coefficient"] == "1079/660"
    assert report["unproved_target_edges"] == 18_006


def test_repaired_graph_and_frontier_verify_independently(tmp_path: Path) -> None:
    full_graph = tmp_path / "repaired_root_case_graph.tsv"
    exact_graph = tmp_path / "repaired_exact_frontier.tsv"
    write_tsv(repaired_rows(), full_graph)
    write_tsv(exact_target_frontier(repaired_rows()), exact_graph)

    graph_report = verify_repaired_graph(full_graph, exact_graph, CERTIFICATE)
    assert graph_report["verified"]
    assert graph_report["full_edges"] == 18_280
    assert graph_report["exact_target_frontier_edges"] == 274

    vertices, edges = read_facet_ratio_graph(exact_graph)
    ratio = analyze_facet_ratio_graph(vertices, edges)
    assert ratio["proof_ready"]
    assert ratio["maximum_positive_cycle_ratio"] == "8"
    assert ratio["minimum_stable_integer_m"] == 60
    assert ratio["coefficient_at_minimum_stable_m"] == "1079/660"

    ratio_report = tmp_path / "repaired_exact_frontier_report.json"
    ratio_report.write_text(json.dumps({"ratio_graph": ratio}) + "\n")
    checked = verify_ratio_proof(exact_graph, ratio_report)
    assert checked["proof_verified"]
    assert checked["coefficient"] == "1079/660"
