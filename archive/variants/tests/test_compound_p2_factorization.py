from __future__ import annotations

from compile_compound_p2_factorization import compile_report


def test_every_compound_deficit_exposes_an_ordinary_p2_half() -> None:
    report = compile_report(require_complete=True)
    assert report["status"] == "complete"
    assert report["compound_leaf_count"] == 6
    assert report["factored_leaf_count"] == 6
    assert report["failure_count"] == 0
    assert report["p1_vector"] == [1, -5, 6]
    assert report["p1_score"] == 0
    assert report["p2_vector"] == [-2, -1, 6]
    assert report["p2_score"] == 11
