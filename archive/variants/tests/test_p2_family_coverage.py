from __future__ import annotations

from compile_p2_family_coverage import (
    EXPECTED_P2_LEAVES,
    EXPECTED_SECTION_COUNTS,
    OBSERVED_TEMPLATES,
    TEMPLATES,
    compile_report,
)


def test_every_ordinary_p2_leaf_refines_a_verified_template() -> None:
    report = compile_report(require_complete=True)
    assert report["status"] == "complete"
    assert report["p2_leaf_count"] == EXPECTED_P2_LEAVES == 302
    assert report["covered_leaf_count"] == EXPECTED_P2_LEAVES
    assert report["unmatched_leaf_count"] == 0
    assert report["section_counts"] == EXPECTED_SECTION_COUNTS
    assert set(report["template_counts"]) == set(TEMPLATES)
    assert set(report["observed_templates"]) == set(OBSERVED_TEMPLATES)
