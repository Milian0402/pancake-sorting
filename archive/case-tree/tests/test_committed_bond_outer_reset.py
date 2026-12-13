from __future__ import annotations

from verify_committed_bond_outer_reset import build_report


def test_commit_all_reset_wraps_every_nondeficient_physical_leaf():
    report = build_report(maximum_n=7)
    assert report["status"] == (
        "ordinary outer controller compatible with committed bonds"
    )
    assert report["small_state_reset"] == {
        "maximum_n": 7,
        "marked_states": 32920,
        "optional_commitments": 48986,
        "maximum_reset_drop": 10198,
    }
    assert report["archive"] == {
        "cases": 2296,
        "physical_cases": 2295,
        "induction_cases": 1,
        "transitions": 15915,
        "object_boundary_cuts": 15915,
        "whole_run_projections": 15915,
        "positive_physical_prefixes": 15915,
    }
    assert report["near_record_endpoint_scores"] == {
        "paying_physical_leaves": 1987,
        "deficient_physical_leaves": 308,
        "positive_score_counts": {"11": 307, "22": 1},
        "maximum_deficit": 22,
    }
