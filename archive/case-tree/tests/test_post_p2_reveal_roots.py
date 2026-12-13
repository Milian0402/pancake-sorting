from __future__ import annotations

from pathlib import Path

from build_post_p2_reveal_roots import build
from cyclic_cases import parse_edges, parse_tokens, Case, validate


CERTIFICATE = Path("data/published_18_11_certificate.txt.gz")


def test_every_unresolved_controller_exit_has_a_physical_classification() -> None:
    rows, manifest = build(CERTIFICATE)
    assert manifest["deficient_groups"] == 252
    assert manifest["deficient_leaves"] == 308
    assert manifest["infeasible_groups"] == manifest["infeasible_leaves"] == 2
    assert manifest["typed_induction_roots"] == 0
    assert manifest["archive_component_descent"] == {
        "physical_leaves": 2295,
        "minimum_run_count_drop": 1,
        "maximum_run_count_drop": 7,
    }
    classified = {
        leaf
        for row in rows
        for use in row["uses"]
        if use["source_kind"] == "deficient_exit"
        for leaf in use["leaves"]
    }
    classified.update(
        leaf for row in manifest["infeasible"] for leaf in row["leaves"]
    )
    assert len(classified) == 308


def test_every_reveal_root_is_valid_and_top_anchored() -> None:
    rows, _manifest = build(CERTIFICATE)
    for row in rows:
        case = Case(
            parse_tokens(row["tokens"]),
            parse_edges(row["edges"]),
            row["marker"] == "cycle",
        )
        validate(case)
        assert case.tokens[0] is not None
        assert row["need_micro"] in {0, 704, 1408}


def test_known_hard_exit_has_all_three_top_gap_outcomes() -> None:
    rows, _manifest = build(CERTIFICATE)
    uses = [
        use
        for row in rows
        for use in row["uses"]
        if "9-1b-m-p" in use["leaves"]
    ]
    assert {use["variant"] for use in uses} == {
        "leading_gap_empty",
        "leading_gap_singleton",
        "leading_gap_block",
    }
