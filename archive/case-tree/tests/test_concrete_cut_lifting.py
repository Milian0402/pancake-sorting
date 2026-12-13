from __future__ import annotations

import sys
from pathlib import Path

import pytest


ROOT = Path(__file__).resolve().parents[1]
SRC = ROOT / "src"
if str(SRC) not in sys.path:
    sys.path.insert(0, str(SRC))

from audit_concrete_cut_lifting import (  # noqa: E402
    collect_cut_lift_audit,
    lifted_projection,
    named_boundary_is_mergeable,
    split_cut,
)
from verify_concrete_cut_lifting import verify  # noqa: E402


def test_every_archived_cut_lifts_to_a_maximal_run_boundary() -> None:
    audit = collect_cut_lift_audit()
    assert audit.transition_count == 15_915
    assert audit.nonempty_prefix_count == 15_915
    assert audit.collapsed_source_state_count == 15_915
    assert audit.object_boundary_count == 15_915
    assert audit.projection_count == 15_915
    assert audit.fully_named_junction_count == 11_217
    assert audit.spectator_sensitive_junction_count == 4_698
    assert audit.leading_gap_count == 3_432
    assert audit.below_cut_gap_count == 4_393
    assert audit.anonymous_endpoint_count == 77
    assert audit.failures == ()
    assert audit.complete


def test_independent_cut_lift_verifier_matches_the_census() -> None:
    report = verify()
    assert report["verified"] is True
    assert report["maximal_run_boundary_cuts"] == 15_915
    assert report["fully_named_junctions"] == 11_217
    assert report["spectator_sensitive_junctions"] == 4_698


def test_bar_replaces_an_object_separator() -> None:
    prefix, suffix = split_cut("_ A~B C|~D E _")
    assert prefix == ("_", "A~B", "C")
    assert suffix == ("~D", "E", "_")
    assert lifted_projection(prefix, suffix) == "CB~A_~DE_"


def test_preexisting_named_merge_is_not_a_maximal_run_boundary() -> None:
    assert named_boundary_is_mergeable("A", "B")
    assert not named_boundary_is_mergeable("A", "C")
    assert not named_boundary_is_mergeable("A~", "B")


@pytest.mark.parametrize("state", ["|A B", "A B|", "AB|C"])
def test_malformed_or_empty_cuts_are_rejected(state: str) -> None:
    with pytest.raises(ValueError):
        split_cut(state)
