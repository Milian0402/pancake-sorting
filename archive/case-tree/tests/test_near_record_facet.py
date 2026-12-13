from __future__ import annotations

import json
import sys
from fractions import Fraction
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))

from verify_near_record_facet import (  # noqa: E402
    FAST_P2,
    P1,
    P1_PLUS_P2,
    P2,
    Q7,
    TWO_P2,
    analyze_facet_ratio_graph,
    audit_archive,
    coefficient,
    reduced_weights,
    score,
    supercell,
    transformed_slack,
    verify_credit_certificate,
    weights,
)
from record_cycle_model import PolicyEdge  # noqa: E402


def edge(
    index: int,
    source: str,
    target: str,
    vector: tuple[int, int, int],
) -> PolicyEdge:
    delta_blocks, delta_singletons, flips = vector
    return PolicyEdge(
        index,
        source,
        target,
        f"edge:{index}",
        delta_singletons,
        delta_blocks,
        flips,
    )


def test_weight_ladder_contains_old_and_current_targets() -> None:
    assert reduced_weights(8) == (13, 17, 8)
    assert weights(100) == (1799, 2395, 1100)
    assert coefficient(100) == Fraction(18, 11) - Fraction(1, 1100)


def test_updated_target_scores_only_p2_defect_units() -> None:
    assert score(P1, 100) == 0
    assert score(P2, 100) == 11
    assert score(P1_PLUS_P2, 100) == 11
    assert score(TWO_P2, 100) == 22
    assert score(FAST_P2, 100) == -1089
    assert score(Q7, 100) == -92
    for vector in (P1, P2, P1_PLUS_P2, TWO_P2, FAST_P2, Q7):
        assert transformed_slack(vector, 100) == -score(vector, 100)


def test_one_saved_flip_closes_the_m_cell_supercycle() -> None:
    cell = supercell(100)
    assert cell == {
        "p1_cells": 200,
        "p2_defect_units": 100,
        "saved_flips": 1,
        "delta_blocks": 0,
        "delta_singletons": -1100,
        "flips": 1799,
    }


def test_bounded_credit_certifies_one_saving_per_hundred_defects() -> None:
    edges = [
        {"source": "high", "target": "low", "p2_defect_units": 1},
        {
            "source": "low",
            "target": "high",
            "p2_defect_units": 99,
            "saved_flips": 1,
        },
    ]
    verify_credit_certificate(edges, {"high": 11, "low": 0}, m=100)
    with pytest.raises(ValueError, match="positive reduced score"):
        verify_credit_certificate(edges, {"high": 0, "low": 0}, m=100)


def test_exact_ratio_graph_recovers_the_rank_100_supercell() -> None:
    result = analyze_facet_ratio_graph(
        {"slow", "fast"},
        [
            edge(0, "slow", "slow", (0, -1100, 1799)),
            edge(1, "fast", "fast", FAST_P2),
        ],
    )
    assert result["baseline_feasible"]
    assert result["zero_surplus_gate"]
    assert result["maximum_positive_cycle_ratio"] == "100"
    assert result["minimum_stable_integer_m"] == 100
    assert result["coefficient_at_minimum_stable_m"] == "1799/1100"
    assert result["termination"]["zero_flip_acyclic"]
    assert result["proof_ready"]


def test_ratio_graph_rejects_negative_published_surplus_cycle() -> None:
    result = analyze_facet_ratio_graph(
        {"bad"}, [edge(0, "bad", "bad", (0, 0, 1))]
    )
    assert not result["baseline_feasible"]
    assert result["negative_published_surplus_cycle"][
        "published_surplus"
    ] < 0
    assert not result["proof_ready"]


def test_ratio_graph_rejects_zero_surplus_positive_exposure_cycle() -> None:
    result = analyze_facet_ratio_graph(
        {"p2"}, [edge(0, "p2", "p2", P2)]
    )
    assert result["baseline_feasible"]
    assert not result["zero_surplus_gate"]
    obstruction = result["zero_surplus_positive_exposure_cycle"]
    assert obstruction["published_surplus"] == 0
    assert obstruction["exposure"] == 11
    assert not result["proof_ready"]


def test_zero_flip_termination_is_a_separate_ratio_gate() -> None:
    result = analyze_facet_ratio_graph(
        {"a", "b"},
        [
            edge(0, "a", "b", (0, 0, 0)),
            edge(1, "b", "a", (0, 0, 0)),
        ],
    )
    assert result["baseline_feasible"]
    assert result["zero_surplus_gate"]
    assert result["maximum_positive_cycle_ratio"] == "0"
    assert not result["termination"]["zero_flip_acyclic"]
    assert not result["proof_ready"]


def test_complete_archive_enters_the_stable_308_leaf_regime() -> None:
    report = audit_archive(
        ROOT / "data" / "published_18_11_certificate.txt.gz",
        m=100,
    )
    assert report["weights"] == {
        "singleton": 1799,
        "block": 2395,
        "flip": 1100,
    }
    assert report["tight_vector_counts"] == {
        "P1": 250,
        "P2": 302,
        "P1+P2": 5,
        "2P2": 1,
    }
    assert report["target"]["failing_leaf_templates"] == 308
    assert report["target"]["p2_defect_units"] == 309
    assert report["stable_regime"]["proved_from_m"] == 60
    assert (
        report["stable_regime"]["minimum_strict_physical_slack_observed"]
        >= 40
    )
    assert report["transition_exposure_checks"] == 15_915
    assert report["maximum_seen_transition_exposure"] == 5


def test_archive_classifier_rejects_values_below_the_proved_stable_regime() -> None:
    with pytest.raises(ValueError, match="stable-regime m>=60"):
        audit_archive(
            ROOT / "data" / "published_18_11_certificate.txt.gz",
            m=59,
        )


def test_retained_summary_matches_theorem_constants() -> None:
    retained = json.loads(
        (ROOT / "data" / "near_record_facet_summary.json").read_text()
    )
    assert retained["weights"] == {
        "singleton": 1799,
        "block": 2395,
        "flip": 1100,
    }
    assert retained["target_census"]["failing_leaf_templates"] == 308
    assert retained["target_census"]["p2_defect_units"] == 309
    assert retained["supercell"] == supercell(100)
    assert retained["cycle_condition"]["required_gates"] == [
        "no cycle with L<0",
        "no cycle with L=0<R",
        "zero-flip graph ranked",
    ]
