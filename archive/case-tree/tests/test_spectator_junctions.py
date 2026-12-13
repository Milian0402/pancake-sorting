from __future__ import annotations

import sys
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
SRC = ROOT / "src"
if str(SRC) not in sys.path:
    sys.path.insert(0, str(SRC))

from audit_spectator_junctions import (  # noqa: E402
    collect_spectator_junction_audit,
    endpoint_choices,
    merge_delta,
    merged_score,
)
from verify_spectator_junctions import verify  # noqa: E402


def audit():
    if not hasattr(audit, "result"):
        audit.result = collect_spectator_junction_audit()
    return audit.result


def test_elastic_boundary_choices_include_every_first_positive_gap() -> None:
    choices = endpoint_choices(("_", "_", "~A", "B"))
    assert [(row.token_index, row.shape, row.label) for row in choices] == [
        (0, "S", None),
        (0, "B", None),
        (1, "S", None),
        (1, "B", None),
        (2, "B", None),
    ]


def test_merge_accounting_matches_the_three_run_shape_cases() -> None:
    assert merge_delta("SS") == (-2, 1)
    assert merge_delta("BS") == (-1, 0)
    assert merge_delta("BB") == (0, -1)
    assert merged_score(11, "SS", (18, 24, 11)) == -1
    assert merged_score(18, "BS", (18, 24, 11)) == 0
    assert merged_score(24, "BB", (18, 24, 11)) == 0


def test_every_hidden_endpoint_outcome_is_classified() -> None:
    result = audit()
    assert result.sensitive_transition_count == 4_698
    assert result.endpoint_pair_count == 35_702
    assert result.branch_count == 67_136
    assert result.no_junction_count == 2_495
    assert result.no_merge_count == 33_008
    assert result.accidental_merge_count == 31_633
    assert result.forced_merge_count == 199
    assert result.optional_merge_count == 31_434
    assert dict(result.merge_shape_counts) == {
        "BB": 8_874,
        "BS": 15_953,
        "SS": 6_806,
    }
    assert result.accounting_complete
    assert not result.spectator_stability_proved
    assert result.failures == ()


def test_near_target_immediate_exits_and_carry_set_are_exact() -> None:
    result = audit()
    assert result.published_immediate_redispatch_count == 16_397
    assert result.published_carry_count == 15_236
    assert result.published_maximum_carry_debt == 32
    assert result.target_immediate_redispatch_count == 16_326
    assert result.target_carry_count == 15_307
    assert result.target_maximum_carry_debt == 3_197
    assert len(result.target_carry_transition_ids) == 3_701
    assert len(result.target_carry_signatures) == 6_112


def test_independent_spectator_verifier_matches_all_counts() -> None:
    report = verify()
    assert report["verified"] is True
    assert report["branches"] == 67_136
    assert report["target_immediate"] == 16_326
    assert report["target_carry"] == 15_307
    assert report["target_carry_transitions"] == 3_701
    assert report["spectator_stability_proved"] is False
