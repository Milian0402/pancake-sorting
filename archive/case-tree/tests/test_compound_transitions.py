from pathlib import Path
import sys

import pytest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))

from verify_compound_transitions import verify_transition_rows  # noqa: E402
from verify_gap_end_certificates import CaseRow  # noqa: E402


def verify(cases, rows):
    return verify_transition_rows(
        cases,
        rows,
        singleton_weight=13,
        block_weight=26,
        end_credit=2,
        flip_cost=8,
    )


def test_transition_target_is_checked_up_to_relabeling():
    cases = {
        "source": CaseRow("source", ((0, 0), (1, 1)), frozenset({(0, 1)})),
        "target": CaseRow("target", ((8, 9),), frozenset()),
    }
    rows = [{"transition_id": "join", "source": "source", "target": "target", "path": "1"}]
    result = verify(cases, rows)
    assert result[0]["weight"] == -4
    assert len(result[0]["evidence"]) == 64


def test_pay_requires_nonnegative_worst_case_slack():
    cases = {
        "bad": CaseRow("bad", ((0, 0), (1, 1)), frozenset({(0, 1)})),
        "good": CaseRow("good", ((0, 1), (2, 3)), frozenset({(1, 2)})),
    }
    with pytest.raises(ValueError, match="PAY macro has slack -4"):
        verify(cases, [{"transition_id": "bad", "source": "bad", "target": "PAY", "path": "1"}])
    result = verify(
        cases,
        [{"transition_id": "good", "source": "good", "target": "PAY", "path": "2"}],
    )
    assert result[0]["weight"] == 18


def test_wrong_declared_target_is_rejected():
    cases = {
        "source": CaseRow("source", ((0, 0), (1, 1)), frozenset({(0, 1)})),
        "wrong": CaseRow("wrong", ((8, 8), None, (9, 9)), frozenset()),
    }
    with pytest.raises(ValueError, match="does not match"):
        verify(
            cases,
            [{"transition_id": "wrong", "source": "source", "target": "wrong", "path": "1"}],
        )
