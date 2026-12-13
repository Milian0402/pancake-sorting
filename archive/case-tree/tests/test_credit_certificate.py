from pathlib import Path
import csv
import sys

import pytest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))

from solve_credit_certificate import (  # noqa: E402
    Transition,
    graph_digest,
    solve,
    validate_graph,
)
from verify_credit_certificate import verify  # noqa: E402


def transition(source, target, weight, transition_id):
    return Transition(source, target, weight, transition_id, transition_id, "replay")


def test_feasible_graph_produces_independently_valid_credits():
    nodes = {"A": "open", "B": "open"}
    transitions = [transition("A", "B", -2, "ab"), transition("B", "A", 3, "ba")]
    validate_graph(nodes, transitions, require_coverage=True)
    credits, cycle = solve(nodes, transitions)
    assert cycle is None
    assert credits is not None

    dictionaries = [
        {
            "transition_id": edge.transition_id,
            "source": edge.source,
            "target": edge.target,
            "weight": edge.weight,
            "macro": edge.macro,
            "evidence": edge.evidence,
        }
        for edge in transitions
    ]
    digest = graph_digest(nodes, transitions)
    result = verify(nodes, dictionaries, credits, {digest}, require_evidence=True)
    assert result["minimum_slack"] == 0
    assert result["maximum_credit"] == 2


def test_negative_cycle_is_returned_explicitly():
    nodes = {"A": "open", "B": "open"}
    transitions = [transition("A", "B", -2, "ab"), transition("B", "A", 1, "ba")]
    credits, cycle = solve(nodes, transitions)
    assert credits is None
    assert cycle is not None
    assert sum(edge.weight for edge in cycle) == -1
    assert {edge.transition_id for edge in cycle} == {"ab", "ba"}


def test_uncovered_open_state_is_rejected():
    with pytest.raises(ValueError, match="without an outgoing"):
        validate_graph({"A": "open"}, [], require_coverage=True)
