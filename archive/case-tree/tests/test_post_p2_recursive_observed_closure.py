from __future__ import annotations

from pathlib import Path

from search_post_p2_exact_closure import build_groups
from search_post_p2_observed_closure import Case, state_to_case
from search_post_p2_recursive_observed_closure import (
    PolicySearch,
    required_gain,
    terminal,
)


def test_micro_observation_charge_rounds_up_fail_closed() -> None:
    assert required_gain(11, 0) == 11
    assert required_gain(11, 1) == 12
    assert required_gain(11, 8) == 12
    assert required_gain(11, 9) == 13


def test_spanning_cycle_is_a_terminal_policy_leaf() -> None:
    case = Case(((0, 1),), frozenset({(0, 1)}), True)
    assert terminal(case)
    searcher = PolicySearch(
        debt=11,
        state_cap=100,
        seconds_per_fixed_search=0.1,
        total_seconds=1.0,
        policy_node_cap=10,
    )
    result = searcher.solve(case, observations=1, remaining=0)
    assert result["status"] == "paying"
    assert result["action"] == "terminal"


def test_depth_zero_retains_a_known_exact_paying_exit() -> None:
    groups = build_groups(Path("data/published_18_11_certificate.txt.gz"))
    state, debt, names = groups[0]
    assert names == ("9-9b",)
    searcher = PolicySearch(
        debt=debt,
        state_cap=10_000,
        seconds_per_fixed_search=1.0,
        total_seconds=2.0,
        policy_node_cap=10,
    )
    result = searcher.solve(state_to_case(state), observations=0, remaining=0)
    assert result["status"] == "paying"
    assert result["action"] == "cuts"
    assert result["witness"]["gain"] == 699
