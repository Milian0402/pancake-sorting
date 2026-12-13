from pathlib import Path
import sys


ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "src"))

from audit_hidden_target_refinement import (
    concrete_census,
    constructed_exact_recurrence,
    hidden_target_case,
    observation_frontier,
)
from cyclic_cases import free_endpoints
from verify_hidden_target_refinement import verify


def test_hidden_target_observation_frontier_is_complete() -> None:
    source = hidden_target_case()
    assert free_endpoints(source) == [5, 6]
    assert len(observation_frontier(5)) == 13
    assert sum(case.cycle for case in observation_frontier(5)) == 1
    assert len(observation_frontier(6)) == 13


def test_small_concrete_return_census() -> None:
    report = concrete_census(9, 11)
    assert report["realizations"] == 78
    assert report["macro_replays"] == 78
    assert report["case_9_returns"] == 0
    assert report["fine_self_returns"] == 0
    assert report["failures"] == []


def test_constructed_size_16_exact_recurrence() -> None:
    witness = constructed_exact_recurrence()
    assert witness["size"] == 16
    assert witness["gain"] == -11
    assert witness["target_case"] == 9
    assert witness["fine_self_return"]
    assert witness["paying_escape"] == ((2, 3, 7), 298)
    assert witness["following_target_case"] == 3
    assert not witness["following_fine_self_return"]


def test_retained_hidden_target_census_verifies_independently() -> None:
    report = verify(ROOT / "data/hidden_target_9_9i_census.json")
    assert report["verified"]
    assert report["realizations"] == 49_626
    assert report["case_9_returns"] == 129
    assert report["distinct_case_9_returns"] == 42
    assert report["fine_self_returns"] == 0
    assert report["case_9_paying_escapes"] == 42
    assert report["maximum_escape_flips"] == 3
    assert report["constructed_exact_recurrence_verified"]
