from __future__ import annotations

from verify_published_certificate import pinned_start
from search_post_p2_exact_closure import objects
from pathlib import Path

from search_post_p2_exact_closure import build_groups
from search_post_p2_observed_closure import (
    InfeasibleCase,
    expand_at,
    object_state,
    reverse_object,
    search_observation,
    state_to_case,
)
from verify_observed_one_return_9_9i_independent import (
    Case as IndependentCase,
    path_slack,
)


def test_general_observation_search_rebuilds_known_8_1b_p_policy() -> None:
    case = state_to_case(objects(pinned_start("8-1b-p")))
    assert case.tokens == (
        (0, 1),
        (2, 3),
        None,
        (4, 5),
        None,
        (6, 7),
        (8, 8),
        None,
        (9, 9),
        None,
        (10, 10),
        None,
    )
    assert case.edges == frozenset({(0, 7), (1, 10), (2, 5), (8, 9)})

    report = search_observation(
        case,
        0,
        endpoint=3,
        state_cap=50_000,
        seconds_cap=2.0,
    )
    assert report["complete"] is True
    policy = report["policies"][0]
    assert policy["children"] == policy["paying_children"] == 19
    assert policy["refuted_children"] == 0
    assert policy["resource_limited_children"] == 0
    assert policy["minimum_gain"] == 92
    children = expand_at(case, 3)
    for child, row in zip(children, policy["rows"]):
        independent = IndependentCase(child.tokens, child.edges, child.cycle)
        assert path_slack(independent, row["cuts"]) == row["gain"]


def test_anonymous_gap_symmetry_is_quotiented_without_end_credit() -> None:
    assert object_state((None, (0, 0), None)) == (
        ("g", 0, 0),
        ("t", 0, 0),
        ("g", 0, 0),
    )
    assert reverse_object(("g", 0, 0)) == ("g", 0, 0)


def test_two_deficient_archive_exits_are_infeasible_proper_cycles() -> None:
    failures: list[tuple[str, ...]] = []
    for state, _debt, names in build_groups(
        Path("data/published_18_11_certificate.txt.gz")
    ):
        try:
            state_to_case(state)
        except InfeasibleCase:
            failures.append(names)
    assert failures == [("3-1c-j-i-h-m",), ("3-1c-j-i-c-r",)]
