from __future__ import annotations

from pathlib import Path

from search_post_p2_exact_closure import build_groups, search


CERTIFICATE = Path("data/published_18_11_certificate.txt.gz")


def test_deficient_exit_census_is_complete() -> None:
    groups = build_groups(CERTIFICATE)
    assert sum(len(names) for _state, _debt, names in groups) == 308


def test_exact_search_keeps_known_positive_and_negative_controls() -> None:
    groups = build_groups(CERTIFICATE)
    by_leaf = {
        leaf: (state, debt, names)
        for state, debt, names in groups
        for leaf in names
    }
    refuted_state, refuted_debt, refuted_names = by_leaf["9-1b-m-p"]
    refuted = search(
        refuted_state,
        refuted_debt,
        state_cap=20_000,
        seconds_cap=1.0,
    )
    assert refuted_names == ("9-1b-m-p",)
    assert refuted["status"] == "refuted"
    assert int(refuted["best_gain"]) == -997


def test_anonymous_block_ends_do_not_create_named_contractions() -> None:
    from search_post_p2_exact_closure import endpoint, mergeable

    assert endpoint("~A", left=True) == ""
    assert endpoint("~A", left=False) == "A"
    assert endpoint("A~", left=True) == "A"
    assert endpoint("A~", left=False) == ""
    assert not mergeable("A~", "B")
    assert not mergeable("A", "~B")
