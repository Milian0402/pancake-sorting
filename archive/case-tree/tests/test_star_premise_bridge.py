from __future__ import annotations

from pathlib import Path
import sys

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))

from verify_star_premise_bridge import (
    STAR_CHILD,
    STAR_PARENT,
    star_guard_child,
    strip_star_guard,
    verify,
)


CERTIFICATE = Path("data/published_18_11_certificate.txt.gz")


def test_exact_star_route_derives_the_committed_path_premise() -> None:
    report = verify(CERTIFICATE)
    assert report["status"] == "verified"
    assert report["premise_derived"]
    assert report["route"]["direct_child"]
    assert report["route"]["forward_rebuilt"]
    assert report["physical_matcher"]["component_form"] == (
        "nonempty-predecessor ++ [G,H]"
    )
    assert report["physical_matcher"]["minimum_component_atoms"] == 3
    assert report["physical_matcher"]["gh_physical_by_guard"]
    assert report["physical_matcher"]["gh_target_by_role_order"]
    assert report["physical_matcher"]["gh_committed_before_contraction"]
    assert report["commitment"]["potential_delta"] == -1799
    assert report["commitment"]["potential_nonincreasing"]
    assert not report["commitment"]["archive_score_credit_used"]


def test_star_guard_round_trip_is_exact() -> None:
    parent, retained, contracted = strip_star_guard(STAR_CHILD)
    assert parent == STAR_PARENT
    assert (retained, contracted) == ("G", "H")
    assert star_guard_child(parent, retained, contracted) == STAR_CHILD


@pytest.mark.parametrize(
    "forged",
    [
        ("B~C", "_", "D", "I", "_", "~A", "_", "~G", "H", "_"),
        ("B~C", "_", "D", "I", "_", "~A", "_", "G*H", "_"),
        ("B~C", "_", "D", "I", "_", "~A", "_", "~G*J", "_"),
    ],
)
def test_forged_star_guards_are_rejected(forged: tuple[str, ...]) -> None:
    with pytest.raises(AssertionError):
        parent, retained, contracted = strip_star_guard(forged)
        child = star_guard_child(parent, retained, contracted)
        assert child == STAR_CHILD
