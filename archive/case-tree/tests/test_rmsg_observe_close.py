"""Regression tests for retained-material observation child classification."""
from collections import Counter
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))

from cyclic_cases import Case, _expand_at, canonical, edge  # noqa: E402
from rmsg_observe_close import classify_child  # noqa: E402


def test_classification_survives_canonical_renaming_above_old_material():
    parent = canonical(Case(((0, 0), None, (1, 2), None), frozenset()))
    children = _expand_at(parent, 0)

    assert Counter(classify_child(parent, child) for child in children) == {
        "coincidence": 2,
        "fresh-singleton": 2,
        "fresh-block": 4,
    }

    # A singleton inserted in the first gap is renumbered before the old lower block.
    # The old maximum-id heuristic therefore selected that old block and misclassified
    # this child. Endpoint-count classification identifies the inserted run exactly.
    upper_gap_singleton = canonical(
        Case(
            ((0, 0), None, (1, 1), None, (2, 3), None),
            frozenset({edge(0, 1)}),
        )
    )
    assert upper_gap_singleton in children
    assert classify_child(parent, upper_gap_singleton) == "fresh-singleton"
