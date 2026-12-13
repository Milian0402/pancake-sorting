from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))

from verify_gap_end_certificates import (
    GAP_STATES,
    objects_with_gap_ids,
    relevant_gap_ids,
    verify_path,
)


def test_gap_identity_and_orientation_are_preserved():
    initial, count = objects_with_gap_ids(((0, 0), None, (1, 2), None))
    assert count == 2
    assert initial[1] == ("g", 0, 0)
    assert initial[3] == ("g", 1, 0)
    assert len(GAP_STATES) == 5


def test_end_credit_two_is_tight_but_three_is_unsound():
    tokens = ((0, 1), None, (2, 3), None)
    edges = frozenset({(0, 3)})
    path = (1, 3, 2)

    sound = verify_path(tokens, edges, path, end_credit=2)
    optimistic = verify_path(tokens, edges, path, end_credit=3)

    assert sound.min_delta_ends == -1
    assert sound.slack == 0
    assert optimistic.slack == -1


def test_only_end_prefix_and_suffix_gaps_are_relevant():
    initial, _ = objects_with_gap_ids(
        (None, (0, 0), None, (1, 1), None, (2, 2), None)
    )
    # The two internal gaps cannot determine a stack end.
    assert relevant_gap_ids(initial, initial) == (0, 3)
