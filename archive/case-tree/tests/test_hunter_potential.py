from itertools import permutations
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))

from hunter_potential import (  # noqa: E402
    direct_equivalence_counts,
    finite_gap_summary,
    hunter_counts,
    terminals,
)
from summarize_hunter_frontier import (  # noqa: E402
    quotient,
    read_rows,
    summary,
    validate_group,
)


def test_review_counterexample_is_already_terminal():
    state = (1, 0, 5, 4, 3, 2)
    assert hunter_counts(state) == (0, 1)
    assert state in terminals(6)


def test_reference_implementations_agree_exhaustively_through_six():
    for n in (2, 4, 6):
        for state in permutations(range(n)):
            assert hunter_counts(state) == direct_equivalence_counts(state)


def test_exact_small_gap_table():
    assert finite_gap_summary(2) == {
        "n": 2,
        "states": 2,
        "terminals": 2,
        "max_distance": 0,
        "max_gap2": -4,
        "max_nonterminal_gap2": None,
        "frontier_states": 0,
    }
    assert finite_gap_summary(4) == {
        "n": 4,
        "states": 24,
        "terminals": 8,
        "max_distance": 2,
        "max_gap2": -4,
        "max_nonterminal_gap2": -6,
        "frontier_states": 8,
    }
    assert finite_gap_summary(6) == {
        "n": 6,
        "states": 720,
        "terminals": 12,
        "max_distance": 5,
        "max_gap2": -4,
        "max_nonterminal_gap2": -6,
        "frontier_states": 54,
    }


def test_retained_frontier_quotient_is_complete():
    validate_group()
    raw = read_rows(ROOT / "data" / "hunter_frontier_exact.tsv.gz")
    result = quotient(raw)
    assert b"\r" not in (ROOT / "data" / "hunter_frontier_orbits.tsv").read_bytes()
    assert summary(result) == {
        4: {"orbits": 2, "depths": {1: 2}},
        6: {"orbits": 9, "depths": {1: 5, 2: 4}},
        8: {"orbits": 27, "depths": {1: 9, 2: 17, 3: 1}},
        10: {"orbits": 70, "depths": {1: 18, 2: 49, 3: 3}},
    }
    assert len(raw) == 978
    assert len(result) == 108
