import csv
from collections import Counter
from itertools import permutations
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))

from check_hunter_relay_macros import (  # noqa: E402
    crossing_interval_absorption,
    nested_three_pair_relay,
    verify_all,
)
from hunter_potential import terminals  # noqa: E402
from summarize_hunter_paying_depth import (  # noqa: E402
    has_paying_word,
    quotient,
    read_rows,
    summary,
)


def read_summary() -> dict[int, dict[str, int]]:
    path = ROOT / "data" / "hunter_paying_depth_exact.tsv"
    with path.open("r", newline="", encoding="utf-8") as handle:
        return {
            int(row["n"]): {key: int(value) for key, value in row.items() if key != "n"}
            for row in csv.DictReader(handle, delimiter="\t")
        }


def shortest_paying_depth(state: tuple[int, ...]) -> int:
    if state in terminals(len(state)):
        return 0
    for depth in range(1, len(state) + 1):
        if has_paying_word(state, depth):
            return depth
    raise AssertionError(state)


def test_retained_exact_histogram():
    rows = read_summary()
    assert rows[4]["max_paying_depth"] == 1
    assert rows[6]["max_paying_depth"] == 3
    assert rows[8]["max_paying_depth"] == 4
    assert rows[10]["max_paying_depth"] == 6
    assert [rows[10][f"depth{depth}"] for depth in range(1, 7)] == [
        3_275_990,
        145_290,
        201_870,
        4_350,
        1_260,
        20,
    ]
    for n, row in rows.items():
        assert row["terminals"] + row["nonterminal"] == row["states"]
        assert sum(row[f"depth{depth}"] for depth in range(1, 11)) == row[
            "nonterminal"
        ]


def test_python_search_agrees_exhaustively_through_six():
    expected = {
        2: Counter({0: 2}),
        4: Counter({0: 8, 1: 16}),
        6: Counter({0: 12, 1: 606, 2: 60, 3: 42}),
    }
    for n, target in expected.items():
        observed = Counter(shortest_paying_depth(state) for state in permutations(range(n)))
        assert observed == target


def test_maximum_depth_orbits_are_complete_and_minimal():
    raw = read_rows(ROOT / "data" / "hunter_paying_depth_max.tsv")
    result = quotient(raw, check_minimality=True)
    assert len(raw) == 102
    assert len(result) == 16
    assert summary(result) == {
        4: {"orbits": 4, "maximum_depth": 1},
        6: {"orbits": 7, "maximum_depth": 3},
        8: {"orbits": 3, "maximum_depth": 4},
        10: {"orbits": 2, "maximum_depth": 6},
    }
    n10 = [row for row in result if row["n"] == 10]
    assert [(row["canonical_state"], row["cuts"]) for row in n10] == [
        ("0,1,6,3,8,9,5,2,7,4", "3,6,3,7,9,7"),
        ("0,1,7,3,5,4,6,2,8,9", "2,3,8,5,4,7"),
    ]


def test_deepest_orbits_lift_to_uniform_words():
    verify_all()
    assert crossing_interval_absorption(2, 2, 2, 0)[2] == (2, 3, 8, 5, 4, 7)
    assert nested_three_pair_relay(2, 2, 0)[2] == (3, 6, 3, 7, 9, 7)
