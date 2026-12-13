from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))

from hunter_cells import (  # noqa: E402
    check_one_free_pair,
    expand_cell_state,
    no_split_summary,
    parse_cell_state,
    render_no_split_tsv,
    render_two_pair_cells_tsv,
    two_pair_cell_rows,
)
from hunter_potential import hunter_counts  # noqa: E402


def test_directed_no_split_table_is_reproduced():
    rows = [no_split_summary(n) for n in (2, 4, 6, 8)]
    assert render_no_split_tsv(rows) == (
        ROOT / "data" / "hunter_nosplit_exact.tsv"
    ).read_text(encoding="utf-8")


def test_one_free_pair_reduction_is_exhaustive_through_eight():
    assert check_one_free_pair(2) == {
        "n": 2,
        "states": 0,
        "flip_histogram": {},
    }
    assert check_one_free_pair(4) == {
        "n": 4,
        "states": 4,
        "flip_histogram": {1: 4},
    }
    assert check_one_free_pair(6) == {
        "n": 6,
        "states": 138,
        "flip_histogram": {1: 96, 2: 42},
    }
    assert check_one_free_pair(8) == {
        "n": 8,
        "states": 2296,
        "flip_histogram": {1: 1160, 2: 1136},
    }


def test_two_pair_cell_catalog_is_exact_and_retained():
    rows = two_pair_cell_rows(3)
    assert render_two_pair_cells_tsv(rows) == (
        ROOT / "data" / "hunter_two_pair_cells.tsv"
    ).read_text(encoding="utf-8")
    assert len(rows) == 10
    assert {
        blocks: max(int(row["worst"]) for row in rows if row["blocks"] == blocks)
        for blocks in (1, 2, 3)
    } == {1: 4, 2: 6, 3: 8}
    assert all(row["slack"] == 2 for row in rows)
    assert [row["valid_a_top_states"] for row in rows] == [
        16,
        184,
        192,
        184,
        2408,
        2592,
        2496,
        2496,
        2592,
        2408,
    ]
    assert all(
        hunter_counts(
            expand_cell_state(
                tuple(row["target_units"].split("-")),
                parse_cell_state(str(row["witness"])),
            )
        )
        == (4, row["blocks"])
        for row in rows
    )
