from __future__ import annotations

import sys
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
SRC = ROOT / "src"
if str(SRC) not in sys.path:
    sys.path.insert(0, str(SRC))

from audit_cell_witnesses import subsumes


def test_gap_backtracks_after_adjacency_invalid_first_embedding() -> None:
    pattern = (
        "B",
        "_",
        "R~",
        "_",
        "~A",
        "I",
        "_",
        "~C",
        "_",
        "J",
        "_",
        "T~",
        "_",
        "S",
        "H",
        "_",
    )
    specific = (
        "B",
        "_",
        "~M",
        "R~",
        "_",
        "~A",
        "I",
        "_",
        "~C",
        "_",
        "J",
        "_",
        "T~",
        "_",
        "S",
        "H",
        "_",
    )

    mapping = subsumes(pattern, specific)

    assert mapping is not None
    assert mapping["R"] == "R"


def test_adjacency_invalid_embedding_still_fails() -> None:
    assert subsumes(("A", "B"), ("C", "E")) is None
