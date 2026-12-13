from __future__ import annotations

import sys
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))

from compile_persistent_9_9i_controller import (  # noqa: E402
    compile_edges,
    verify_graph,
)


def test_stateful_two_return_controller_is_complete_and_well_founded() -> None:
    rows = compile_edges(ROOT / "data")
    summary = verify_graph(rows)
    assert summary["states"] == 307
    assert summary["edges"] == 975
    assert summary["first_return_modes"] == 12
    assert summary["first_to_second_edges"] == 486
    assert summary["two_return_modes"] == 286
    assert summary["observation_nodes"] == 7
    assert summary["observation_outcomes"] == 191
    assert summary["minimum_batch_margin_micro"] == 4472
    assert summary["maximum_physical_flips"] == 20
    assert summary["global_proof_closed"] is False
    assert all(row.rank_after < row.rank_before for row in rows)
