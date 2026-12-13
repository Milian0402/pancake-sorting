from __future__ import annotations

from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))

from anchored_projection_primitives import physical_identity_guard


def test_stable_identity_is_classified_before_projection() -> None:
    visited = frozenset({"anchor", "old"})
    assert physical_identity_guard("anchor", "anchor", visited) == "close"
    assert physical_identity_guard("new", "anchor", visited) == "advance"

    rejected = False
    try:
        physical_identity_guard("old", "anchor", visited)
    except AssertionError:
        rejected = True
    assert rejected
