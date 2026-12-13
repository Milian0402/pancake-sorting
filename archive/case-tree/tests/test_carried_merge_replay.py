from __future__ import annotations

import sys
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
SRC = ROOT / "src"
if str(SRC) not in sys.path:
    sys.path.insert(0, str(SRC))

from audit_carried_merge_replay import (  # noqa: E402
    collect_carried_merge_replay_audit,
)
from verify_carried_merge_replay import verify  # noqa: E402


def test_single_carried_merge_suffix_replay_is_exhaustive() -> None:
    audit = collect_carried_merge_replay_audit()
    assert audit.target_carry_branch_count == 15_307
    assert audit.archive_suffix_safe_count == 14_231
    assert audit.archive_suffix_paying_count == 14_231
    assert audit.archive_suffix_failing_count == 0
    assert audit.split_obstruction_count == 1_076
    assert audit.split_initiating_transition_count == 607
    assert audit.split_signature_count == 913
    assert dict(audit.split_shape_counts) == {
        "BB": 144,
        "BS": 566,
        "SS": 366,
    }
    assert dict(audit.split_distance_counts) == {
        1: 9,
        2: 341,
        3: 309,
        4: 108,
        5: 187,
        6: 49,
        7: 49,
        8: 13,
        10: 11,
    }
    assert audit.single_merge_replay_census_complete
    assert not audit.nested_accidental_merges_proved
    assert not audit.spectator_stability_proved


def test_independent_carried_merge_replay_matches() -> None:
    report = verify()
    assert report["verified"] is True
    assert report["archive_suffix_pays"] == 14_231
    assert report["split_obstructions"] == 1_076
    assert report["split_transitions"] == 607
    assert report["split_signatures"] == 913
    assert report["spectator_stability_proved"] is False
