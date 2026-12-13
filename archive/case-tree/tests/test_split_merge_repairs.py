from __future__ import annotations

import sys
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
SRC = ROOT / "src"
if str(SRC) not in sys.path:
    sys.path.insert(0, str(SRC))

from audit_split_merge_repairs import collect_split_repair_audit  # noqa: E402
from verify_split_merge_repairs import verify  # noqa: E402


def test_split_erasure_closes_spectator_macro_replay() -> None:
    audit = collect_split_repair_audit()
    assert audit.split_obstruction_count == 1_076
    assert audit.early_redispatch_count == 905
    assert audit.split_resume_count == 150
    assert audit.residual_split_count == 21
    assert audit.residual_signature_count == 17
    assert dict(audit.residual_leaf_scores) == {11: 17, 22: 4}
    assert dict(audit.residual_families) == {
        "2P2": 4,
        "P1+P2": 16,
        "P2": 1,
    }
    assert audit.local_bond_coupling_cases == 4_376
    assert audit.split_erasure_returns_to_archive_projection
    assert audit.nested_merge_score_dominance_proved
    assert audit.spectator_macro_physical_replay_proved
    assert audit.spectator_macro_score_dominance_proved
    assert not audit.successor_mode_congruence_proved
    assert audit.census_complete


def test_independent_split_merge_verifier_matches() -> None:
    report = verify()
    assert report["verified"] is True
    assert report["early_redispatch"] == 905
    assert report["split_resume"] == 150
    assert report["residual"] == 21
    assert report["local_coupling_cases"] == 4_376
    assert report["nested_merge_score_dominance_proved"] is True
    assert report["spectator_macro_score_dominance_proved"] is True
    assert report["successor_mode_congruence_proved"] is False
