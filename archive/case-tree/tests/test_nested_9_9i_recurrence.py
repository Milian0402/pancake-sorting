from __future__ import annotations

import json
import sys
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))

import audit_nested_9_9i_recurrence as audit  # noqa: E402
import verify_nested_9_9i_recurrence as verifier  # noqa: E402


def test_recursive_family_has_arbitrary_exact_return_depth() -> None:
    for depth in range(1, 13):
        source = audit.recurrence_source(depth)
        rows = audit.recurrence_chain(depth)
        assert len(source) == 10 * depth + 7
        assert set(source) == set(range(len(source)))
        assert sum(row.fine_return for row in rows) == depth
        assert all(row.guarded_gain >= 298 for row in rows)
        if depth >= 2:
            assert all(row.archived_gain == -11 for row in rows)


def test_guarded_replacement_is_boundary_addressed_and_spectator_safe() -> None:
    stack = audit.recurrence_source(5)
    proof = audit.guarded_replacements(stack)[0]
    assert proof.cuts == (2, 4, 9)
    assert proof.planned_landings == ((2, 3), (11, 12))
    assert proof.gain == 298
    assert not proof.accidental_first_merge


def test_independent_verifier_rebuilds_report(tmp_path: Path) -> None:
    path = tmp_path / "nested.json"
    path.write_text(json.dumps(audit.build_report(12)), encoding="utf-8")
    result = verifier.verify(path)
    assert result == {
        "maximum_depth_checked": 12,
        "families_verified": 12,
        "largest_stack": 127,
        "arbitrary_depth_formula_checked": True,
        "worst_guarded_gain": 298,
    }
