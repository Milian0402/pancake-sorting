from __future__ import annotations

from pathlib import Path
import sys


ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))

from verify_persistent_9_9i_concrete_lifting import verify


DATA = ROOT / "data"


def test_every_certified_continuation_lifts_for_empty_and_nonempty_gaps() -> None:
    report = verify(DATA)
    assert report["continuations"] == 470
    assert report["fixed_continuations"] == 279
    assert report["observed_continuations"] == 191
    assert report["empty_nonempty_assignments"] >= report["valid_assignments"] > 0
    assert report["minimum_raw_slack"] == 92
    assert report["minimum_batch_margin_micro"] == 4472
    assert report["minimum_prefix_length"] >= 2
    assert report["arbitrary_run_lengths"] is True
    assert report["gap_orientations_preserved"] is True


def test_concrete_lifting_does_not_reuse_constructor_or_gap_verifier() -> None:
    source = (
        ROOT / "src" / "verify_persistent_9_9i_concrete_lifting.py"
    ).read_text(encoding="utf-8")
    banned = (
        "audit_persistent_9_9i_modes",
        "build_persistent_9_9i_certificate",
        "verify_gap_end_certificates",
        "from cyclic_cases import",
    )
    assert all(name not in source for name in banned)
