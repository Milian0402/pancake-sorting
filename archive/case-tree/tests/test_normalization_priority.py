from __future__ import annotations

from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))

from verify_normalization_priority import verify


def test_normalization_priority_is_kernel_checked_and_exhaustive() -> None:
    root = Path(__file__).resolve().parents[1]
    report = verify(root)
    assert report["status"] == "verified"
    assert report["formal_partition"]["source"] == (
        "proof/NormalizationPriority.lean"
    )
    assert report["finite_regression"]["long_states"] > 0
    assert report["finite_regression"]["normalized_states"] > 0
    scope = report["proof_scope"]
    assert scope["long_run_or_normalized_exhaustive"]
    assert scope["star_fusion_support_is_long"]
    assert scope["normalized_state_excludes_star_support"]
    assert scope["contraction_rank_strict"]
    assert scope["record_theorem_use_permitted"]
