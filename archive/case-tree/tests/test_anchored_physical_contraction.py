from __future__ import annotations

from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))

from verify_anchored_physical_contraction import verify


def test_anchor_close_witnesses_instantiate_physical_contraction_lemma() -> None:
    root = Path(__file__).resolve().parents[1]
    report = verify(
        root / "data/published_18_11_certificate.txt.gz",
        root / "data",
    )
    assert report["status"] == "verified-local-no-repeat-contract-open"
    assert report["physical_contraction_witnesses"] == 138
    assert report["three_flip_witnesses"] == 8
    assert report["maximum_continuation_flips"] == 3
    assert report["maximum_continuation_deficit"] == 905
    assert report["maximum_continuation_deficit"] <= report["deficit_bound"] == 997
    assert report["strict_component_descent"]
    assert report["opaque_gap_lifting_proved"]
    assert report["root_reset_after_contraction"]
    assert report["returns_to_root_not_terminal"]
    assert report["requires_no_repeat_contract"]
    assert report["no_repeat_proved_locally"] is False
    assert report["record_theorem_use_permitted"] is False
