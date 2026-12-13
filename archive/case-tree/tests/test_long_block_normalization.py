from __future__ import annotations

from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))

from verify_long_block_normalization import verify


def test_long_block_normalization_finite_interface() -> None:
    root = Path(__file__).resolve().parents[1]
    report = verify(
        root / "data/published_18_11_certificate.txt.gz",
        maximum_n=7,
    )
    assert report["status"] == "verified"
    assert report["schema"] == "long-block-normalization-finite-interface-v3"
    scope = report["finite_scope"]
    assert scope["ordinary_runtime_available"]
    assert scope["typed_route_isolated"]
    assert scope["star_support_is_fusion"]
    assert scope["star_support_minimum_atoms_three"]
    assert scope["small_instance_regression_only"]
    assert scope["record_theorem_use_permitted"] is False
    assert report["all_size_proof_source"] is None
    assert report["star_support"]["star_cell_is_fusion"]
    assert report["star_support"]["minimum_guarded_run_atoms"] == 3
    assert report["star_support"]["target_bond_committed_for_free"]
    assert report["star_support"]["exact_premise"]["premise_derived"]
    assert report["finite_regression"]["long_block_sources"] > 0
