from __future__ import annotations

from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))

from verify_normalized_record_controller import verify


def test_finite_controller_normalizes_only_before_atomic_macros() -> None:
    root = Path(__file__).resolve().parents[1]
    report = verify(root, maximum_n=6)
    assert report["status"] == "verified"
    assert report["schema"] == "normalized-record-controller-v3"

    partition = report["normalization_partition"]
    assert partition["exhaustive"]
    assert partition["nonphysical_routes_excluded_in_normalized_case"] == 1
    assert partition["normalization_checked_only_at_root_boundary"]
    assert partition["normalization_checked_before_paid_flips"]
    assert partition["ordinary_observations_zero_flip"]
    assert partition["ordinary_macros_atomic"]
    assert partition["normalizer_may_preempt_physical_ordinary_routes"] is False
    assert partition["paid_prefix_preemption_absent"]
    assert partition["ordinary_routes_claimed_verbatim_preserved"] is False

    assert report["routes"][
        "nonphysical_routes_excluded_after_normalization"
    ] == 1
    assert report["routes"][
        "all_boundary_states_covered_by_priority_partition"
    ]
    assert report["replacement_route"]["physical_flips"] == 0
    assert report["replacement_route"]["potential_change"] == 0
    assert report["replacement_route"]["size_change"] == -1
    assert report["replacement_route"]["runs_before_any_ordinary_macro"]
    assert report["star_fusion"]["exact_premise"]["premise_derived"]
    assert report["star_fusion"]["resulting_run_minimum_atoms"] == 3

    scope = report["proof_scope"]
    assert scope["ordinary_runtime_complete"]
    assert scope["boundary_normalization_interface_verified"]
    assert scope["normalization_before_paid_flips"]
    assert scope["ordinary_observations_zero_flip"]
    assert scope["ordinary_macros_atomic"]
    assert scope["paid_prefix_preemption_absent"]
    assert scope["normalized_state_excludes_star_support"]
    assert scope["typed_star_induction_required"] is False
    assert scope["star_fusion_route_replaced_physically"]
    assert scope["record_theorem_use_permitted"] is False
    assert report["all_size_scheduler_source"] is None
