from __future__ import annotations

from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))

from verify_anchored_policy_alln import verify


def test_hard_terminal_policies_execute_actual_physical_histories() -> None:
    root = Path(__file__).resolve().parents[1]
    report = verify(
        root / "data/published_18_11_certificate.txt.gz",
        root / "data",
    )
    assert report["status"] == "verified"
    assert report["schema"] == "anchored-policy-all-n-v3"
    assert {
        row["source"] for row in report["formal_runtime_projection"]["sources"]
    } == {
        "proof/AnchoredPortCycle.lean",
        "proof/AnchoredRuntimeProjection.lean",
    }

    runtime = report["physical_runtime"]
    assert runtime["cycles"] > 0
    assert runtime["visible_advances"] > 0
    assert runtime["hidden_advances"] > 0
    assert runtime["exact_wraparound_closures"] > 0
    assert runtime["forgetting_history_checks"] > 0
    assert runtime["histories_constructed"] > 0
    assert runtime["histories_advanced"] > 0
    assert runtime["fresh_visible_identity_checks"] > 0
    assert runtime["fresh_hidden_identity_checks"] > 0
    assert runtime["full_traversal_closure_checks"] > 0
    assert runtime["one_component_closure_checks"] == 3
    assert runtime["block_opposite_port_checks"] == 2
    assert runtime["forgetting_identity_checks"] > 0
    assert runtime["stable_identity_before_projection"]
    assert runtime["history_advanced_after_every_nonclosure"]
    assert runtime["canonical_ids_used_as_physical_identity"] is False

    finite = report["finite_policy_projection"]
    assert finite["finite_scope"]["record_theorem_use_permitted"] is False
    assert finite["all_size_history_source"] is None
    assert {row["leaf"] for row in finite["policies"]} == {
        "8-8c-a",
        "8-8c-n",
    }
    for policy in finite["policies"]:
        assert policy["visible_next_projection_classes"] > 0
        assert policy["hidden_next_projection_classes"] > 0
        assert policy["anchor_return_projection_classes"] > 0
        assert policy["immediate_anchor_projection_classes"] > 0
        assert policy["hidden_shapes"] == [
            "forward-block",
            "reverse-block",
            "singleton",
        ]

    transport = report["executable_history_to_row_transport"]
    assert transport["status"] == "verified"
    assert transport["descriptive_class_join_used"] is False
    assert transport["all_five_classes_selected_by_runtime_step"]
    assert transport["finite_edges_checked_against_physical_target_bonds"]
    assert transport["exact_transport_witnesses"] > 0
    for policy in transport["policies"]:
        assert set(policy["witnesses"]) == {
            "close",
            "visible_advance",
            "hidden_singleton",
            "hidden_forward_block",
            "hidden_reverse_block",
        }
        assert all(policy["witnesses"].values())

    scope = report["proof_scope"]
    assert scope["target_component_walk_simulation_proved"]
    assert scope["physical_component_cycle_simulation_proved"] is False
    assert scope["physical_history_constructed_and_advanced"]
    assert scope["target_cycle_connectivity_instantiated"]
    assert scope["actual_target_bond_checked_before_projection"]
    assert scope["block_anchor_return_port_proved"]
    assert scope["forgotten_component_identity_preserved"]
    assert scope["anchor_close_iff_all_components_visited"]
    assert scope["finite_projection_classes_exhaustive"]
    assert scope["physical_history_to_exact_policy_row_executable"]
    assert scope["finite_policy_edges_are_actual_target_bonds"]
    assert scope["physical_stack_contiguity_at_close_proved"] is False
    assert scope["opaque_gaps_eliminated_at_close"] is False
    assert scope["canonical_id_growth_used_as_rank"] is False
    assert scope["record_theorem_use_permitted"] is False
