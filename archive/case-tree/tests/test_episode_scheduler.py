from __future__ import annotations

from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))

from verify_episode_scheduler import verify


def test_episode_scheduler_never_abandons_a_paid_macro_prefix() -> None:
    root = Path(__file__).resolve().parents[1]
    report = verify(root)
    assert report["status"] == (
        "incomplete: exceptional hard episodes may recur"
    )
    assert report["schema"] == "episode-scheduler-all-n-v2"
    assert report["formal_scheduler"]["source"] == (
        "proof/EpisodeScheduler.lean"
    )
    assert {
        "chain_pays",
        "positive_flip_action_is_complete_macro",
        "execution_to_chain",
        "execution_pays",
        "execution_paid_steps_are_complete",
        "run_pays",
        "exceptional_allowance_is_single",
        "run_with_final_canonicalization_pays",
    } <= set(report["formal_scheduler"]["theorems"])
    assert report["ordinary_dispatch"]["coverage"]["typed_edges"] == 4_397
    assert report["ordinary_dispatch"]["coverage"]["induction_targets"] == 0

    episodes = report["episode_instantiation"]
    direct = episodes["direct_archive_macros"]
    assert direct["direct_paying_leaves"] == 1_987
    assert direct["deficient_leaves"] == 308
    assert direct["maximum_direct_debt"] <= 0
    assert direct["minimum_component_contraction"] >= 1
    assert direct["payment_witnesses"] == 1_987
    assert len(direct["payment_witness_sha256"]) == 64

    replacements = episodes["source_replacement_macros"]
    assert replacements["closed_source_leaves"] == 306
    assert replacements["executable_replacement_leaves"] == 302
    assert len(replacements["structurally_impossible_leaves"]) == 4
    assert replacements["open_terminal_leaves"] == ["8-8c-a", "8-8c-n"]
    assert replacements["selected_positive_paths"] == 1_245
    assert replacements["minimum_replacement_slack"] >= 0
    assert replacements["minimum_replacement_contraction"] >= 1
    assert replacements["payment_witnesses"] == 1_245
    assert len(replacements["payment_witness_sha256"]) == 64

    normalization = episodes["long_run_normalization"]
    assert normalization["physical_flips"] == 0
    assert normalization["potential_change"] == 0
    assert normalization["size_change"] == -1
    assert normalization["payment_lhs"] == normalization["payment_rhs"] == 0
    assert normalization["instantiated_contractions"] > 0
    assert normalization["formal_payment_theorem"] == (
        "recursive_contraction_trace_potential_identity"
    )

    terminal = episodes["terminal_policies"]
    assert terminal["policy_count"] == 2
    assert terminal["physical_contraction_witnesses"] == 138
    assert terminal["closure_class_counts_per_leaf"] == {
        "forest": 56,
        "spanning-cycle": 9,
        "proper-visible-subcycle-infeasible": 4,
    }
    assert terminal["maximum_continuation_flips"] == 3
    assert terminal["maximum_continuation_deficit"] == 905
    assert terminal["strict_component_descent_witnesses"] == (
        terminal["physical_contraction_witnesses"]
    )
    assert terminal["root_reset_merge_credits"] == {
        "singleton_singleton": 1_203,
        "singleton_block": 1_799,
        "block_block": 2_395,
    }
    assert terminal["exceptional_allowance"] == 1_501
    assert terminal["maximum_exceptional_episodes_per_run"] is None
    assert terminal["no_repeat_contract_required"] is True
    assert terminal["no_repeat_contract_proved"] is False
    assert terminal["final_canonicalization_flips"] == 4
    assert terminal["final_canonicalization_allowance"] == 4_400
    assert terminal["total_additive_allowance_if_no_repeat"] == 5_901

    assert episodes["leaf_partition"] == {
        "direct": 1_987,
        "replacement": 302,
        "structurally_impossible": 4,
        "terminal": 2,
        "total": 2_295,
    }

    transport = report["controller_execution_transport"]
    assert transport["episode_chain_is_derived_from_execution"]
    assert transport["preconstructed_chain_accepted_as_controller_evidence"] is False
    assert transport["ordinary_execute_macro_witnesses"] == 1_987 + 1_245
    assert transport["zero_flip_observation_transitions"] == 4_397

    # Compatibility flags are checked only after the exact witnesses above.
    scope = report["proof_scope"]
    assert scope["normalization_only_at_episode_boundaries"]
    assert scope["normalization_before_paid_flips"]
    assert scope["observation_dispatch_zero_flip"]
    assert scope["ordinary_macros_execute_atomically"]
    assert scope["mid_macro_normalization_forbidden"]
    assert scope["paid_prefix_preemption_absent"]
    assert scope["actual_controller_execution_transports_to_episode_chain"]
    assert scope["direct_macro_payments_instantiated"]
    assert scope["replacement_macro_payments_instantiated"]
    assert scope["normalization_payment_instantiated"]
    assert scope["terminal_deficit_excluded_from_paying_chain"]
    assert scope["exceptional_hard_episode_returns_to_root"]
    assert scope["exceptional_hard_episode_strict_component_descent"]
    assert scope["exceptional_hard_episode_no_repeat"] is False
    assert scope["final_canonicalization_charged_separately"]
    assert scope["complete_episode_accounting_telescopes"] is False
    assert scope["record_theorem_use_permitted"] is False
