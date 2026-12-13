from __future__ import annotations

from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))

from verify_normalized_record_controller_alln import verify


def test_normalized_controller_has_all_size_dispatch_and_atomic_accounting() -> None:
    root = Path(__file__).resolve().parents[1]
    report = verify(root, maximum_n=6)
    assert report["status"] == "INCOMPLETE"
    assert report["schema"] == "normalized-record-controller-all-n-v3"
    assert report["formal_priority"]["formal_partition"]["source"] == (
        "proof/NormalizationPriority.lean"
    )
    assert report["ordinary_normalized_dispatch"][
        "formal_local_partition"
    ]["source"] == "proof/OrdinaryNormalizedDispatch.lean"
    assert report["episode_scheduler"]["formal_scheduler"]["source"] == (
        "proof/EpisodeScheduler.lean"
    )

    finite = report["finite_controller"]
    assert finite["proof_scope"]["record_theorem_use_permitted"] is False
    assert finite["normalization_partition"][
        "normalizer_may_preempt_physical_ordinary_routes"
    ] is False

    episodes = report["episode_scheduler"]["episode_instantiation"]
    assert episodes["direct_archive_macros"]["direct_paying_leaves"] == 1_987
    assert episodes["source_replacement_macros"]["closed_source_leaves"] == 306
    assert episodes["long_run_normalization"]["physical_flips"] == 0
    assert episodes["terminal_policies"]["inserted_as_paying_episode"] is False
    assert episodes["terminal_policies"]["no_repeat_contract_proved"] is False
    assert episodes["terminal_policies"][
        "charged_once_by_terminal_additive_constant"
    ] is False

    scope = report["proof_scope"]
    assert scope["global_normalization_priority_proved"]
    assert scope["ordinary_runtime_complete_on_normalized_states"]
    assert scope["arbitrary_spectator_gap_abstraction"]
    assert scope["normalized_state_excludes_star_support"]
    assert scope["star_fusion_route_replaced_physically"]
    assert scope["normalization_only_at_episode_boundaries"]
    assert scope["ordinary_macros_execute_atomically"]
    assert scope["paid_prefix_preemption_absent"]
    assert scope["actual_controller_execution_transports_to_episode_chain"]
    assert scope["direct_macro_payments_instantiated"]
    assert scope["replacement_macro_payments_instantiated"]
    assert scope["normalization_payment_instantiated"]
    assert scope["terminal_deficit_excluded_from_paying_chain"]
    assert scope["exceptional_hard_episode_no_repeat"] is False
    assert scope["complete_episode_accounting_telescopes"] is False
    assert scope["controller_total_after_normalization"]
    assert scope["typed_star_induction_required"] is False
    assert scope["record_theorem_use_permitted"] is False
    assert report["open_obligations"] == [
        {
            "kind": "hard-episode-recurrence",
            "leaves": ["8-8c-a", "8-8c-n"],
            "required": (
                "classify exact post-reset physical successors and prove "
                "nonnegative gain on every reachable recurrent cycle, or "
                "replace every deficient hard continuation"
            ),
        }
    ]
