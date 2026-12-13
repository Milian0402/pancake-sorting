from __future__ import annotations

from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))

from verify_near_record_global_bound_repaired import build_report


def test_detailed_global_gate_reports_remaining_obligations() -> None:
    root = Path(__file__).resolve().parents[1]
    report = build_report(root, full=False)

    assert report["status"] == "INCOMPLETE"
    assert report["record_theorem_proved"] is False
    assert report["claimed_bound"] is None
    assert report["candidate_bound"] == "f(n) <= 1799*n/1100 + O(1)"
    assert report["archive"]["direct_paying_leaves"] == 1987
    assert report["archive"]["deficient_leaves"] == 308
    assert report["archive"]["finite_replacement_leaves"] == 306
    assert report["archive"]["terminal_policy_leaves"] == [
        "8-8c-a",
        "8-8c-n",
    ]
    assert report["archive"]["partition_complete"]

    terminal = report["hard_terminal_all_n"]
    terminal_scope = terminal["proof_scope"]
    assert terminal_scope["target_component_walk_simulation_proved"]
    assert terminal_scope["physical_history_constructed_and_advanced"]
    assert terminal_scope["actual_target_bond_checked_before_projection"]
    assert terminal_scope["physical_stack_contiguity_at_close_proved"] is False
    assert terminal_scope["record_theorem_use_permitted"] is False
    local = terminal["finite_policy_projection"]["local_policy_certificate"]
    assert local["anchor_close_terminal_sink_used"] is False
    assert local["maximum_anchor_close_continuation_deficit"] == 905
    assert local["no_repeat_proved_locally"] is False

    controller = report["normalized_controller_all_n"]
    controller_scope = controller["proof_scope"]
    assert controller_scope["ordinary_runtime_complete_on_normalized_states"]
    assert controller_scope["paid_prefix_preemption_absent"]
    assert controller_scope["exceptional_hard_episode_no_repeat"] is False
    assert controller_scope["complete_episode_accounting_telescopes"] is False
    assert controller_scope["record_theorem_use_permitted"] is False

    episodes = report["episode_scheduler"]["episode_instantiation"]
    assert episodes["direct_archive_macros"]["direct_paying_leaves"] == 1987
    assert episodes["source_replacement_macros"]["closed_source_leaves"] == 306
    hard = episodes["terminal_policies"]
    assert hard["physical_contraction_witnesses"] == 138
    assert hard["maximum_continuation_flips"] == 3
    assert hard["maximum_continuation_deficit"] == 905
    assert hard["charged_once_by_terminal_additive_constant"] is False

    recurrence = report["hard_recurrence_audit"]
    assert recurrence["universal_root_reweighting_feasible"] is False
    assert recurrence["physical_nonrecurrence_proved"] is False
    assert [row["kind"] for row in report["open_obligations"]] == [
        "persistent-9-9i-completion-state",
        "hard-episode-recurrence",
    ]
    two_return = report["persistent_9_9i_two_return"]
    assert two_return["physical_certificate_sound"] is False
    assert two_return["physical_completion_counterexample"]["actual_slack"] == -2910
    assert report["maximum_conditional_one_time_terminal_deficit"] == 1501
    assert report["terminal_canonicalization_flips"] == 4
    assert report["conditional_additive_potential_constant"] == 1501 + 4 * 1100
