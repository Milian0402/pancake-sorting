#!/usr/bin/env python3
"""Detailed fail-closed gate for the repaired 1799/1100 theorem.

Every all-size claim is checked at the layer that proves it:

* finite policy tables certify rows, energy and local projection classes but
  explicitly withhold theorem permission;
* the anchored physical runtime constructs and advances stable-identity target
  cycle histories before projection;
* the long-block theorem instantiates every recursive initial state and
  preserves potential through arbitrary target-derived traces;
* the ordinary branch has a universal normalized root partition and arbitrary
  spectator-gap abstraction;
* the episode scheduler normalizes only at root boundaries before paid flips
  and executes each ordinary macro atomically.
"""
from __future__ import annotations

import argparse
import json
from pathlib import Path

from audit_hard_recurrence import verify as verify_hard_recurrence
from verify_anchored_policy_alln import verify as verify_hard_terminal
from verify_committed_bond_lifting import build_report as verify_lifting
from verify_committed_bond_outer_reset import build_report as verify_outer_reset
from verify_cyclic_run_canonicalization import build_report as verify_terminal
from verify_normalized_record_controller_alln import verify as verify_controller
from verify_persistent_9_9i_certificate import verify as verify_persistent_9_9i
from verify_published_certificate import (
    EXPECTED_CASES,
    EXPECTED_STAR_CASE,
    parse_certificate,
    read_certificate,
    verify_file as verify_archive,
)
from verify_record_source_replacements import verify as verify_replacements


A = 1799
B = 2395
C = 1100
EXPECTED_PHYSICAL = 2295
EXPECTED_DIRECT_PAYING = 1987
EXPECTED_DEFICIENT = 308
EXPECTED_FINITE_REPLACEMENTS = 306
HARD_LEAVES = {"8-8c-a", "8-8c-n"}
EXPECTED_TERMINAL_DEFICIT = 1501
EXPECTED_TERMINAL_CANONICALIZATION_FLIPS = 4
EXPECTED_ADDITIVE_POTENTIAL = 5901


def require_true(scope: object, fields: tuple[str, ...], label: str) -> None:
    if not isinstance(scope, dict):
        raise AssertionError(f"{label} proof scope is missing")
    missing = [field for field in fields if scope.get(field) is not True]
    if missing:
        raise AssertionError(f"{label} fields are unproved: {missing}")


def replacement_report(root: Path) -> dict[str, object]:
    data = root / "data"
    return verify_replacements(
        data / "published_18_11_certificate.txt.gz",
        data / "record_source_roots.tsv",
        data / "record_source_fixed_paths.tsv",
        data / "record_source_observation_manifest.json",
        data / "record_source_observation_cases.tsv",
        data / "record_source_observation_paths.tsv",
        data / "record_source_second_observation_manifest.json",
        data / "record_source_second_observation_cases.tsv",
        data / "record_source_second_observation_paths.tsv",
    )


def build_report(root: Path, *, full: bool = False) -> dict[str, object]:
    root = root.resolve()
    data = root / "data"
    certificate = data / "published_18_11_certificate.txt.gz"

    archive = verify_archive(certificate)
    cases = parse_certificate(read_certificate(certificate).decode("ascii"))
    if len(cases) != EXPECTED_CASES:
        raise AssertionError("archive case census changed")
    physical = [case for case in cases if case.name != EXPECTED_STAR_CASE]
    if len(physical) != EXPECTED_PHYSICAL:
        raise AssertionError("physical leaf census changed")
    if any(case.delta_singletons + case.delta_blocks >= 0 for case in physical):
        raise AssertionError("an archived physical macro lacks component descent")

    replacements = replacement_report(root)
    if replacements.get("record_theorem_proved") is not False:
        raise AssertionError("finite replacement layer claimed the global theorem")
    if int(replacements.get("closed_source_leaves", -1)) != 306:
        raise AssertionError("finite replacement census changed")
    if set(replacements.get("open_source_leaves", ())) != HARD_LEAVES:
        raise AssertionError("unexpected finite replacement frontier")
    if replacements.get("negative_search_results_used") is not False:
        raise AssertionError("negative search result entered the proof")

    terminal = verify_hard_terminal(certificate, data)
    terminal_scope = terminal.get("proof_scope")
    require_true(
        terminal_scope,
        (
            "target_component_walk_simulation_proved",
            "physical_history_constructed_and_advanced",
            "target_cycle_connectivity_instantiated",
            "actual_target_bond_checked_before_projection",
            "block_anchor_return_port_proved",
            "forgotten_component_identity_preserved",
            "anchor_close_iff_all_components_visited",
            "finite_projection_classes_exhaustive",
            "physical_history_to_exact_policy_row_executable",
            "finite_policy_edges_are_actual_target_bonds",
        ),
        "hard terminal runtime",
    )
    if not isinstance(terminal_scope, dict):
        raise AssertionError("hard terminal proof scope is missing")
    for field in (
        "physical_component_cycle_simulation_proved",
        "physical_stack_contiguity_at_close_proved",
        "opaque_gaps_eliminated_at_close",
        "record_theorem_use_permitted",
    ):
        if terminal_scope.get(field) is not False:
            raise AssertionError(f"hard terminal scope must fail closed: {field}")
    runtime = terminal.get("physical_runtime")
    if not isinstance(runtime, dict):
        raise AssertionError("hard terminal physical runtime is missing")
    for field in (
        "cycles",
        "visible_advances",
        "hidden_advances",
        "exact_wraparound_closures",
        "forgetting_history_checks",
        "source_target_bond_checks",
        "target_incoming_bond_checks",
    ):
        if int(runtime.get(field, 0)) <= 0:
            raise AssertionError(f"hard terminal runtime missed {field}")

    finite_terminal = terminal.get("finite_policy_projection")
    if not isinstance(finite_terminal, dict):
        raise AssertionError("hard terminal finite projection is missing")
    finite_scope = finite_terminal.get("finite_scope")
    if not isinstance(finite_scope, dict):
        raise AssertionError("hard terminal finite scope is missing")
    if finite_scope.get("record_theorem_use_permitted") is not False:
        raise AssertionError("finite terminal table improperly claimed theorem permission")
    if finite_terminal.get("all_size_history_source") is not None:
        raise AssertionError("finite terminal table retained hidden all-size evidence")
    finite_policies = finite_terminal.get("policies")
    if not isinstance(finite_policies, list):
        raise AssertionError("hard terminal finite policy list is malformed")
    if {row.get("leaf") for row in finite_policies} != HARD_LEAVES:
        raise AssertionError("hard terminal finite policy leaf set changed")
    for policy in finite_policies:
        if int(policy.get("immediate_anchor_projection_classes", 0)) <= 0:
            raise AssertionError("one-component anchor projection was not checked")
        if int(policy.get("anchor_return_projection_classes", 0)) <= 0:
            raise AssertionError("anchor return projection was not checked")
        if policy.get("hidden_shapes") != [
            "forward-block",
            "reverse-block",
            "singleton",
        ]:
            raise AssertionError("hidden terminal projection shapes changed")

    local_terminal = finite_terminal.get("local_policy_certificate")
    if not isinstance(local_terminal, dict):
        raise AssertionError("hard terminal local certificate is missing")
    if local_terminal.get("status") != "verified-local-no-repeat-contract-open":
        raise AssertionError("hard terminal local certificate failed")
    local_policies = local_terminal.get("policies")
    if not isinstance(local_policies, list):
        raise AssertionError("hard terminal local policy list is malformed")
    if {row.get("leaf") for row in local_policies} != HARD_LEAVES:
        raise AssertionError("hard terminal local policy leaf set changed")
    for policy in local_policies:
        if policy.get("anchored_scan_rank_proved") is not True:
            raise AssertionError(
                f"{policy.get('leaf')}: anchored terminal scan lacks a strict rank"
            )
        formal_rank = policy.get("formal_scan_rank")
        if not isinstance(formal_rank, dict) or formal_rank.get(
            "status"
        ) != "verified":
            raise AssertionError(
                f"{policy.get('leaf')}: formal anchored-scan rank failed"
            )
        if int(policy.get("compiled_terminal_artifacts", 0)) <= 0:
            raise AssertionError(
                f"{policy.get('leaf')}: terminal policy has no compiled close marker"
            )
        if int(policy.get("anchor_close_physical_sinks", -1)) != 0:
            raise AssertionError("an anchor close was still treated as physical terminal")
        if int(policy.get("physical_contraction_witnesses", 0)) != 69:
            raise AssertionError("hard leaf physical contraction census changed")
        if policy.get("strict_component_descent") is not True:
            raise AssertionError("hard close does not physically contract")
        if policy.get("root_reset_after_contraction") is not True:
            raise AssertionError("hard close does not return to root")
        if policy.get("no_repeat_proved_locally") is not False:
            raise AssertionError("local hard policy claimed nonrecurrence")
    if local_terminal.get("record_theorem_use_permitted") is not False:
        raise AssertionError("local hard repair claimed a global coefficient")

    terminal_canonicalization = verify_terminal(maximum_n=10 if full else 8)
    if terminal_canonicalization.get("status") != "verified":
        raise AssertionError("terminal cyclic-run canonicalization status changed")
    if int(terminal_canonicalization.get("maximum_flips", -1)) != (
        EXPECTED_TERMINAL_CANONICALIZATION_FLIPS
    ):
        raise AssertionError("terminal canonicalization bound changed")
    formal_terminal = terminal_canonicalization.get("formal_list_identity")
    if not isinstance(formal_terminal, dict) or formal_terminal.get(
        "status"
    ) != "verified":
        raise AssertionError("formal terminal list identity failed")
    terminal_scope = terminal_canonicalization.get("proof_scope")
    if not isinstance(terminal_scope, dict):
        raise AssertionError("terminal canonicalization scope is missing")
    if terminal_scope.get("rotation_words_verified") is not True:
        raise AssertionError("terminal rotation words are unverified")
    if terminal_scope.get("all_size_cycle_path_orientation_proved") is not True:
        raise AssertionError("terminal path orientation theorem is missing")
    if terminal_scope.get("all_size_cycle_run_representation_proved") is not True:
        raise AssertionError("terminal graph bridge is missing")
    if terminal_scope.get("record_theorem_use_permitted") is not True:
        raise AssertionError("proved terminal lemma withheld theorem permission")

    terminal_deficit = int(
        local_terminal.get("maximum_one_time_terminal_deficit", -1)
    )
    additive_constant = int(
        local_terminal.get("additive_potential_constant", -1)
    )
    terminal_canonicalization_flips = int(
        local_terminal.get("terminal_canonicalization_flips", -1)
    )
    if terminal_deficit != EXPECTED_TERMINAL_DEFICIT:
        raise AssertionError("conditional hard-episode deficit changed")
    if terminal_canonicalization_flips != EXPECTED_TERMINAL_CANONICALIZATION_FLIPS:
        raise AssertionError("hard terminal canonicalization charge changed")
    if additive_constant != terminal_deficit + terminal_canonicalization_flips * C:
        raise AssertionError("terminal additive accounting is inconsistent")
    if additive_constant != EXPECTED_ADDITIVE_POTENTIAL:
        raise AssertionError("hard terminal additive constant changed")

    controller_alln = verify_controller(root, maximum_n=7 if full else 6)
    require_true(
        controller_alln.get("proof_scope"),
        (
            "global_normalization_priority_proved",
            "ordinary_runtime_complete_on_normalized_states",
            "arbitrary_spectator_gap_abstraction",
            "normalized_state_excludes_star_support",
            "star_fusion_route_replaced_physically",
            "normalization_only_at_episode_boundaries",
            "ordinary_macros_execute_atomically",
            "paid_prefix_preemption_absent",
            "actual_controller_execution_transports_to_episode_chain",
            "controller_total_after_normalization",
        ),
        "all-size normalized controller",
    )
    controller_scope = controller_alln.get("proof_scope")
    if not isinstance(controller_scope, dict):
        raise AssertionError("all-size normalized controller scope is missing")
    if controller_scope.get("exceptional_hard_episode_no_repeat") is not False:
        raise AssertionError("hard-episode nonrecurrence was not proved")
    if controller_scope.get("complete_episode_accounting_telescopes") is not False:
        raise AssertionError("global accounting ignored hard-episode recurrence")
    if controller_scope.get("record_theorem_use_permitted") is not False:
        raise AssertionError("incomplete controller claimed theorem permission")
    if controller_alln["proof_scope"].get(
        "typed_star_induction_required"
    ) is not False:
        raise AssertionError("typed star induction leaked into the controller")

    finite_controller = controller_alln.get("finite_controller")
    if not isinstance(finite_controller, dict):
        raise AssertionError("finite normalized controller is missing")
    finite_controller_scope = finite_controller.get("proof_scope")
    if not isinstance(finite_controller_scope, dict):
        raise AssertionError("finite controller scope is missing")
    if finite_controller_scope.get("record_theorem_use_permitted") is not False:
        raise AssertionError("finite controller improperly claimed theorem permission")
    partition = finite_controller.get("normalization_partition")
    if not isinstance(partition, dict) or partition.get("exhaustive") is not True:
        raise AssertionError("boundary normalizer partition is incomplete")
    for field in (
        "normalization_checked_only_at_root_boundary",
        "normalization_checked_before_paid_flips",
        "ordinary_observations_zero_flip",
        "ordinary_macros_atomic",
        "paid_prefix_preemption_absent",
    ):
        if partition.get(field) is not True:
            raise AssertionError(f"finite boundary scheduler missed {field}")
    if partition.get("normalizer_may_preempt_physical_ordinary_routes") is not False:
        raise AssertionError("normalizer can abandon a paid ordinary prefix")

    ordinary_alln = controller_alln.get("ordinary_normalized_dispatch")
    if not isinstance(ordinary_alln, dict):
        raise AssertionError("all-size ordinary dispatcher is missing")
    require_true(
        ordinary_alln.get("proof_scope"),
        (
            "normalized_root_case_total",
            "normalized_root_case_unique",
            "arbitrary_spectator_gap_abstraction",
            "all_observation_cells_covered",
            "all_coverage_edges_zero_flip",
            "typed_induction_target_absent",
            "ordinary_runtime_complete_on_normalized_states",
            "record_theorem_use_permitted",
        ),
        "ordinary normalized dispatch",
    )

    scheduler = controller_alln.get("episode_scheduler")
    if not isinstance(scheduler, dict):
        raise AssertionError("atomic episode scheduler is missing")
    require_true(
        scheduler.get("proof_scope"),
        (
            "normalization_only_at_episode_boundaries",
            "normalization_before_paid_flips",
            "observation_dispatch_zero_flip",
            "ordinary_macros_execute_atomically",
            "mid_macro_normalization_forbidden",
            "paid_prefix_preemption_absent",
            "actual_controller_execution_transports_to_episode_chain",
            "direct_macro_payments_instantiated",
            "replacement_macro_payments_instantiated",
            "normalization_payment_instantiated",
            "terminal_deficit_excluded_from_paying_chain",
        ),
        "atomic episode scheduler",
    )
    scheduler_scope = scheduler.get("proof_scope")
    if not isinstance(scheduler_scope, dict):
        raise AssertionError("atomic scheduler scope is missing")
    for field in (
        "exceptional_hard_episode_no_repeat",
        "complete_episode_accounting_telescopes",
        "record_theorem_use_permitted",
    ):
        if scheduler_scope.get(field) is not False:
            raise AssertionError(f"scheduler must fail closed: {field}")
    episodes = scheduler.get("episode_instantiation")
    if not isinstance(episodes, dict):
        raise AssertionError("concrete episode instantiation is missing")
    direct_episodes = episodes.get("direct_archive_macros")
    replacement_episodes = episodes.get("source_replacement_macros")
    normalization_episode = episodes.get("long_run_normalization")
    terminal_episodes = episodes.get("terminal_policies")
    if not isinstance(direct_episodes, dict):
        raise AssertionError("direct archive episode evidence is missing")
    if not isinstance(replacement_episodes, dict):
        raise AssertionError("replacement episode evidence is missing")
    if not isinstance(normalization_episode, dict):
        raise AssertionError("normalization episode evidence is missing")
    if not isinstance(terminal_episodes, dict):
        raise AssertionError("terminal episode evidence is missing")

    if int(direct_episodes.get("physical_leaves", -1)) != EXPECTED_PHYSICAL:
        raise AssertionError("scheduler physical leaf census changed")
    if int(direct_episodes.get("direct_paying_leaves", -1)) != (
        EXPECTED_DIRECT_PAYING
    ):
        raise AssertionError("scheduler direct-paying leaf census changed")
    if int(direct_episodes.get("deficient_leaves", -1)) != EXPECTED_DEFICIENT:
        raise AssertionError("scheduler deficient leaf census changed")
    if int(direct_episodes.get("maximum_direct_debt", 1)) > 0:
        raise AssertionError("scheduler admitted a nonpaying direct macro")
    if direct_episodes.get("episode_pays_instantiated") is not True:
        raise AssertionError("direct macro payment premise is uninstantiated")

    if int(replacement_episodes.get("closed_source_leaves", -1)) != (
        EXPECTED_FINITE_REPLACEMENTS
    ):
        raise AssertionError("scheduler replacement leaf census changed")
    if set(replacement_episodes.get("open_terminal_leaves", ())) != HARD_LEAVES:
        raise AssertionError("scheduler terminal frontier changed")
    if int(replacement_episodes.get("minimum_replacement_slack", -1)) < 0:
        raise AssertionError("scheduler admitted a negative-slack replacement")
    if int(replacement_episodes.get("minimum_replacement_contraction", 0)) < 1:
        raise AssertionError("scheduler admitted a noncontracting replacement")
    if replacement_episodes.get("episode_pays_instantiated") is not True:
        raise AssertionError("replacement macro payment premise is uninstantiated")

    if normalization_episode.get("physical_flips") != 0:
        raise AssertionError("normalization acquired a physical flip")
    if normalization_episode.get("potential_change") != 0:
        raise AssertionError("normalization changed committed potential")
    if normalization_episode.get("size_change") != -1:
        raise AssertionError("normalization lacks strict outer-rank descent")
    if normalization_episode.get("episode_pays_instantiated") is not True:
        raise AssertionError("normalization payment premise is uninstantiated")

    if set(terminal_episodes.get("leaves", ())) != HARD_LEAVES:
        raise AssertionError("scheduler terminal policy leaf set changed")
    if terminal_episodes.get("inserted_as_paying_episode") is not False:
        raise AssertionError("bounded terminal deficit entered the paying chain")
    if terminal_episodes.get("charged_once_by_terminal_additive_constant") is not False:
        raise AssertionError("unproved terminal deficit was charged exactly once")
    if terminal_episodes.get("no_repeat_contract_proved") is not False:
        raise AssertionError("terminal episode claimed nonrecurrence")

    long_block = finite_controller.get("long_block_contraction")
    if not isinstance(long_block, dict):
        raise AssertionError("long-block all-size report is missing")
    require_true(
        long_block.get("proof_scope"),
        (
            "external_ports_preserved",
            "target_derived_reset_bits_equal",
            "component_boundary_flips_lifted",
            "commit_all_resets_lifted",
            "arbitrary_mixed_traces_lifted",
            "recursive_initial_state_valid",
            "trace_validity_preserved",
            "singleton_block_potential_preserved",
            "recursive_size_rank_strict",
            "record_theorem_use_permitted",
        ),
        "long-block trace",
    )
    formal_long_block = long_block.get("formal_controller_bisimulation")
    if not isinstance(formal_long_block, dict) or formal_long_block.get(
        "source"
    ) != "proof/LongBlockTraceValidity.lean":
        raise AssertionError("trace-valid long-block module was not compiled")

    lifting = verify_lifting(6 if full else 4)
    outer_reset = verify_outer_reset(7 if full else 5)
    expected_weights = {"singleton": A, "block": B, "flip": C}
    if lifting.get("weights") != expected_weights:
        raise AssertionError("committed-bond lifting weight triple changed")
    if outer_reset.get("weights") != expected_weights:
        raise AssertionError("outer-reset weight triple changed")
    if B > 2 * A:
        raise AssertionError("potential envelope Phi <= 1799*n is false")

    ordinary_runtime = ordinary_alln.get("ordinary_runtime")
    if not isinstance(ordinary_runtime, dict):
        raise AssertionError("ordinary runtime report is missing")
    if ordinary_runtime.get("ordinary_runtime_complete") is not True:
        raise AssertionError("ordinary runtime is incomplete")
    termination = finite_controller.get("termination")
    if not isinstance(termination, dict):
        raise AssertionError("controller termination report is missing")
    for field in (
        "long_block_rule_strictly_decreases_n",
        "ordinary_physical_episode_strictly_decreases_components",
        "ordinary_observation_route_strictly_decreases_remaining_tree_depth",
    ):
        if termination.get(field) is not True:
            raise AssertionError(f"global rank missed {field}")

    archive_deficient = int(replacements["archive_deficient_leaves"])
    if archive_deficient != EXPECTED_DEFICIENT:
        raise AssertionError("archive deficient leaf census changed")
    if archive_deficient != int(direct_episodes["deficient_leaves"]):
        raise AssertionError("replacement and scheduler deficient censuses disagree")
    direct_paying = int(direct_episodes["direct_paying_leaves"])
    if direct_paying != EXPECTED_DIRECT_PAYING:
        raise AssertionError("direct-paying physical leaf census changed")
    if (
        direct_paying
        + EXPECTED_FINITE_REPLACEMENTS
        + len(HARD_LEAVES)
        != EXPECTED_PHYSICAL
    ):
        raise AssertionError("physical leaf partition is incomplete")

    two_return = verify_persistent_9_9i(data)
    if two_return.get("physical_certificate_sound") is not False:
        raise AssertionError(
            "two-return certificate did not expose its physical counterexample"
        )
    if two_return.get("record_theorem_use_permitted") is not False:
        raise AssertionError("refuted two-return interface claimed theorem permission")
    completion_counterexample = two_return.get("physical_completion_counterexample")
    if not isinstance(completion_counterexample, dict):
        raise AssertionError("two-return completion counterexample is missing")
    if int(completion_counterexample.get("symbolic_slack", 0)) != 92:
        raise AssertionError("two-return symbolic witness changed")
    if int(completion_counterexample.get("actual_slack", 0)) != -2910:
        raise AssertionError("two-return physical counterexample changed")

    recurrence = verify_hard_recurrence(root)
    if recurrence.get("record_theorem_use_permitted") is not False:
        raise AssertionError("hard recurrence audit claimed theorem permission")
    if recurrence.get("universal_root_reweighting_feasible") is not False:
        raise AssertionError("hard recurrence obstruction disappeared")
    if recurrence.get("physical_nonrecurrence_proved") is not False:
        raise AssertionError("hard recurrence audit claimed physical nonrecurrence")

    completion_obligation = {
        "kind": "persistent-9-9i-completion-state",
        "mode": completion_counterexample["mode_id"],
        "counterexample_actual_slack": completion_counterexample["actual_slack"],
        "required": two_return["smallest_open_lemma"],
    }

    recurrence_obligation = {
        "kind": "hard-episode-recurrence",
        "leaves": sorted(HARD_LEAVES),
        "required": recurrence["exact_successor_obligation"],
    }

    return {
        "schema": "near-record-global-bound-repaired-v5",
        "status": "INCOMPLETE",
        "record_theorem_proved": False,
        "claimed_bound": None,
        "candidate_bound": "f(n) <= 1799*n/1100 + O(1)",
        "published_coefficient": "18/11",
        "improvement": "1/1100",
        "weights": expected_weights,
        "potential": "Phi = 1799*S + 2395*B",
        "potential_envelope": "Phi <= 1799*n",
        "episode_inequality": (
            "for each complete root-boundary episode, "
            "1100*physical_flips + Phi(next boundary) <= Phi(current boundary)"
        ),
        "archive": {
            "sha256": archive["sha256"],
            "cases": archive["cases"],
            "physical_leaves": len(physical),
            "deficient_leaves": archive_deficient,
            "direct_paying_leaves": direct_paying,
            "finite_replacement_leaves": EXPECTED_FINITE_REPLACEMENTS,
            "terminal_policy_leaves": sorted(HARD_LEAVES),
            "partition_complete": True,
        },
        "hard_terminal_all_n": terminal,
        "normalized_controller_all_n": controller_alln,
        "normalized_controller": finite_controller,
        "ordinary_normalized_dispatch": ordinary_alln,
        "episode_scheduler": scheduler,
        "persistent_9_9i_two_return": two_return,
        "hard_recurrence_audit": recurrence,
        "terminal_canonicalization": terminal_canonicalization,
        "committed_bond_lifting": {
            "status": lifting["status"],
            "small_state_transport": lifting["small_state_transport"],
        },
        "commit_all_outer_reset": {
            "status": outer_reset["status"],
            "small_state_reset": outer_reset["small_state_reset"],
        },
        "termination": {
            "rank": (
                "lexicographic (n, committed component count, remaining "
                "finite tree depth); hard terminal policies use (unvisited "
                "physical cycle components, residual policy DAG distance)"
            ),
            "strict": True,
        },
        "maximum_conditional_one_time_terminal_deficit": terminal_deficit,
        "terminal_canonicalization_flips": terminal_canonicalization_flips,
        "conditional_additive_potential_constant": additive_constant,
        "conditional_additive_flip_constant_upper_bound": (
            additive_constant + C - 1
        ) // C,
        "open_obligations": [completion_obligation, recurrence_obligation],
        "verified_partial_argument": (
            "the anchored runtime advances an actual stable-identity target "
            "History before finite projection and an executable representation "
            "adapter selects the exact retained policy row; the scheduler's "
            "concrete execution trace derives its paying episode chain and "
            "normalizes only at root boundaries before paid flips; normalized states enter a "
            "universal nine-case root partition with arbitrary spectator gaps "
            "and complete zero-flip observation coverage; one complete ordinary "
            "macro then executes atomically and pays before the next boundary; "
            "long-run contraction preserves potential and arbitrary "
            "target-derived traces while lowering n; each hard close has a "
            "real physical contraction and root reset; exact post-reset "
            "successors are not yet retained, and the positional two-return "
            "interface has a verified physical completion counterexample, so a "
            "bounded exceptional charge cannot be used in the global coefficient"
        ),
    }


def main() -> int:
    root = Path(__file__).resolve().parents[1]
    parser = argparse.ArgumentParser()
    parser.add_argument("--full", action="store_true")
    parser.add_argument("--json-out", type=Path)
    args = parser.parse_args()
    report = build_report(root, full=args.full)
    rendered = json.dumps(report, indent=2, sort_keys=True) + "\n"
    print(rendered, end="")
    if args.json_out is not None:
        args.json_out.write_text(rendered, encoding="utf-8")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
