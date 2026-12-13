#!/usr/bin/env python3
"""All-size composition of boundary normalization and ordinary dispatch."""
from __future__ import annotations

import argparse
import json
from pathlib import Path

from verify_episode_scheduler import verify as verify_scheduler
from verify_normalization_priority import verify as verify_priority
from verify_normalized_record_controller import verify as verify_finite_controller
from verify_ordinary_normalized_dispatch import verify as verify_ordinary_alln


def require(scope: object, fields: tuple[str, ...], label: str) -> None:
    if not isinstance(scope, dict):
        raise AssertionError(f"{label} proof scope is missing")
    missing = [field for field in fields if scope.get(field) is not True]
    if missing:
        raise AssertionError(f"{label} fields are unproved: {missing}")


def verify(root: Path | None = None, *, maximum_n: int = 7) -> dict[str, object]:
    if root is None:
        root = Path(__file__).resolve().parents[1]
    root = root.resolve()

    priority = verify_priority(root)
    require(
        priority.get("proof_scope"),
        (
            "long_run_or_normalized_exhaustive",
            "star_fusion_support_is_long",
            "normalized_state_excludes_star_support",
            "contraction_rank_strict",
            "record_theorem_use_permitted",
        ),
        "normalization priority",
    )

    ordinary_alln = verify_ordinary_alln(root)
    require(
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

    scheduler = verify_scheduler(root)
    scheduler_scope = scheduler.get("proof_scope")
    require(
        scheduler_scope,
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
            "exceptional_hard_episode_returns_to_root",
            "exceptional_hard_episode_strict_component_descent",
            "final_canonicalization_charged_separately",
        ),
        "atomic episode scheduler",
    )
    if not isinstance(scheduler_scope, dict):
        raise AssertionError("atomic scheduler proof scope is missing")
    no_repeat = scheduler_scope.get("exceptional_hard_episode_no_repeat") is True
    if scheduler_scope.get("complete_episode_accounting_telescopes") is not no_repeat:
        raise AssertionError("scheduler telescoping flag ignores hard-episode recurrence")
    if scheduler_scope.get("record_theorem_use_permitted") is not no_repeat:
        raise AssertionError("scheduler theorem permission ignores recurrence")

    controller = verify_finite_controller(root, maximum_n=maximum_n)
    if controller.get("status") != "verified":
        raise AssertionError("finite normalized controller did not verify")
    partition = controller.get("normalization_partition")
    if not isinstance(partition, dict):
        raise AssertionError("finite controller partition report is missing")
    for field in (
        "exhaustive",
        "normalization_checked_only_at_root_boundary",
        "normalization_checked_before_paid_flips",
        "ordinary_observations_zero_flip",
        "ordinary_macros_atomic",
        "paid_prefix_preemption_absent",
    ):
        if partition.get(field) is not True:
            raise AssertionError(f"finite scheduler field is false: {field}")
    if partition.get("normalizer_may_preempt_physical_ordinary_routes") is not False:
        raise AssertionError("mid-macro normalization returned")
    if partition.get("ordinary_routes_claimed_verbatim_preserved") is not False:
        raise AssertionError("rejected route-preservation claim returned")

    finite_scope = controller.get("proof_scope")
    require(
        finite_scope,
        (
            "ordinary_runtime_complete",
            "boundary_normalization_interface_verified",
            "normalization_before_paid_flips",
            "ordinary_observations_zero_flip",
            "ordinary_macros_atomic",
            "paid_prefix_preemption_absent",
            "normalized_state_excludes_star_support",
            "star_fusion_route_replaced_physically",
        ),
        "finite normalized controller",
    )
    if finite_scope.get("typed_star_induction_required") is not False:
        raise AssertionError("typed star induction leaked into the controller")
    if finite_scope.get("record_theorem_use_permitted") is not False:
        raise AssertionError("finite controller improperly claimed all-size permission")
    if controller.get("all_size_scheduler_source") is not None:
        raise AssertionError("finite controller retained a hidden all-size source")

    fusion = controller.get("star_fusion")
    if not isinstance(fusion, dict):
        raise AssertionError("star fusion certificate is missing")
    if int(fusion.get("resulting_run_minimum_atoms", 0)) < 3:
        raise AssertionError("star fusion was not placed in the long-run branch")
    if fusion.get("excluded_by_boundary_normalization") is not True:
        raise AssertionError("star support is not removed before dispatch")

    episodes = scheduler.get("episode_instantiation")
    if not isinstance(episodes, dict):
        raise AssertionError("concrete scheduler episode instantiation is missing")
    direct = episodes.get("direct_archive_macros")
    replacements = episodes.get("source_replacement_macros")
    normalization = episodes.get("long_run_normalization")
    terminal = episodes.get("terminal_policies")
    if not isinstance(direct, dict):
        raise AssertionError("direct macro episode report is missing")
    if not isinstance(replacements, dict):
        raise AssertionError("replacement macro episode report is missing")
    if not isinstance(normalization, dict):
        raise AssertionError("normalization episode report is missing")
    if not isinstance(terminal, dict):
        raise AssertionError("terminal episode report is missing")
    if int(direct.get("direct_paying_leaves", -1)) != 1_987:
        raise AssertionError("direct paying episode census changed")
    if direct.get("episode_pays_instantiated") is not True:
        raise AssertionError("direct macro payment premise is uninstantiated")
    if int(replacements.get("closed_source_leaves", -1)) != 306:
        raise AssertionError("replacement episode census changed")
    if replacements.get("episode_pays_instantiated") is not True:
        raise AssertionError("replacement macro payment premise is uninstantiated")
    if normalization.get("physical_flips") != 0:
        raise AssertionError("normalization episode acquired a flip charge")
    if normalization.get("episode_pays_instantiated") is not True:
        raise AssertionError("normalization payment premise is uninstantiated")
    if terminal.get("inserted_as_paying_episode") is not False:
        raise AssertionError("terminal deficit was inserted into the paying chain")
    if terminal.get("charged_once_by_terminal_additive_constant") is not no_repeat:
        raise AssertionError("terminal one-time charge disagrees with recurrence proof")
    if terminal.get("no_repeat_contract_proved") is not no_repeat:
        raise AssertionError("terminal and scheduler recurrence evidence disagree")

    return {
        "schema": "normalized-record-controller-all-n-v3",
        "status": "verified" if no_repeat else "INCOMPLETE",
        "formal_priority": priority,
        "ordinary_normalized_dispatch": ordinary_alln,
        "episode_scheduler": scheduler,
        "finite_controller": controller,
        "algorithm": (
            "at each root boundary, commit realized target bonds and normalize "
            "before any paid flip; if all runs are short, use zero-flip "
            "observations to select and then atomically execute one complete "
            "direct or replacement macro; hard policies physically contract "
            "and root-reset, but their exceptional deficit is not yet proved "
            "to occur only a bounded number of times"
        ),
        "proof_scope": {
            "global_normalization_priority_proved": True,
            "ordinary_runtime_complete_on_normalized_states": True,
            "arbitrary_spectator_gap_abstraction": True,
            "normalized_state_excludes_star_support": True,
            "star_fusion_route_replaced_physically": True,
            "normalization_only_at_episode_boundaries": True,
            "ordinary_macros_execute_atomically": True,
            "paid_prefix_preemption_absent": True,
            "actual_controller_execution_transports_to_episode_chain": True,
            "direct_macro_payments_instantiated": True,
            "replacement_macro_payments_instantiated": True,
            "normalization_payment_instantiated": True,
            "terminal_deficit_excluded_from_paying_chain": True,
            "exceptional_hard_episode_no_repeat": no_repeat,
            "complete_episode_accounting_telescopes": no_repeat,
            "controller_total_after_normalization": True,
            "typed_star_induction_required": False,
            "record_theorem_use_permitted": no_repeat,
        },
        "open_obligations": [] if no_repeat else [
            {
                "kind": "hard-episode-recurrence",
                "leaves": ["8-8c-a", "8-8c-n"],
                "required": (
                    "classify exact post-reset physical successors and prove "
                    "nonnegative gain on every reachable recurrent cycle, or "
                    "replace every deficient hard continuation"
                ),
            }
        ],
    }


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--root", type=Path)
    parser.add_argument("--maximum-n", type=int, default=7)
    parser.add_argument("--json-out", type=Path)
    args = parser.parse_args()
    report = verify(args.root, maximum_n=args.maximum_n)
    rendered = json.dumps(report, indent=2, sort_keys=True) + "\n"
    print(rendered, end="")
    if args.json_out is not None:
        args.json_out.write_text(rendered, encoding="utf-8")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
