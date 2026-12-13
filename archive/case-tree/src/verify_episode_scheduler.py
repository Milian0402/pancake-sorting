#!/usr/bin/env python3
"""Verify and instantiate the boundary-only atomic episode scheduler.

Normalization is evaluated after commit-all at a root episode boundary, before
any paid prefix reversal. If no long run exists, observation-only dispatch
selects one complete ordinary macro, which executes atomically under its
existing certificate. The normalizer is not re-entered during that macro.

The abstract Lean field ``Episode.pays`` is instantiated here for every
concrete episode class:

* 1,987 archived physical macros pay directly at weights (1799,2395,1100);
* 302 executable source-replacement policies have nonnegative independently
  replayed slack on all 1,245 observation outcomes, while four additional
  deficient archive branches are structurally impossible;
* long-run normalization has zero flips, preserves potential, and lowers n;
* the two exceptional hard policies are not inserted as paying episodes;
  each may use one bounded deficit to make a physical contraction and return
  to the root, after which ordinary paying episodes continue;
* final cyclic-run canonicalization is charged separately by four flips.
"""
from __future__ import annotations

import argparse
from collections import Counter
import hashlib
import json
import subprocess
from pathlib import Path

from verify_anchored_terminal_repairs import verify as verify_terminal_repairs
from verify_long_block_controller_bisimulation import (
    formal_proof as verify_long_block_formal,
    verify_target_boundary_identity,
)
from verify_normalization_priority import verify as verify_priority
from verify_ordinary_normalized_dispatch import verify as verify_dispatch
from verify_published_certificate import (
    EXPECTED_STAR_CASE,
    parse_certificate,
    read_certificate,
    verify_file,
)
from verify_record_source_replacements import (
    EXPECTED_IMPOSSIBLE,
    archive_source_case,
    choose_first_observation,
    fingerprint,
    load_cases,
    load_manifest,
    load_result_rows,
    near_record_score,
    replay_positive,
    structurally_impossible,
)


FORMAL_SOURCE = "proof/EpisodeScheduler.lean"
A = 1799
B = 2395
C = 1100
HARD_LEAVES = {"8-8c-a", "8-8c-n"}


def formal_proof(root: Path) -> dict[str, object]:
    source = root / FORMAL_SOURCE
    checked = subprocess.run(
        ["lean", str(source)],
        cwd=root,
        text=True,
        capture_output=True,
        check=False,
    )
    if checked.returncode != 0:
        raise AssertionError(
            "Lean rejected the atomic episode scheduler:\n"
            + checked.stdout
            + checked.stderr
        )
    return {
        "status": "verified",
        "source": FORMAL_SOURCE,
        "sha256": hashlib.sha256(source.read_bytes()).hexdigest(),
        "toolchain": subprocess.run(
            ["lean", "--version"],
            cwd=root,
            text=True,
            capture_output=True,
            check=True,
        ).stdout.strip(),
        "theorems": [
            "chain_pays",
            "normalization_has_zero_charge",
            "positive_flip_action_is_complete_macro",
            "normalization_rank_strict",
            "execution_to_chain",
            "execution_pays",
            "execution_paid_steps_are_complete",
            "run_pays",
            "exceptional_allowance_is_single",
            "run_with_final_canonicalization_pays",
        ],
    }


def evidence_digest(rows: object) -> str:
    encoded = json.dumps(rows, separators=(",", ":"), sort_keys=True).encode()
    return hashlib.sha256(encoded).hexdigest()


def instantiate_direct_macros(root: Path) -> dict[str, object]:
    certificate = root / "data/published_18_11_certificate.txt.gz"
    archive = verify_file(certificate)
    cases = parse_certificate(read_certificate(certificate).decode("ascii"))
    physical = [case for case in cases if case.name != EXPECTED_STAR_CASE]
    debts = {
        case.name: (
            A * case.delta_singletons
            + B * case.delta_blocks
            + C * case.flips
        )
        for case in physical
    }
    direct = {name: debt for name, debt in debts.items() if debt <= 0}
    deficient = {name: debt for name, debt in debts.items() if debt > 0}
    if len(physical) != 2_295:
        raise AssertionError("physical archive leaf census changed")
    if len(direct) != 1_987:
        raise AssertionError("direct-paying archive leaf census changed")
    if len(deficient) != 308:
        raise AssertionError("deficient archive leaf census changed")
    if max(direct.values(), default=1) > 0:
        raise AssertionError("a direct ordinary macro does not pay")
    component_drops = {
        case.name: -(case.delta_singletons + case.delta_blocks)
        for case in physical
        if case.name in direct
    }
    if min(component_drops.values(), default=0) < 1:
        raise AssertionError("a direct ordinary macro lacks component descent")
    witnesses = sorted((name, -debt) for name, debt in direct.items())
    return {
        "archive_sha256": archive["sha256"],
        "physical_leaves": len(physical),
        "direct_paying_leaves": len(direct),
        "deficient_leaves": len(deficient),
        "maximum_direct_debt": max(direct.values()),
        "minimum_direct_slack": min(-debt for debt in direct.values()),
        "minimum_component_contraction": min(component_drops.values()),
        "payment_witnesses": len(witnesses),
        "payment_witness_sha256": evidence_digest(witnesses),
        "payment_inequality": "1100 * flips + Phi(after) <= Phi(before)",
        "episode_pays_instantiated": True,
    }


def instantiate_replacement_macros(root: Path) -> dict[str, object]:
    data = root / "data"
    certificate = data / "published_18_11_certificate.txt.gz"
    archive = parse_certificate(read_certificate(certificate).decode("ascii"))
    deficient = {
        case.name: case
        for case in archive
        if case.name != EXPECTED_STAR_CASE and near_record_score(case) > 0
    }
    if len(deficient) != 308:
        raise AssertionError("source replacement frontier is not the 308 deficient leaves")

    roots = load_cases(data / "record_source_roots.tsv")
    fixed_rows = load_result_rows(data / "record_source_fixed_paths.tsv")
    first_manifest = load_manifest(
        data / "record_source_observation_manifest.json", "leaf"
    )
    first_cases = load_cases(data / "record_source_observation_cases.tsv")
    first_rows = load_result_rows(data / "record_source_observation_paths.tsv")
    second_manifest = load_manifest(
        data / "record_source_second_observation_manifest.json", "parent"
    )
    second_cases = load_cases(data / "record_source_second_observation_cases.tsv")
    second_rows = load_result_rows(
        data / "record_source_second_observation_paths.tsv"
    )
    if set(roots) != set(deficient):
        raise AssertionError("replacement roots do not equal the deficient archive set")

    methods: Counter[str] = Counter()
    impossible: set[str] = set()
    open_leaves: set[str] = set()
    executable_leaves: set[str] = set()
    witnesses = []
    nested_observations = 0
    for leaf in sorted(roots):
        if fingerprint(roots[leaf]) != fingerprint(
            archive_source_case(deficient[leaf].states[0])
        ):
            raise AssertionError(f"{leaf}: replacement root changed")
        if structurally_impossible(roots[leaf]):
            impossible.add(leaf)
            methods["structurally_impossible"] += 1
            continue
        fixed = replay_positive(leaf, roots, fixed_rows)
        if fixed is not None:
            executable_leaves.add(leaf)
            witnesses.append(fixed)
            methods["fixed"] += 1
            continue
        strategy = choose_first_observation(
            leaf,
            roots[leaf],
            first_manifest,
            first_cases,
            first_rows,
            second_manifest,
            second_cases,
            second_rows,
        )
        if strategy is None:
            open_leaves.add(leaf)
            continue
        _endpoint, branch_witnesses, nested_count = strategy
        if not branch_witnesses:
            raise AssertionError(f"{leaf}: observation policy has no outcomes")
        executable_leaves.add(leaf)
        witnesses.extend(branch_witnesses)
        nested_observations += nested_count
        methods["two_observations" if nested_count else "one_observation"] += 1

    expected_methods = Counter(
        {
            "fixed": 254,
            "one_observation": 46,
            "two_observations": 2,
            "structurally_impossible": 4,
        }
    )
    if methods != expected_methods:
        raise AssertionError(f"source replacement methods changed: {methods}")
    if impossible != EXPECTED_IMPOSSIBLE:
        raise AssertionError(f"structurally impossible leaves changed: {impossible}")
    if open_leaves != HARD_LEAVES:
        raise AssertionError(f"hard terminal frontier changed: {open_leaves}")
    if len(executable_leaves) != 302:
        raise AssertionError("executable source replacement census changed")
    if len(witnesses) != 1_245:
        raise AssertionError("source replacement outcome census changed")
    if any(witness.slack < 0 for witness in witnesses):
        raise AssertionError("a source replacement outcome does not pay")
    if any(witness.contractions < 1 for witness in witnesses):
        raise AssertionError("a source replacement outcome lacks component descent")
    witness_rows = sorted(
        (witness.case_id, witness.cuts, witness.slack, witness.contractions)
        for witness in witnesses
    )
    return {
        "closed_source_leaves": len(executable_leaves | impossible),
        "executable_replacement_leaves": len(executable_leaves),
        "structurally_impossible_leaves": sorted(impossible),
        "open_terminal_leaves": sorted(HARD_LEAVES),
        "methods": dict(sorted(methods.items())),
        "selected_positive_paths": len(witnesses),
        "nested_observations": nested_observations,
        "minimum_replacement_slack": min(witness.slack for witness in witnesses),
        "minimum_replacement_contraction": min(
            witness.contractions for witness in witnesses
        ),
        "payment_witnesses": len(witnesses),
        "payment_witness_sha256": evidence_digest(witness_rows),
        "payment_inequality": "1100 * flips + Phi(after) <= Phi(before)",
        "episode_pays_instantiated": True,
    }


def instantiate_normalization(root: Path) -> dict[str, object]:
    formal = verify_long_block_formal(root)
    if formal.get("source") != "proof/LongBlockTraceValidity.lean":
        raise AssertionError("unexpected long-block theorem source")
    required_theorems = {
        "recursive_contraction_initial_valid",
        "recursive_contraction_trace_valid",
        "recursive_contraction_trace_potential_identity",
        "size_rank_strict",
    }
    theorems = set(formal.get("theorems", ()))
    if not required_theorems <= theorems:
        raise AssertionError("long-block payment theorem set is incomplete")
    target = verify_target_boundary_identity(7)
    if int(target.get("internal_contractions", 0)) <= 0:
        raise AssertionError("long-block contraction was never instantiated")
    if target.get("marked_validity_checks") != target.get("internal_contractions"):
        raise AssertionError("not every long block constructed a valid recursive state")
    return {
        "physical_flips": 0,
        "potential_change": 0,
        "size_change": -1,
        "payment_lhs": 0,
        "payment_rhs": 0,
        "payment_inequality": "0 + Phi(after) = Phi(before)",
        "instantiated_contractions": int(target["internal_contractions"]),
        "formal_source": formal.get("source"),
        "formal_payment_theorem": (
            "recursive_contraction_trace_potential_identity"
        ),
        "formal_rank_theorem": "size_rank_strict",
        "episode_pays_instantiated": True,
    }


def instantiate_terminal_policies(root: Path) -> dict[str, object]:
    data = root / "data"
    report = verify_terminal_repairs(
        data / "published_18_11_certificate.txt.gz",
        data,
    )
    policies = report.get("policies")
    if not isinstance(policies, list):
        raise AssertionError("terminal policy evidence is missing")
    leaves = {str(policy.get("leaf")) for policy in policies}
    if leaves != HARD_LEAVES or len(policies) != len(HARD_LEAVES):
        raise AssertionError("terminal policy partition changed")
    if any(policy.get("replaces_complete_archive_macro") is not True for policy in policies):
        raise AssertionError("a terminal policy does not replace the complete archive macro")
    root_credits = [int(policy.get("root_credit_micro", -1)) for policy in policies]
    if root_credits != [96_064, 96_064]:
        raise AssertionError("terminal root-credit evidence changed")
    witnesses: list[dict[str, object]] = []
    expected_closure_classes = {
        "forest": 56,
        "spanning-cycle": 9,
        "proper-visible-subcycle-infeasible": 4,
    }
    for policy in policies:
        predecessor_count = int(policy.get("anchor_close_predecessors", -1))
        if predecessor_count != 69:
            raise AssertionError("hard policy anchor-close census changed")
        if policy.get("closure_class_counts") != expected_closure_classes:
            raise AssertionError("hard policy closure classification changed")
        rows = policy.get("anchor_close_witnesses")
        witness_count = int(policy.get("physical_contraction_witnesses", -1))
        if (
            not isinstance(rows, list)
            or len(rows) != witness_count
            or witness_count <= 0
        ):
            raise AssertionError("hard policy physical witness set is incomplete")
        for witness in rows:
            if not isinstance(witness, dict):
                raise AssertionError("hard policy contains a malformed witness")
            cuts = witness.get("cuts")
            flips = int(witness.get("flips", -1))
            before_components = int(witness.get("before_components", -1))
            after_components = int(witness.get("after_components", -1))
            before_potential = int(witness.get("before_potential", -1))
            after_potential = int(witness.get("after_potential", -1))
            gain = int(witness.get("gain", -1))
            deficit = int(witness.get("deficit", -1))
            if not isinstance(cuts, list) or len(cuts) != flips or not 1 <= flips <= 3:
                raise AssertionError("hard policy continuation word is malformed")
            if after_components != before_components - 1:
                raise AssertionError("hard policy continuation lacks strict descent")
            if gain != before_potential - after_potential - C * flips:
                raise AssertionError("hard policy continuation arithmetic changed")
            if deficit != max(0, -gain):
                raise AssertionError("hard policy continuation deficit changed")
            witnesses.append(witness)
    if not witnesses:
        raise AssertionError("hard policy witness census is empty")
    if len(witnesses) != 138:
        raise AssertionError("hard policy physical witness census changed")

    deficit_allowance = int(report.get("maximum_one_time_terminal_deficit", -1))
    maximum_witness_deficit = max(int(row["deficit"]) for row in witnesses)
    maximum_witness_flips = max(int(row["flips"]) for row in witnesses)
    if deficit_allowance != 1_501:
        raise AssertionError("conditional exceptional allowance changed")
    if maximum_witness_deficit != 905:
        raise AssertionError("hard continuation maximum deficit changed")
    if maximum_witness_flips != 3:
        raise AssertionError("hard continuation maximum length changed")
    if maximum_witness_deficit > deficit_allowance:
        raise AssertionError("hard continuation exceeds its exceptional allowance")
    reset_merge_credits = {
        "singleton_singleton": 2 * A - B,
        "singleton_block": A,
        "block_block": B,
    }
    if min(reset_merge_credits.values()) <= 0:
        raise AssertionError("commit-all root reset can increase potential")

    physical_source = root / "proof/AnchoredPhysicalContraction.lean"
    checked = subprocess.run(
        ["lean", str(physical_source)],
        cwd=root,
        text=True,
        capture_output=True,
        check=False,
    )
    if checked.returncode != 0:
        raise AssertionError(
            "Lean rejected the physical hard-leaf contraction:\n"
            + checked.stdout
            + checked.stderr
        )
    evidence_rows = sorted(
        (
            policy["leaf"],
            witness["state"],
            witness["cuts"],
            witness["gain"],
            witness["deficit"],
        )
        for policy in policies
        for witness in policy["anchor_close_witnesses"]
    )
    no_repeat = report.get("no_repeat_proved_locally") is True
    return {
        "leaves": sorted(leaves),
        "policy_count": len(policies),
        "physical_contraction_witnesses": len(witnesses),
        "closure_class_counts_per_leaf": expected_closure_classes,
        "maximum_continuation_flips": maximum_witness_flips,
        "maximum_continuation_deficit": maximum_witness_deficit,
        "strict_component_descent_witnesses": len(witnesses),
        "root_reset_merge_credits": reset_merge_credits,
        "exceptional_allowance": deficit_allowance,
        "maximum_exceptional_episodes_per_run": 1 if no_repeat else None,
        "no_repeat_contract_required": True,
        "no_repeat_contract_proved": no_repeat,
        "physical_contraction_formal_source": (
            "proof/AnchoredPhysicalContraction.lean"
        ),
        "physical_contraction_formal_sha256": hashlib.sha256(
            physical_source.read_bytes()
        ).hexdigest(),
        "final_canonicalization_flips": 4,
        "final_canonicalization_allowance": 4 * C,
        "total_additive_allowance_if_no_repeat": deficit_allowance + 4 * C,
        "payment_witness_sha256": evidence_digest(evidence_rows),
        # Compatibility summary: the hard action is outside the paying chain,
        # but it returns to root rather than terminating the controller.
        "inserted_as_paying_episode": False,
        "charged_once_by_terminal_additive_constant": no_repeat,
    }


def verify(root: Path | None = None) -> dict[str, object]:
    if root is None:
        root = Path(__file__).resolve().parents[1]
    root = root.resolve()

    formal = formal_proof(root)
    priority = verify_priority(root)
    priority_formal = priority.get("formal_partition")
    if not isinstance(priority_formal, dict):
        raise AssertionError("normalization-priority theorem evidence is missing")
    if not {
        "long_or_normalized",
        "contraction_rank_strict",
    } <= set(priority_formal.get("theorems", ())):
        raise AssertionError("normalization-priority theorem set is incomplete")

    dispatch = verify_dispatch(root)
    dispatch_formal = dispatch.get("formal_local_partition")
    if not isinstance(dispatch_formal, dict):
        raise AssertionError("ordinary-dispatch theorem evidence is missing")
    if not {
        "classification_total",
        "classification_unique",
        "member_split",
        "normalized_run_shape",
    } <= set(dispatch_formal.get("theorems", ())):
        raise AssertionError("ordinary-dispatch theorem set is incomplete")
    partition = dispatch.get("symbolic_root_partition")
    if not isinstance(partition, dict) or partition.get("root_cases") != [
        "1", "2", "3", "4", "5", "6", "7", "8", "9"
    ]:
        raise AssertionError("ordinary root-case image changed")

    runtime = dispatch.get("ordinary_runtime")
    if not isinstance(runtime, dict):
        raise AssertionError("ordinary runtime report is missing")
    termination = runtime.get("termination")
    if not isinstance(termination, dict):
        raise AssertionError("ordinary runtime termination report is missing")
    counts = runtime.get("counts")
    if not isinstance(counts, dict):
        raise AssertionError("ordinary runtime census is missing")
    if int(counts.get("ordinary_physical_leaves", -1)) != 2_295:
        raise AssertionError("ordinary runtime leaf census changed")
    if int(counts.get("typed_induction_routes", -1)) != 1:
        raise AssertionError("ordinary runtime typed-route census changed")
    if int(termination.get("maximum_dispatch_depth", 0)) <= 0:
        raise AssertionError("ordinary dispatch has no finite depth rank")
    if termination.get("rank") != (
        "lexicographic (committed components, remaining tree depth)"
    ):
        raise AssertionError("ordinary runtime rank changed")

    coverage = dispatch.get("coverage")
    if not isinstance(coverage, dict):
        raise AssertionError("ordinary coverage evidence is missing")
    if int(coverage.get("typed_edges", -1)) != 4_397:
        raise AssertionError("ordinary observation-edge census changed")
    if int(coverage.get("induction_targets", -1)) != 0:
        raise AssertionError("an observation edge targets typed induction")

    direct = instantiate_direct_macros(root)
    replacements = instantiate_replacement_macros(root)
    normalization = instantiate_normalization(root)
    terminals = instantiate_terminal_policies(root)
    if (
        int(direct["direct_paying_leaves"])
        + int(replacements["executable_replacement_leaves"])
        + len(replacements["structurally_impossible_leaves"])
        + int(terminals["policy_count"])
        != 2_295
    ):
        raise AssertionError("scheduler episode leaf partition is incomplete")
    if set(replacements["open_terminal_leaves"]) != set(terminals["leaves"]):
        raise AssertionError("terminal policies overlap or escape the replacement frontier")
    no_repeat = terminals["no_repeat_contract_proved"] is True
    ordinary_transition_witnesses = (
        int(direct["payment_witnesses"])
        + int(replacements["payment_witnesses"])
    )
    observation_transitions = int(coverage["typed_edges"])
    execution_transport = {
        "state_type": "ControllerState.boundary | ControllerState.observing",
        "transition_constructors": [
            "normalize",
            "beginObservation",
            "observe",
            "executeMacro",
        ],
        "ordinary_execute_macro_witnesses": ordinary_transition_witnesses,
        "zero_flip_observation_transitions": observation_transitions,
        "normalization_transition_schemas": 1,
        "exceptional_transitions_excluded_from_paying_execution": len(
            terminals["leaves"]
        ),
        "episode_chain_is_derived_from_execution": True,
        "preconstructed_chain_accepted_as_controller_evidence": False,
    }

    return {
        "schema": "episode-scheduler-all-n-v2",
        "status": (
            "verified"
            if no_repeat
            else "incomplete: exceptional hard episodes may recur"
        ),
        "formal_scheduler": formal,
        "normalization_priority": priority,
        "ordinary_dispatch": dispatch,
        "episode_instantiation": {
            "direct_archive_macros": direct,
            "source_replacement_macros": replacements,
            "long_run_normalization": normalization,
            "terminal_policies": terminals,
            "leaf_partition": {
                "direct": int(direct["direct_paying_leaves"]),
                "replacement": int(replacements["executable_replacement_leaves"]),
                "structurally_impossible": len(
                    replacements["structurally_impossible_leaves"]
                ),
                "terminal": int(terminals["policy_count"]),
                "total": 2_295,
            },
        },
        "controller_execution_transport": execution_transport,
        "runtime_schedule": [
            "commit all currently realized target bonds at the root boundary",
            "inspect maximal runs before any paid flip",
            "if a long run exists, contract one internal atom at zero flip cost and recurse",
            "otherwise perform zero-flip observations to select an ordinary leaf",
            "execute the selected complete direct or replacement macro atomically",
            "if a hard leaf wraps, execute its physical contraction and root-reset",
            "return to the root boundary after every paying macro",
            "after controller completion, canonicalize the final cyclic run in at most four flips",
        ],
        "proof_scope": {
            "normalization_only_at_episode_boundaries": True,
            "normalization_before_paid_flips": True,
            "observation_dispatch_zero_flip": True,
            "ordinary_macros_execute_atomically": True,
            "mid_macro_normalization_forbidden": True,
            "paid_prefix_preemption_absent": True,
            "actual_controller_execution_transports_to_episode_chain": True,
            "direct_macro_payments_instantiated": True,
            "replacement_macro_payments_instantiated": True,
            "normalization_payment_instantiated": True,
            "terminal_deficit_excluded_from_paying_chain": True,
            "exceptional_hard_episode_returns_to_root": True,
            "exceptional_hard_episode_strict_component_descent": True,
            "exceptional_hard_episode_no_repeat": no_repeat,
            "final_canonicalization_charged_separately": True,
            "complete_episode_accounting_telescopes": no_repeat,
            "record_theorem_use_permitted": no_repeat,
        },
    }


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--root", type=Path)
    parser.add_argument("--json-out", type=Path)
    args = parser.parse_args()
    report = verify(args.root)
    rendered = json.dumps(report, indent=2, sort_keys=True) + "\n"
    print(rendered, end="")
    if args.json_out is not None:
        args.json_out.write_text(rendered, encoding="utf-8")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
