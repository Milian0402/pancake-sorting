from __future__ import annotations

import copy
import csv
import sys
from functools import lru_cache
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parents[1]
SRC = ROOT / "src"
if str(SRC) not in sys.path:
    sys.path.insert(0, str(SRC))

import compile_attachment_controller as compiler
import verify_attachment_controller as verifier

CERTIFICATE = ROOT / "data/published_18_11_certificate.txt.gz"
OPTIONS = ROOT / "data/near_record_p2_probe.tsv"


@lru_cache(maxsize=1)
def bundle() -> dict:
    return compiler.build_bundle(CERTIFICATE, OPTIONS)


def test_compiles_the_full_attachment_renewal_ledger() -> None:
    result = bundle()
    counts = result["counts"]
    assert counts["tight_exits"] == 558
    assert counts["gap_assignments"] == 44_288
    assert counts["maximum_gaps_per_exit"] == 9
    assert counts["dispatch_routes"] == 2_427
    assert counts["explicit_child_routes"] == 2_418
    assert counts["top_reveal_outcomes"] == 1_540
    assert counts["top_reveal_exact_root_entailments"] == 1_540
    assert counts["root_classifier_permutations_checked"] == 409_104
    assert counts["root_classifier_nonterminal_stacks"] == 409_026
    assert counts["executable_root_dispatch_routes"] == 9
    assert counts["phase1_coverage_obligations"] == 4_386
    assert counts["higher_dimensional_nodes"] == 10
    assert counts["legacy_pairwise_product_routes"] == 352
    assert counts["legacy_product_routes_outside_children"] == 15
    assert counts["joint_product_support_strata"] == 36
    assert counts["joint_product_coordinates"] == 614
    assert counts["joint_product_realizations"] == 633
    assert counts["joint_product_incompatible"] == 40
    assert counts["joint_product_routes"] == 574
    assert counts["joint_product_unresolved"] == 0
    assert counts["joint_product_unresolved_by_node"] == {}
    assert counts["joint_product_route_kinds"] == {
        "child": 526,
        "mixed": 28,
        "witness": 20,
    }
    assert counts["known_role_support_nodes"] == 29
    assert counts["known_role_support_alias_nodes"] == 7
    assert counts["known_role_support_roles"] == 72
    assert counts["known_role_support_subsets"] == 232
    assert counts["known_role_support_coordinates"] == 2_670
    assert counts["known_role_support_realizations"] == 5_353
    assert counts["known_role_support_incompatible"] == 260
    assert counts["known_role_support_routes"] == 2_410
    assert counts["known_role_support_unresolved"] == 0
    assert counts["known_role_support_route_kinds"] == {
        "child": 1_631,
        "mixed": 77,
        "witness": 702,
    }
    assert counts["observation_role_nodes"] == 128
    assert counts["observation_role_templates"] == 171
    assert counts["observation_role_components"] == 155
    assert counts["observation_role_anchored_components"] == 128
    assert counts["observation_role_free_components"] == 27
    assert counts["observation_role_constructors"] == 171
    assert counts["archived_macro_cut_boundaries"] == 15_915
    assert counts["fully_named_macro_junctions"] == 11_217
    assert counts["spectator_sensitive_macro_junctions"] == 4_698
    assert counts["spectator_junction_branches"] == 67_136
    assert counts["near_target_immediate_merge_redispatches"] == 16_326
    assert counts["near_target_carried_merge_branches"] == 15_307
    assert counts["near_target_carried_merge_transitions"] == 3_701
    assert counts["near_target_carried_merge_signatures"] == 6_112
    assert counts["archive_suffix_safe_carried_merges"] == 14_231
    assert counts["archive_suffix_paying_carried_merges"] == 14_231
    assert counts["later_cut_split_obstructions"] == 1_076
    assert counts["later_cut_split_transitions"] == 607
    assert counts["later_cut_split_signatures"] == 913
    assert counts["split_early_redispatch_repairs"] == 905
    assert counts["split_and_resume_repairs"] == 150
    assert counts["split_archived_deficit_returns"] == 21
    assert counts["split_archived_deficit_signatures"] == 17
    assert counts["local_bond_coupling_cases"] == 4_376
    assert counts["joint_class_routes"] == 11
    assert counts["executable_coverage_edges"] == 4_397
    assert counts["executable_coverage_dispatch_targets"] == 94
    assert counts["executable_coverage_macro_targets"] == 4_271
    assert counts["executable_coverage_root_targets"] == 32
    assert counts["retained_options"] == 8


def test_integrity_verifier_regenerates_exits_and_gap_assignments() -> None:
    report = verifier.verify_bundle(bundle(), CERTIFICATE, OPTIONS)
    assert report == {
        "verified": True,
        "source_sha256": verifier.EXPECTED_SHA256,
        "tight_exits": 558,
        "gap_assignments": 44_288,
        "semantic_routes": 6_824,
        "executable_coverage_edges": 4_397,
        "legacy_product_projections": 352,
        "joint_product_routes": 574,
        "known_role_support_routes": 2_410,
        "observation_role_constructors": 171,
        "archived_macro_cut_boundaries": 15_915,
        "spectator_junction_branches": 67_136,
        "near_target_carried_merge_branches": 15_307,
        "archive_suffix_paying_carried_merges": 14_231,
        "later_cut_split_obstructions": 1_076,
        "split_early_redispatch_repairs": 905,
        "split_and_resume_repairs": 150,
        "split_archived_deficit_returns": 21,
        "local_bond_coupling_cases": 4_376,
        "top_reveal_outcomes": 1_540,
        "top_reveal_exact_root_entailments": 1_540,
        "root_classifier_permutations_checked": 409_104,
        "ratio_graph_eligible": False,
    }


def test_verifier_rejects_a_missing_gap_assignment() -> None:
    damaged = copy.deepcopy(bundle())
    damaged["gap_assignments"].pop()
    with pytest.raises(verifier.AttachmentBundleError, match="gap assignment ID set"):
        verifier.verify_bundle(damaged, CERTIFICATE, OPTIONS)


def test_verifier_rejects_a_bad_executable_coverage_target() -> None:
    damaged = copy.deepcopy(bundle())
    damaged["executable_coverage_edges"][0]["target_id"] = "missing-target"
    with pytest.raises(
        verifier.AttachmentBundleError,
        match="missing target",
    ):
        verifier.verify_bundle(damaged, CERTIFICATE, OPTIONS)


def test_verifier_rejects_a_false_ratio_gate() -> None:
    damaged = copy.deepcopy(bundle())
    damaged["proof_gates"]["ratio_graph_eligible"] = True
    with pytest.raises(verifier.AttachmentBundleError, match="ratio_graph_eligible"):
        verifier.verify_bundle(damaged, CERTIFICATE, OPTIONS)


def test_verifier_rejects_a_corrupted_coverage_route() -> None:
    damaged = copy.deepcopy(bundle())
    damaged["coverage_routes"][0]["source_node"] = "missing-node"
    with pytest.raises(verifier.AttachmentBundleError, match="coverage route contents"):
        verifier.verify_bundle(damaged, CERTIFICATE, OPTIONS)


def test_verifier_rejects_a_corrupted_legacy_product_target() -> None:
    damaged = copy.deepcopy(bundle())
    damaged["legacy_product_routes"][0]["target"] = "missing-node"
    with pytest.raises(
        verifier.AttachmentBundleError,
        match="legacy product route contents",
    ):
        verifier.verify_bundle(damaged, CERTIFICATE, OPTIONS)


def test_verifier_rejects_a_corrupted_joint_product_target() -> None:
    damaged = copy.deepcopy(bundle())
    damaged["joint_product_routes"][0]["target"] = "missing-node"
    with pytest.raises(
        verifier.AttachmentBundleError,
        match="joint product route contents",
    ):
        verifier.verify_bundle(damaged, CERTIFICATE, OPTIONS)


def test_verifier_rejects_a_corrupted_known_support_target() -> None:
    damaged = copy.deepcopy(bundle())
    damaged["known_role_support_routes"][0]["targets"] = ("missing-node",)
    with pytest.raises(
        verifier.AttachmentBundleError,
        match="known-role support route contents",
    ):
        verifier.verify_bundle(damaged, CERTIFICATE, OPTIONS)


def test_verifier_rejects_dispatch_tags_moved_between_routes() -> None:
    damaged = copy.deepcopy(bundle())
    routes = damaged["dispatch_routes"]
    direct = next(row for row in routes if row["audit_tags"] == ("direct",))
    renamed = next(row for row in routes if "rename" in row["audit_tags"])
    direct["audit_tags"], renamed["audit_tags"] = (
        renamed["audit_tags"],
        direct["audit_tags"],
    )
    with pytest.raises(verifier.AttachmentBundleError, match="dispatch route contents"):
        verifier.verify_bundle(damaged, CERTIFICATE, OPTIONS)


def test_verifier_replays_retained_option_cuts(
    tmp_path: Path,
) -> None:
    damaged = copy.deepcopy(bundle())
    option = damaged["retained_options"][0]
    option["cuts"] = "1,1,1,1,1"

    with OPTIONS.open(newline="", encoding="utf-8") as handle:
        reader = csv.DictReader(handle, delimiter="\t")
        fieldnames = reader.fieldnames
        assert fieldnames is not None
        rows = list(reader)
    target = next(row for row in rows if row["name"] == option["entry_leaf"])
    target["cuts"] = option["cuts"]
    tampered_options = tmp_path / "near_record_p2_probe.tsv"
    with tampered_options.open("w", newline="", encoding="utf-8") as handle:
        writer = csv.DictWriter(handle, fieldnames=fieldnames, delimiter="\t")
        writer.writeheader()
        writer.writerows(rows)

    with pytest.raises(verifier.AttachmentBundleError, match="retained option replay"):
        verifier.verify_bundle(damaged, CERTIFICATE, tampered_options)


def test_compiler_replays_retained_option_cuts(tmp_path: Path) -> None:
    with OPTIONS.open(newline="", encoding="utf-8") as handle:
        reader = csv.DictReader(handle, delimiter="\t")
        fieldnames = reader.fieldnames
        assert fieldnames is not None
        rows = list(reader)
    cracked = next(row for row in rows if row["status"] == "cracked")
    cracked["cuts"] = "1,1,1,1,1"
    tampered_options = tmp_path / "near_record_p2_probe.tsv"
    with tampered_options.open("w", newline="", encoding="utf-8") as handle:
        writer = csv.DictWriter(handle, fieldnames=fieldnames, delimiter="\t")
        writer.writeheader()
        writer.writerows(rows)

    with pytest.raises(ValueError, match="retained option replay"):
        compiler.build_bundle(CERTIFICATE, tampered_options)


def test_leading_gaps_are_never_erased_from_the_outcome_model() -> None:
    result = bundle()
    exits = {row["exit_id"]: row for row in result["tight_exits"]}
    leading = {
        exit_id for exit_id, row in exits.items() if row["top_visibility"] == "anonymous_gap"
    }
    assert len(leading) == 491

    outcomes: dict[str, set[str]] = {exit_id: set() for exit_id in leading}
    for row in result["top_reveal_outcomes"]:
        if row["exit_id"] in leading:
            outcomes[row["exit_id"]].add(row["kind"])
    assert all(
        kinds == {"gap_empty", "fresh_singleton_top", "fresh_block_top"}
        for kinds in outcomes.values()
    )

    assignment_modes: dict[str, set[str]] = {exit_id: set() for exit_id in leading}
    for row in result["gap_assignments"]:
        if row["exit_id"] in leading:
            assignment_modes[row["exit_id"]].add(row["leading_gap"])
    assert all(modes == {"E", "P"} for modes in assignment_modes.values())


def test_unproved_semantic_routes_stay_fail_closed() -> None:
    result = bundle()
    assert not result["proof_gates"]["ratio_graph_eligible"]
    assert all(not row["executable"] for row in result["coverage_routes"])
    assert all(not row["executable"] for row in result["joint_class_routes"])
    assert len(result["executable_coverage_edges"]) == 4_397
    assert all(row["zero_flip"] for row in result["executable_coverage_edges"])
    assert all(
        row["entailment_proved"]
        for row in result["executable_coverage_edges"]
    )
    assert all(not row["executable"] for row in result["joint_product_routes"])
    assert all(
        not row["executable"] for row in result["known_role_support_routes"]
    )
    assert result["proof_gates"]["multi_letter_atomic_bonds_validated"]
    assert result["proof_gates"]["archived_macro_cut_boundaries_lifted"]
    assert result["proof_gates"]["spectator_junction_outcomes_enumerated"]
    assert result["proof_gates"][
        "spectator_immediate_redispatch_accounting_proved"
    ]
    assert result["proof_gates"]["single_carried_merge_replay_enumerated"]
    assert result["proof_gates"][
        "coverage_routes_embedded_as_executable_edges"
    ]
    assert result["proof_gates"]["split_merge_coupling_proved"]
    assert result["proof_gates"][
        "nested_accidental_merge_score_dominance_proved"
    ]
    assert result["proof_gates"]["spectator_stable_macro_outcomes"]
    assert result["proof_gates"]["root_coverage_independently_derived"]
    assert result["proof_gates"]["all_exit_to_entry_entailments"]
    assert result["proof_gates"]["multi_letter_joint_coordinates_discharged"]
    assert result["proof_gates"][
        "multi_letter_observation_schema_validated"
    ]
    assert result["proof_gates"][
        "multi_letter_parent_marginal_domains_complete"
    ]
    assert result["proof_gates"][
        "multi_letter_known_role_support_products_complete"
    ]
    assert result["proof_gates"][
        "multi_letter_positional_alias_dependence_eliminated"
    ]
    assert result["proof_gates"][
        "multi_letter_observation_role_universe_validated"
    ]
    assert result["proof_gates"]["multi_letter_joint_products_complete"]
    assert not result["proof_gates"][
        "historical_observation_generator_recovered"
    ]
    induction = [
        row for row in result["dispatch_routes"] if row["route_kind"] == "induction"
    ]
    assert len(induction) == 1
    assert not induction[0]["executable"]
    root_routes = [
        row for row in result["dispatch_routes"] if row["source_node"] == "root"
    ]
    assert len(root_routes) == 9
    assert all(row["executable"] for row in root_routes)
    assert all(
        row["target_mode"] == "root"
        and row["root_classifier_proved"]
        and row["exact_outer_mode_proved"]
        for row in result["top_reveal_outcomes"]
    )
