from __future__ import annotations

import importlib.util
import sys
from functools import lru_cache
from pathlib import Path
from types import ModuleType

ROOT = Path(__file__).resolve().parents[1]
SRC = ROOT / "src"
if str(SRC) not in sys.path:
    sys.path.insert(0, str(SRC))


def load_compiler() -> ModuleType:
    path = SRC / "compile_published_controller.py"
    spec = importlib.util.spec_from_file_location(
        "compile_published_controller_test", path
    )
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = module
    spec.loader.exec_module(module)
    return module


@lru_cache(maxsize=1)
def compiled() -> tuple[ModuleType, dict]:
    module = load_compiler()
    bundle = module.compile_controller(
        ROOT / "data/published_18_11_certificate.txt.gz"
    )
    return module, bundle


def test_compiles_complete_audited_controller() -> None:
    module, bundle = compiled()
    module.verify_bundle(bundle)
    counts = bundle["counts"]
    assert counts["section_roots"] == 9
    assert counts["internal_dispatch_nodes"] == 131
    assert counts["physical_macro_leaves"] == 2295
    assert counts["induction_leaves"] == 1
    assert counts["total_leaves"] == 2296
    assert counts["physical_transitions"] == 15915
    assert counts["maximum_macro_flips"] == 12
    assert counts["zero_slack_leaves"] == 558
    assert counts["strict_surplus_leaves"] == 1738
    assert counts["transient_deficit_transitions"] >= 0
    assert counts["maximum_internal_debt_numerator"] >= 0
    assert bundle["root"]["children"] == [str(value) for value in range(1, 10)]


def test_leaf_scripts_and_vectors_are_fail_closed() -> None:
    _, bundle = compiled()
    leaves = bundle["leaves"]
    assert sum(leaf["flips"] for leaf in leaves) == 15915
    assert all(leaf["score_numerator"] <= 0 for leaf in leaves)
    assert all(
        len(leaf["cut_character_offsets"]) == leaf["flips"] for leaf in leaves
    )
    induction = [leaf for leaf in leaves if leaf["kind"] == "induction"]
    assert [leaf["name"] for leaf in induction] == ["9-1c-p"]
    assert induction[0]["flips"] == 0
    physical = [leaf for leaf in leaves if leaf["kind"] == "physical"]
    assert all(leaf["flips"] > 0 for leaf in physical)
    assert bundle["critical_vectors"]["P1"]["count"] == 250
    assert bundle["critical_vectors"]["P2"]["count"] == 302
    assert bundle["critical_vectors"]["P1+P2"]["count"] == 5
    assert bundle["critical_vectors"]["2P2"]["count"] == 1


def test_compiler_uses_the_audited_fixed_context_reconstruction() -> None:
    _, bundle = compiled()
    dispatch = {row["node_id"]: row for row in bundle["dispatch"]}
    expected = {
        "3": ("B", "_", "~A", "I", "_", "~C", "_"),
        "3-8": ("B", "_", "~A", "I~J", "_", "~C", "_"),
        "3-9": ("B", "_", "~A", "I~J", "_", "~C", "_"),
        "8-9": ("B~C", "_", "~A", "_", "I~J", "_", "D", "_"),
        "9": ("B~C", "_", "D", "_", "~A", "_"),
        "9-8": ("B~C", "_", "D", "I~J", "_", "~A", "_"),
        "9-9": ("B~C", "_", "D", "I~J", "_", "~A", "_"),
    }
    assert {
        node: tuple(dispatch[node]["skeleton"]) for node in expected
    } == expected


def test_dispatch_graph_is_prefix_acyclic_and_reachable() -> None:
    _, bundle = compiled()
    dispatch = {row["node_id"]: row for row in bundle["dispatch"]}
    leaves = {row["node_id"]: row for row in bundle["leaves"]}
    all_ids = {"root", *dispatch, *leaves}

    for node_id, row in dispatch.items():
        assert row["parent"] in all_ids
        if row["parent"] != "root":
            assert node_id.startswith(row["parent"] + "-")
        for child in row["children"]:
            assert child in all_ids
            assert child.startswith(node_id + "-")

    for leaf_id, row in leaves.items():
        assert row["parent"] in all_ids
        if row["parent"] != "root":
            assert leaf_id.startswith(row["parent"] + "-")


def test_transition_catalog_is_complete_and_telescopes() -> None:
    _, bundle = compiled()
    leaves = {row["node_id"]: row for row in bundle["leaves"]}
    transitions = bundle["transitions"]

    assert len(transitions) == 15915
    assert len({row["transition_id"] for row in transitions}) == 15915
    assert all(row["leaf_id"] in leaves for row in transitions)
    assert all(leaves[row["leaf_id"]]["kind"] == "physical" for row in transitions)
    assert all(row["step"] >= 1 for row in transitions)

    by_leaf: dict[str, list[dict]] = {}
    for row in transitions:
        by_leaf.setdefault(row["leaf_id"], []).append(row)

    for leaf_id, leaf in leaves.items():
        rows = sorted(by_leaf.get(leaf_id, []), key=lambda row: row["step"])
        if leaf["kind"] == "induction":
            assert rows == []
            continue
        assert [row["step"] for row in rows] == list(range(1, leaf["flips"] + 1))
        assert rows[-1]["cumulative_delta_blocks"] == leaf["delta_blocks"]
        assert rows[-1]["cumulative_delta_singletons"] == leaf["delta_singletons"]
        assert rows[-1]["cumulative_score_numerator"] == leaf["score_numerator"]
        assert leaf["maximum_prefix_deficit_numerator"] == max(
            0,
            max(row["cumulative_score_numerator"] for row in rows),
        )


def test_summary_omits_large_payloads_and_marks_external_coverage() -> None:
    module, bundle = compiled()
    compact = module.summary(bundle)
    assert "dispatch" not in compact
    assert "leaves" not in compact
    assert "transitions" not in compact
    assert compact["algorithm"]["general_upper_bound"] == "18n/11 + O(1)"
    assert compact["counts"] == bundle["counts"]
    assert compact["splice_catalog"]["transition_count"] == 15915
    assert compact["splice_catalog"]["tight_macro_count"] == 558
    assert compact["splice_catalog"]["tight_transition_count"] == 3384
    assert not compact["coverage_contract"]["surplus_successor_exits_embedded"]
    assert not compact["coverage_contract"]["grid_discharge_exits_embedded"]
    assert compact["coverage_contract"][
        "archived_macro_cut_boundaries_lifted"
    ]
    assert compact["coverage_contract"][
        "spectator_junction_outcomes_enumerated"
    ]
    assert compact["coverage_contract"][
        "spectator_immediate_redispatch_accounting_proved"
    ]
    assert compact["coverage_contract"][
        "single_carried_merge_replay_enumerated"
    ]
    assert compact["coverage_contract"]["split_merge_coupling_proved"]
    assert compact["coverage_contract"][
        "nested_accidental_merge_score_dominance_proved"
    ]
    assert compact["coverage_contract"]["spectator_stable_macro_outcomes"]
    assert compact["coverage_contract"]["multi_letter_joint_products_complete"]
    assert compact["coverage_contract"]["multi_letter_atomic_bonds_validated"]
    assert compact["coverage_contract"][
        "multi_letter_joint_coordinates_discharged"
    ]
    assert compact["coverage_contract"][
        "multi_letter_observation_schema_validated"
    ]
    assert compact["coverage_contract"][
        "multi_letter_parent_marginal_domains_complete"
    ]
    assert compact["coverage_contract"][
        "multi_letter_known_role_support_products_complete"
    ]
    assert compact["coverage_contract"][
        "multi_letter_positional_alias_dependence_eliminated"
    ]
    assert compact["coverage_contract"][
        "multi_letter_observation_role_universe_validated"
    ]
    assert not compact["coverage_contract"][
        "historical_observation_generator_recovered"
    ]
    census = compact["coverage_contract"]["external_audit_census"]
    assert census["joint_product_unresolved"] == 0
    assert census["parent_marginal_unresolved_cells"] == 0
    assert census["known_role_support_coordinates"] == 2_670
    assert census["known_role_support_unresolved"] == 0
    assert census["observation_role_nodes"] == 128
    assert census["observation_role_templates"] == 171
    assert census["observation_role_components"] == 155
    assert census["archived_macro_cut_boundaries"] == 15_915
    assert census["fully_named_macro_junctions"] == 11_217
    assert census["spectator_sensitive_macro_junctions"] == 4_698
    assert census["spectator_junction_branches"] == 67_136
    assert census["near_target_immediate_merge_redispatches"] == 16_326
    assert census["near_target_carried_merge_branches"] == 15_307
    assert census["near_target_carried_merge_transitions"] == 3_701
    assert census["near_target_carried_merge_signatures"] == 6_112
    assert census["archive_suffix_safe_carried_merges"] == 14_231
    assert census["archive_suffix_paying_carried_merges"] == 14_231
    assert census["later_cut_split_obstructions"] == 1_076
    assert census["later_cut_split_transitions"] == 607
    assert census["later_cut_split_signatures"] == 913
    assert census["split_early_redispatch_repairs"] == 905
    assert census["split_and_resume_repairs"] == 150
    assert census["split_archived_deficit_returns"] == 21
    assert census["split_archived_deficit_signatures"] == 17
    assert census["local_bond_coupling_cases"] == 4_376
