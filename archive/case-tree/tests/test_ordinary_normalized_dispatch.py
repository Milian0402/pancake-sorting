from __future__ import annotations

from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))

from verify_ordinary_normalized_dispatch import (
    construct_physical_root_witness,
    verify,
)


def _root_routes() -> dict[int, dict[str, object]]:
    return {
        case: {
            "route_id": f"root->{case}",
            "guard": f"GP-case-{case}",
            "executable": True,
        }
        for case in range(1, 10)
    }


def test_concrete_constructor_has_no_permutation_size_cutoff() -> None:
    size = 100
    # Consecutive entries differ by two, so every maximal target run is a
    # singleton.  The two neighbors of zero are separated by many spectators.
    state = tuple(range(0, size, 2)) + tuple(range(1, size, 2))
    witness = construct_physical_root_witness(state, _root_routes())
    assert witness is not None
    assert witness.size == size
    assert witness.run_count == size
    assert witness.selected_case in range(1, 10)
    assert sum(witness.spectator_counts) >= size - 4


def test_normalized_physical_states_have_total_ordinary_dispatch() -> None:
    root = Path(__file__).resolve().parents[1]
    report = verify(root)
    assert report["status"] == "verified"
    assert report["formal_local_partition"]["source"] == (
        "proof/OrdinaryNormalizedDispatch.lean"
    )
    assert report["symbolic_root_partition"]["total"]
    assert report["symbolic_root_partition"]["unique"]
    assert report["finite_regression"]["used_as_universal_proof"] is False
    assert report["coverage"]["typed_edges"] == 4_397
    assert report["coverage"]["induction_targets"] == 0
    assert report["coverage"]["all_edges_zero_flip"]

    formal = report["formal_local_partition"]["theorems"]
    assert "NormalizedRun.endpointRole_total" in formal
    assert "physical_classification_total" in formal
    assert "physical_partition" in formal
    assert "observation_partition_total" in formal
    assert "invisible_spectators_absorbed" in formal

    bridge = report["physical_root_bridge"]
    assert bridge["input"] == "arbitrary normalized permutation with n >= 4"
    assert bridge["bounded_regression_only"]["cases_reached"] == list(range(1, 10))
    assert bridge["bounded_regression_only"]["constructed_witnesses"] > 0

    observation = report["all_size_observation_partition"]
    assert observation["status"] == "verified"
    assert observation["internal_nodes"] == 100
    assert observation["missing_cells_requiring_zero_flip_entailment"] == 4_397
    assert observation["arbitrary_spectator_quotient"]["size_cutoff"] is None
    assert observation["universal_zero_flip_entailments"] == {
        "gap_elasticity": 4_284,
        "surplus_redispatch": 32,
        "leaf_witness": 81,
    }

    scope = report["proof_scope"]
    assert scope["normalized_root_case_total"]
    assert scope["normalized_root_case_unique"]
    assert scope["arbitrary_spectator_gap_abstraction"]
    assert scope["all_observation_cells_covered"]
    assert scope["all_coverage_edges_zero_flip"]
    assert scope["typed_induction_target_absent"]
    assert scope["ordinary_runtime_complete_on_normalized_states"]
    assert scope["record_theorem_use_permitted"]
