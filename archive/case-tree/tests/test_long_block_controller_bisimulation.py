from __future__ import annotations

from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))

from verify_long_block_controller_bisimulation import verify


def test_long_block_contraction_lifts_target_derived_controller_traces() -> None:
    root = Path(__file__).resolve().parents[1]
    report = verify(
        root / "data/published_18_11_certificate.txt.gz",
        maximum_n=6,
    )
    assert report["status"] == "verified"
    assert report["schema"] == "long-block-controller-bisimulation-v3"
    assert report["formal_controller_bisimulation"]["source"] == (
        "proof/LongBlockTraceValidity.lean"
    )
    assert report["formal_controller_bisimulation"]["sources"] == [
        "proof/LongBlockControllerBisimulation.lean",
        "proof/LongBlockTraceValidity.lean",
    ]
    assert "recursive_contraction_size_rank_strict" in report[
        "formal_controller_bisimulation"
    ]["theorems"]
    finite = report["finite_interface"]
    assert finite["finite_scope"]["record_theorem_use_permitted"] is False
    assert finite["all_size_proof_source"] is None
    target = report["target_boundary_instantiation"]
    assert target["marked_validity_checks"] > 0
    assert target["spectator_validity_checks"] >= 0
    assert report["initial_state_instantiation"]["formal_theorem"] == (
        "recursive_contraction_initial_valid"
    )
    scope = report["proof_scope"]
    assert scope["external_ports_preserved"]
    assert scope["target_derived_reset_bits_equal"]
    assert scope["component_boundary_flips_lifted"]
    assert scope["commit_all_resets_lifted"]
    assert scope["arbitrary_mixed_traces_lifted"]
    assert scope["recursive_initial_state_valid"]
    assert scope["trace_validity_preserved"]
    assert scope["singleton_block_potential_preserved"]
    assert scope["recursive_size_rank_strict"]
    assert scope["record_theorem_use_permitted"]
