from __future__ import annotations

from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))

from verify_cyclic_run_canonicalization import build_report


def test_rotation_words_and_all_size_graph_bridge_are_verified() -> None:
    report = build_report(maximum_n=10)
    assert report["status"] == "verified"
    assert report["maximum_flips"] == 4
    assert report["formal_list_identity"]["status"] == "verified"
    assert {
        "target_path_materializes",
        "simple_target_path_has_cycle_orientation",
        "forward_rotation",
        "reversed_rotation",
    } <= set(report["formal_list_identity"]["theorems"])
    assert report["finite_one_run_states"] > 0
    assert report["four_flip_witnesses"]
    scope = report["proof_scope"]
    assert scope["rotation_words_verified"]
    assert scope["all_size_cycle_path_orientation_proved"]
    assert scope["all_size_cycle_run_representation_proved"]
    assert scope["record_theorem_use_permitted"]
