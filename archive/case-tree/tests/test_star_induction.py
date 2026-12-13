from __future__ import annotations

from pathlib import Path
import sys

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))

from verify_star_induction import verify
from verify_published_certificate import CertificateError


CERTIFICATE = Path("data/published_18_11_certificate.txt.gz")


def test_unique_star_is_a_typed_size_contraction() -> None:
    report = verify(CERTIFICATE, maximum_n=7)
    assert report["verdict"] == "verified"
    assert report["archive"]["leaf"] == "9-1c-p"
    assert report["archive"]["marked_token"] == "~G*H"
    assert report["archive"]["archive_cases_verified"] == 2296
    assert report["archive"]["minimum_starred_component_atoms"] == 3
    assert report["archive"]["physical_flips"] == 0
    assert not report["archive"]["archive_score_credit_used"]
    assert report["proof_scope"]["all_n_interface_lemma_proved"]
    assert report["proof_scope"]["archive_star_grammar_derived"]
    assert report["proof_scope"]["record_theorem_use_permitted"]
    assert report["physical_premise_bridge"]["premise_derived"]
    assert report["formal_all_n_interface"]["status"] == "verified"
    assert report["formal_all_n_interface"]["size_parametric"]
    assert "star_matcher_exposes_bond" in report["formal_all_n_interface"]["theorems"]


def test_quotient_flips_lift_without_cutting_the_starred_bond() -> None:
    report = verify(CERTIFICATE, maximum_n=7)
    lifting = report["lifting"]
    assert lifting["concrete_component_stacks"] > 0
    assert lifting["commitment_maps"] > 0
    assert lifting["target_contraction_checks"] > 0
    assert lifting["terminal_expansion_checks"] > 0
    assert lifting["one_flip_commutation_checks"] > 0
    assert (
        lifting["bond_preservation_checks"]
        == lifting["one_flip_commutation_checks"]
    )
    assert report["theorem"]["quotient_flips_lift_one_for_one"]
    assert report["theorem"]["spectator_commitments_preserved"]
    assert report["theorem"]["commit_all_resets_lift"]
    assert report["theorem"]["terminal_target_run_restored"]


def test_star_rank_is_strict_and_committed_potential_does_not_increase() -> None:
    report = verify(CERTIFICATE, maximum_n=5)
    accounting = report["accounting"]
    assert accounting["size_rank_drop"] == 1
    assert accounting["physical_flip_cost"] == 0
    assert accounting["maximum_successor_minus_current_potential"] == 0
    assert report["theorem"]["archive_minus_one_is_rank_not_credit"]


def test_mutated_archive_is_rejected_before_star_reasoning(tmp_path: Path) -> None:
    forged = tmp_path / "forged.txt"
    forged.write_text(
        "(9-1c-p)\n~G*H I\nb: 0 s: -1 f: 0 score: 999/11\n",
        encoding="ascii",
    )
    with pytest.raises(CertificateError):
        verify(forged, maximum_n=4)
