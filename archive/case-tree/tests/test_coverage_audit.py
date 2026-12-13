import copy
import os
import subprocess
import sys
from pathlib import Path

import pytest


ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))

from audit_cell_witnesses import discharge_deep_single_letter
import audit_forward_pass
from audit_full_coverage import main as full_audit_main
from audit_tree_coverage import collect_single_letter_audit


def test_every_deep_phase1_obligation_is_discharged():
    phase1 = collect_single_letter_audit()
    result = discharge_deep_single_letter(phase1)

    assert len(result.obligations) == 4312
    assert len(result.elastic) == 4284
    assert len(result.witnessed) == 28
    assert result.unresolved == []

    discharged = set(result.elastic) | {
        witness[:3] for witness in result.witnessed
    }
    assert discharged == set(result.obligations)


@pytest.mark.parametrize(
    ("script", "artifact", "returncode"),
    [
        ("audit_tree_coverage.py", "audit_phase1_grid.txt", 0),
        ("audit_cell_witnesses.py", "audit_phase2_witnesses.txt", 0),
        ("audit_joint_products.py", "audit_phase6_joint.txt", 1),
        ("audit_observation_marginals.py", "audit_phase7_marginals.txt", 0),
        ("audit_known_role_supports.py", "audit_phase8_supports.txt", 0),
        ("audit_observation_role_universe.py", "audit_phase9_role_universe.txt", 0),
        ("audit_concrete_cut_lifting.py", "audit_phase10_cuts.txt", 0),
        ("audit_spectator_junctions.py", "audit_phase11_spectators.txt", 0),
        ("audit_carried_merge_replay.py", "audit_phase12_carried_replay.txt", 0),
        ("audit_split_merge_repairs.py", "audit_phase13_split_coupling.txt", 0),
        (
            "audit_executable_coverage_routes.py",
            "audit_phase14_executable_coverage.txt",
            0,
        ),
        (
            "audit_root_case_classifier.py",
            "audit_phase15_root_classifier.txt",
            0,
        ),
        (
            "compile_root_case_ratio_graph.py",
            "audit_phase16_root_case_ratio.txt",
            0,
        ),
        (
            "audit_case3_obstruction_replacements.py",
            "audit_phase17_case3_replacements.txt",
            0,
        ),
        (
            "compile_repaired_root_case_ratio_graph.py",
            "audit_phase18_repaired_root_ratio.txt",
            0,
        ),
        ("audit_full_coverage.py", "audit_phase4_full.txt", 0),
        ("audit_forward_pass.py", "audit_phase5_forward.txt", 0),
    ],
)
def test_retained_audit_reports_reproduce(script, artifact, returncode):
    environment = dict(os.environ, PYTHONHASHSEED="0")
    completed = subprocess.run(
        [sys.executable, str(ROOT / "src" / script)],
        cwd=ROOT,
        env=environment,
        check=False,
        capture_output=True,
        text=True,
    )

    assert completed.returncode == returncode, completed.stdout + completed.stderr
    assert completed.stdout == (ROOT / "data" / artifact).read_text()
    if script == "audit_full_coverage.py":
        assert "deep single-letter obligations: 4312" in completed.stdout
        assert "phase-1 digit obligations consumed: 74/74" in completed.stdout
        assert "phase-1 obligations consumed: 4386/4386" in completed.stdout
        assert "multi-letter joint coordinates: CLOSED" in completed.stdout
        assert "known-role support over-approximation: CLOSED" in completed.stdout
        assert "constructed observation-role universe: CLOSED" in completed.stdout
        assert "constructed multi-letter observation schema: CLOSED" in completed.stdout
        assert "VERDICT: CLEAN" in completed.stdout


@pytest.mark.parametrize("depth", [2, 3])
@pytest.mark.parametrize(
    "invalid_cell",
    [
        ("gap", 999, "singleton", "float"),
        ("fuse", 999, "left"),
    ],
)
def test_unresolved_phase1_obligation_makes_final_audit_fail(
    depth, invalid_cell
):
    phase1 = copy.copy(collect_single_letter_audit())
    node, letter, _ = next(
        obligation for obligation in phase1.obligations
        if len(obligation[0]) == depth
    )
    phase1.obligations = [
        *phase1.obligations,
        (node, letter, invalid_cell),
    ]

    with pytest.raises(SystemExit) as failure:
        full_audit_main(phase1)

    assert failure.value.code == 1


def test_forward_reconstruction_failure_exits_nonzero(monkeypatch):
    monkeypatch.setattr(
        audit_forward_pass, "build_hypothetical", lambda *_args: None
    )

    with pytest.raises(SystemExit) as failure:
        audit_forward_pass.main()

    assert failure.value.code == 1


def test_gap_specialization_only_empties_existing_gaps():
    check = audit_forward_pass.gap_specialization

    assert check(("B", "_", "H", "_", "~A"), ("B", "H", "_", "~A"))
    assert check(("B", "_", "H"), ("B", "H"))
    assert not check(("B", "H"), ("B", "_", "H"))
    assert not check(("B", "_", "H"), ("H", "B"))
    assert not check(("B", "_", "H"), ("B",))
