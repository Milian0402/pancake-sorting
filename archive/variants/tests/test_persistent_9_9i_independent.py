from __future__ import annotations

import shutil
import subprocess
import sys
from pathlib import Path

import pytest


ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))

from verify_persistent_9_9i_independent import (  # noqa: E402
    Case,
    EXPECTED_POLICY,
    expand_endpoint,
    modes_with_sources,
    verify_word,
)


def test_independent_universe_has_exact_provenance_and_observations() -> None:
    rows = modes_with_sources()
    assert len(rows) == 286
    assert sum(len(sources) for _case, sources in rows) == 486
    assert {len(sources) for _case, sources in rows} == {1, 2, 3}
    assert sum(
        len(expand_endpoint(rows[index][0], endpoint))
        for index, endpoint in EXPECTED_POLICY.items()
    ) == 191


def test_independent_verifier_does_not_import_shared_proof_logic() -> None:
    source = (
        ROOT / "src" / "verify_persistent_9_9i_independent.py"
    ).read_text(encoding="utf-8")
    forbidden = (
        "audit_persistent_9_9i_modes",
        "verify_gap_end_certificates",
        "from cyclic_cases",
        "_expand_at",
    )
    assert not any(name in source for name in forbidden)


def test_symbolic_word_rejects_a_potentially_trivial_physical_cut() -> None:
    case = Case(((0, 0), None, (1, 1)), frozenset())
    with pytest.raises(AssertionError, match="trivial physical prefix"):
        verify_word(case, (1,))


def test_independent_verifier_accepts_the_committed_bundle() -> None:
    completed = subprocess.run(
        [
            sys.executable,
            "src/verify_persistent_9_9i_independent.py",
        ],
        cwd=ROOT,
        text=True,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        timeout=120,
    )
    assert completed.returncode == 0, completed.stderr
    assert '"two_return_modes": 286' in completed.stdout
    assert '"observed_children": 191' in completed.stdout
    assert '"minimum_batch_margin_micro": 4472' in completed.stdout


def test_independent_verifier_fails_closed_on_a_missing_mode(
    tmp_path: Path,
) -> None:
    names = (
        "persistent_9_9i_two_return_modes.tsv",
        "persistent_9_9i_two_return_fixed_paths.tsv",
        "persistent_9_9i_two_return_observed_cases.tsv",
        "persistent_9_9i_two_return_observed_paths.tsv",
        "persistent_9_9i_two_return_summary.json",
    )
    for name in names:
        shutil.copyfile(ROOT / "data" / name, tmp_path / name)
    mode_path = tmp_path / names[0]
    lines = mode_path.read_text(encoding="utf-8").splitlines()
    mode_path.write_text(
        "\n".join(lines[:-1]) + "\n",
        encoding="utf-8",
    )

    completed = subprocess.run(
        [
            sys.executable,
            "src/verify_persistent_9_9i_independent.py",
            "--data-dir",
            str(tmp_path),
        ],
        cwd=ROOT,
        text=True,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        timeout=120,
    )
    assert completed.returncode != 0
    assert "stored mode ids are incomplete" in completed.stderr
