from __future__ import annotations

import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))

import verify_anonymized_reveal_game as anonymous_verifier  # noqa: E402
import verify_reveal_game as base_verifier  # noqa: E402
from cyclic_cases import Case, canonical  # noqa: E402


def test_clean_verifier_uses_custom_roots_and_restores_hooks(
    tmp_path: Path, monkeypatch
) -> None:
    certificate = tmp_path / "empty.tsv"
    certificate.write_text(
        "state\ttokens\tedges\tmarker\tcredit\taction\t"
        "outcome_index\ttarget\tdrop\tcost\ttag\n",
        encoding="utf-8",
    )
    root = canonical(Case(((0, 0), None), frozenset()))
    original_roots = base_verifier.roots

    def fake_verify(*args):
        assert args[-1] is True
        assert base_verifier.roots() == (root,)
        return {}

    monkeypatch.setattr(base_verifier, "verify", fake_verify)
    report = anonymous_verifier.verify(
        certificate,
        18,
        24,
        11,
        64,
        1_000_000,
        clean=True,
        required_roots=[root],
    )
    assert report["endpoint_anonymization_verified"] is True
    assert report["clean_accounting_verified"] is True
    assert report["custom_roots_verified"] is True
    assert base_verifier.roots is original_roots