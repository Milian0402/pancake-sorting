from __future__ import annotations

import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))

import verify_anonymized_reveal_game as av  # noqa: E402
import verify_reveal_game as vg  # noqa: E402
from verify_published_certificate import pinned_start  # noqa: E402
from context_control_assault import (  # noqa: E402
    SearchConfig,
    make_solver,
    translate_published_leaf,
)
from cyclic_cases import Case, canonical  # noqa: E402


def control_config() -> SearchConfig:
    return SearchConfig(
        18,
        24,
        11,
        token_cap=12,
        credit_cap_flips=8,
        explore_budget=100,
        batch=8,
    )


def test_context_weights_price_only_physical_flips() -> None:
    weights = control_config().weights()
    assert weights.micro_charge() == 0
    assert weights.flip_charge() == 11 * weights.scale


def test_context_solver_emits_zero_cost_bookkeeping_actions() -> None:
    case = translate_published_leaf(
        pinned_start("8-1b-e-b").replace("|", " ")
    )
    solver = make_solver([case], control_config())
    root = solver.root_ids[0]
    solver.expand(root)
    actions = solver.raw_actions[root]
    assert actions is not None
    bookkeeping = [
        action
        for action in actions
        if action.kind in {"observe", "forget", "anonymize"}
    ]
    assert bookkeeping
    assert all(action.flips == 0 and action.cost == 0 for action in bookkeeping)
    assert all(
        action.cost == solver.weights.flip_charge()
        for action in actions
        if action.kind == "flip"
    )


def test_anonymous_verifier_accepts_clean_custom_roots(
    tmp_path: Path, monkeypatch
) -> None:
    certificate = tmp_path / "empty.tsv"
    certificate.write_text(
        "state\ttokens\tedges\tmarker\tcredit\taction\t"
        "outcome_index\ttarget\tdrop\tcost\ttag\n",
        encoding="utf-8",
    )
    root = canonical(Case(((0, 0), None), frozenset()))
    original_roots = vg.roots

    def fake_verify(*args):
        assert args[-1] is True
        assert tuple(vg.roots()) == (root,)
        return {}

    monkeypatch.setattr(vg, "verify", fake_verify)
    report = av.verify(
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
    assert vg.roots is original_roots
