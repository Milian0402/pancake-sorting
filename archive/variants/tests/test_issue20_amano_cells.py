from __future__ import annotations

import importlib.util
import sys
from pathlib import Path
from types import ModuleType

ROOT = Path(__file__).resolve().parents[1]


def load_module(name: str, path: Path) -> ModuleType:
    spec = importlib.util.spec_from_file_location(name, path)
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = module
    spec.loader.exec_module(module)
    return module


def test_amano_recurrent_cells_and_boundary_package() -> None:
    verifier = load_module(
        "issue20_amano_cells_test",
        ROOT / "src/verify_issue20_amano_cells.py",
    )
    for blocks in range(4, 18, 2):
        row = verifier.verify_even_block_count(blocks)
        assert row.flips == 15 * blocks // 2 + 2
        assert row.progress == 7 * blocks - 2
        assert row.correction_drop == 65
        assert row.surplus == 7
        assert row.recurrent_cells == blocks // 2 - 2
        assert (
            row.boundary_flips,
            row.boundary_progress,
            row.boundary_correction_drop,
            row.boundary_surplus,
        ) == (32, 26, 65, 7)


def test_generic_word_requires_the_guarded_entry_interface() -> None:
    verifier = load_module(
        "issue20_amano_guard_test",
        ROOT / "src/verify_issue20_amano_cells.py",
    )
    witness = verifier.guard_necessity_witness()
    ledger = witness["ledger"]
    assert ledger["flips"] == 13
    assert ledger["progress"] == 9
    assert ledger["correction_drop"] == 6
    assert ledger["surplus"] == -41


def test_immediate_discharge_shortcut_fails_on_a_guarded_build_exit() -> None:
    verifier = load_module(
        "issue20_amano_immediate_test",
        ROOT / "src/verify_issue20_amano_cells.py",
    )
    assert verifier.count_immediate_two_flip_discharges(8, 4) == 0


def test_full_paths_match_the_existing_independent_issue20_model() -> None:
    verifier = load_module(
        "issue20_amano_crosscheck",
        ROOT / "src/verify_issue20_amano_cells.py",
    )
    audit = load_module(
        "issue20_existing_crosscheck",
        ROOT / "src/issue20_local_audit.py",
    )
    fields = (
        "singleton",
        "block",
        "hard",
        "top_block",
        "bottom_block",
        "two_end_blocks",
        "no_block",
        "ss",
        "sb",
        "bb",
    )
    for blocks in (4, 6, 8):
        start = verifier.heydari_sudborough(blocks)
        word = verifier.f1(blocks) + verifier.f2(blocks)
        for state in verifier.apply(start, word):
            zero_based = tuple(value - 1 for value in state)
            expected = audit.features(zero_based)
            actual = verifier.features(state)
            assert tuple(getattr(actual, field) for field in fields) == tuple(
                getattr(expected, field) for field in fields
            )
            assert verifier.potential(actual) == audit.potential_original(zero_based)
