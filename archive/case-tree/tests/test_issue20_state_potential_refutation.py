from __future__ import annotations

import importlib.util
import sys
from pathlib import Path
from types import ModuleType

ROOT = Path(__file__).resolve().parents[1]


def load_module() -> ModuleType:
    path = ROOT / "src/refute_issue20_state_potential.py"
    spec = importlib.util.spec_from_file_location(
        "issue20_state_potential_refutation_test", path
    )
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = module
    spec.loader.exec_module(module)
    return module


def test_n14_queue_free_potential_is_rigorously_refuted() -> None:
    check = load_module()
    result = check.certify_n14()
    assert result.n == 14
    assert result.features.singleton == 0
    assert result.features.block == 6
    assert result.features.hard == 0
    assert result.potential == 111
    assert result.terminal_potential == -113
    assert result.potential_budget_flips == 8
    assert result.no_path_at_or_below == 8
    assert result.exact_distance == 9
    assert result.upper_path == (2, 8, 14, 4, 2, 6, 2, 11, 3)
    assert result.quotient_forward_states == 22413
    assert result.quotient_backward_states == 14718


def test_original_issue20_potential_survives_this_obstruction() -> None:
    check = load_module()
    result = check.certify_n14()
    assert result.original_issue20_budget_flips == 10
    assert result.exact_distance == 9


def test_target_dihedral_canonicalization_preserves_flip_orbits() -> None:
    check = load_module()
    state = check.START_14
    size = len(state)
    baseline = check.canonical_target_dihedral(state)
    for shift in range(size):
        rotated = tuple((value + shift) % size for value in state)
        reflected = tuple((-value) % size for value in rotated)
        assert check.canonical_target_dihedral(rotated) == baseline
        assert check.canonical_target_dihedral(reflected) == baseline
        for length in range(2, size + 1):
            expected = check.canonical_target_dihedral(
                check.flip(state, length)
            )
            assert check.canonical_target_dihedral(
                check.flip(rotated, length)
            ) == expected
            assert check.canonical_target_dihedral(
                check.flip(reflected, length)
            ) == expected
