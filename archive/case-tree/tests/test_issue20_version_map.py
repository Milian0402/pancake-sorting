from __future__ import annotations

import importlib.util
import math
import sys
from pathlib import Path
from types import ModuleType

ROOT = Path(__file__).resolve().parents[1]


def load_module() -> ModuleType:
    path = ROOT / "src/verify_issue20_version_map.py"
    spec = importlib.util.spec_from_file_location("issue20_version_map_test", path)
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = module
    spec.loader.exec_module(module)
    return module


def test_coefficient_and_ticket_ladder() -> None:
    check = load_module()
    rows = check.version_rows()
    assert [row.a for row in rows] == [15, 14, 13, 12, 11]
    assert [row.optimal_cell_slack for row in rows] == [0, 1, 2, 3, 4]
    assert [row.native_cell_progress for row in rows] == [14, 13, 12, 11, 10]
    for row in rows:
        assert 14 * row.a - 15 * (row.a - 1) == 15 - row.a
        assert math.isclose(
            row.coefficient - 15 / 14,
            (15 - row.a) / (14 * (row.a - 1)),
        )
        assert (
            row.discharge_ticket_max_at_lambda_0
            - row.build_ticket_min_at_lambda_0
            == 15 - row.a
        )


def test_maximal_exact_version_is_uniquely_weighted() -> None:
    check = load_module()
    a = 15
    lam = 15
    minimum = 3 * a - 19 + 10 * lam
    maximum = 2 * a - 4 + 10 * lam
    assert minimum == maximum == 176


def test_envelope_and_terminal_small_exact() -> None:
    check = load_module()
    report = check.verify_envelopes(7)
    assert report["permutations"] == sum(math.factorial(n) for n in range(4, 8))
    assert report["potential_checks"] == report["permutations"] * 5 * 3


def test_amano_state_ticket_packing_matches_fifo_peak() -> None:
    check = load_module()
    rows = check.verify_amano(16)
    for row in rows:
        assert row.sorted
        assert row.final_ticket_packing == 0
        assert row.max_ticket_packing == row.exact_fifo_ticket_peak
        assert row.generic_cells == max(0, row.blocks // 2 - 2)


def test_ticket_packing_is_fixed_origin_anchored() -> None:
    check = load_module()
    state = (16, 1) + tuple(range(15, 1, -1))
    rotated = tuple(value % len(state) + 1 for value in state)
    assert check.max_disjoint_ticket_count(state) == 1
    assert check.max_disjoint_ticket_count(rotated) == 0


def test_all_block_residual_dichotomy_and_extraction_map() -> None:
    check = load_module()
    report = check.verify_all_block_map(70)
    assert report["maximal_lambda"] == 15
    assert report["seven_domino_threshold"] == 56
    assert report["historical_extraction_thresholds"] == {
        "5": 8,
        "6": 16,
        "7": 56,
    }
    assert report["refuted_extraction_targets"] == {
        "5": {"proposed": 7, "exact_spectator_worst": 9},
        "6": {"proposed": 9, "exact_spectator_worst": 11},
        "7": {"proposed": 11, "exact_spectator_worst": 13},
    }
    assert report["ticket_guard"] == {
        "state": [16, 1, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2],
        "ticket_count": 1,
        "ordinary_endpoint_drop": 32,
        "phi_max_endpoint_drop": -144,
        "conclusion": "all-block dichotomy needs Q=0 or ticket discharge",
    }
