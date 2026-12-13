from __future__ import annotations

import importlib.util
import sys
from pathlib import Path
from types import ModuleType

ROOT = Path(__file__).resolve().parents[1]
SRC = ROOT / "src"
if str(SRC) not in sys.path:
    sys.path.insert(0, str(SRC))


def load_module(name: str, path: Path) -> ModuleType:
    spec = importlib.util.spec_from_file_location(name, path)
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = module
    spec.loader.exec_module(module)
    return module


def verifier() -> ModuleType:
    return load_module(
        "issue20_amano_fifo_test",
        ROOT / "src/verify_issue20_amano_fifo.py",
    )


def test_parameterized_family_and_boundary_package() -> None:
    check = verifier()
    for blocks in range(4, 22, 2):
        row = check.verify_even_block_count(blocks)
        assert row.flips == 15 * blocks // 2 + 2
        assert row.progress == 7 * blocks - 2
        assert row.correction_drop == 65
        assert row.surplus == 7
        assert row.generic_batches == blocks // 2 - 2
        assert row.fifo
        assert row.escrow_local
        assert row.parity_final_custody
        assert row.sorted
        assert (
            row.boundary_flips,
            row.boundary_progress,
            row.boundary_correction_drop,
            row.boundary_surplus,
        ) == (32, 26, 65, 7)


def test_discharge_mapping_is_fifo_not_lifo() -> None:
    check = verifier()
    for blocks in range(6, 34, 2):
        build_layers = tuple(range(4, blocks, 2))
        _, middle, _ = check.f2_parts(blocks)
        discharge_labels = tuple(layer for layer, _ in middle)
        mapped_builds = tuple(blocks + 1 - layer for layer in discharge_labels)
        assert mapped_builds == build_layers
        if len(build_layers) > 1:
            assert mapped_builds != tuple(reversed(build_layers))


def test_escrow_localizes_every_generic_debt() -> None:
    check = verifier()
    row, events = check.verify_even_block_count(12, return_events=True)
    assert row.generic_batches == 4
    enqueues = tuple(event for event in events if event.kind == "enqueue")
    dequeues = tuple(event for event in events if event.kind == "dequeue")
    assert tuple(event.batch for event in enqueues) == (4, 6, 8, 10)
    assert tuple(event.batch for event in dequeues) == (4, 6, 8, 10)
    assert all(event.escrow_surplus == 0 for event in events)
    assert all(event.escrow_drop == 14 * event.flips for event in events)
    assert tuple(event.q_after - event.q_before for event in enqueues) == (1, 1, 1, 1)
    assert tuple(event.q_after - event.q_before for event in dequeues) == (-1, -1, -1, -1)
    assert enqueues[-1].q_after == 4
    assert dequeues[-1].q_after == 0


def test_exact_physical_pipeline_scales() -> None:
    check = verifier()
    row = check.verify_even_block_count(100)
    assert row.pancakes == 700
    assert row.generic_batches == 48
    assert row.first_batch == 4
    assert row.last_batch == 98
    assert row.fifo and row.parity_final_custody and row.sorted


def test_parity_final_layer_factorizations() -> None:
    check = verifier()
    for blocks in (*range(6, 102, 2), 998, 1000):
        final = check.expected_parity_final_states(blocks)
        _, middle, suffix = check.f2_parts(blocks)
        assert middle[-1][1] == final.word
        assert suffix == final.suffix
        assert check.flip(final.before, final.word[0]) == final.after_first
        assert check.flip(final.after_first, final.word[1]) == final.after_second
        assert check.apply(final.after_second, final.suffix)[-1] == tuple(
            range(1, 7 * blocks + 1)
        )
        row = check.verify_even_block_count(blocks)
        assert row.parity_final_custody


def test_feature_model_matches_the_existing_issue20_checker() -> None:
    check = verifier()
    audit_path = ROOT / "src/issue20_local_audit.py"
    if not audit_path.is_file():
        return
    audit = load_module("issue20_amano_fifo_crosscheck", audit_path)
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
    blocks = 8
    start = check.heydari_sudborough(blocks)
    word = check.f1(blocks) + check.f2(blocks)
    for state in check.apply(start, word):
        zero_based = tuple(value - 1 for value in state)
        expected = audit.features(zero_based)
        actual = check.features(state)
        assert tuple(getattr(actual, field) for field in fields) == tuple(
            getattr(expected, field) for field in fields
        )
        assert check.potential(actual) == audit.potential_original(zero_based)
