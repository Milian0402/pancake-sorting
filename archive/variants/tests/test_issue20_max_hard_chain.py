from __future__ import annotations

import importlib.util
import sys
from pathlib import Path
from types import ModuleType

ROOT = Path(__file__).resolve().parents[1]


def load_checker() -> ModuleType:
    path = ROOT / "src/verify_issue20_max_hard_chain.py"
    spec = importlib.util.spec_from_file_location("issue20_max_hard_chain_test", path)
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = module
    spec.loader.exec_module(module)
    return module


def test_hamilton_path_classification() -> None:
    check = load_checker()
    for blocks in range(4, 14):
        assert check.brute_step_words(blocks) == check.classified_step_words(blocks)


def test_parameterized_words_pay() -> None:
    check = load_checker()
    for blocks in range(4, 80):
        for steps in check.classified_step_words(blocks):
            state = check.state_from_steps(blocks, steps)
            if steps == "-" * (blocks - 1):
                distance = check.reverse_distance_bound(blocks)
                assert 14 * distance <= check.endpoint_drop(blocks)
                continue
            word = check.explicit_word(blocks, steps)
            assert word is not None
            assert check.cyclic_goal(check.apply_word(state, word))
            assert 14 * len(word) <= check.endpoint_drop(blocks)


def test_reverse_bounds_and_direct_bases() -> None:
    check = load_checker()
    assert {blocks: len(word) for blocks, word in check.REVERSE_BASE_WORDS.items()} == {
        4: 5,
        5: 7,
        6: 9,
        7: 11,
        8: 13,
        9: 14,
    }
    assert check.reverse_distance_bound(24) == 36
    assert check.reverse_distance_bound(26) == 39
    assert check.reverse_distance_bound(27) == 41
    assert check.reverse_distance_bound(28) == 43
    assert check.reverse_distance_bound(29) == 44
    assert check.reverse_distance_bound(30) == 46
    for blocks, word in check.REVERSE_BASE_WORDS.items():
        state = check.state_from_steps(blocks, "-" * (blocks - 1))
        assert check.cyclic_goal(check.apply_word(state, word))


def test_arbitrary_length_lifts() -> None:
    check = load_checker()
    report = check.audit(10, 30, 2)
    assert report["status"] == "maximal hard-link all-block family proved"
    assert report["physical_lifts"]["checks"] > 0
    assert report["formula"]["minimum_margin"] >= 0
