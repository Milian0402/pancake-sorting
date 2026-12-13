from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))

from cyclic_cases import Case, canonical, expand, is_terminal, roots


def test_roots_have_expected_children():
    singleton, block = roots()
    singleton_children, _ = expand(singleton)
    block_children, _ = expand(block)
    assert len(singleton_children) == 3
    assert len(block_children) == 4
    assert sum(is_terminal(case) for case in block_children) == 1


def test_one_block_can_close_target_cycle():
    block = canonical(Case(((0, 1), None), frozenset()))
    children, _ = expand(block)
    terminal = [case for case in children if is_terminal(case)]
    assert terminal == [canonical(Case(((0, 1),), frozenset({(0, 1)}), True))]


def test_nonterminal_cycle_is_a_stalled_proof_obligation():
    cycle = canonical(
        Case(
            ((0, 0), (1, 1), (2, 2)),
            frozenset({(0, 1), (1, 2), (0, 2)}),
            True,
        )
    )
    assert not is_terminal(cycle)
    children, endpoint = expand(cycle)
    assert children == []
    assert endpoint is None


def test_canonicalization_renames_isomorphic_cases():
    left = canonical(Case(((8, 9), None, (3, 3), None), frozenset({(8, 3)})))
    right = canonical(Case(((2, 7), None, (11, 11), None), frozenset({(2, 11)})))
    assert left == right
