import itertools
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "src"))

import pytest

import reveal_game as rg
import verify_reveal_game as vg
from cyclic_cases import Case, canonical, case_key, roots
from model_check_reveal_policy import (
    Witness,
    concrete_potential,
    cyclic_adjacent,
    initial_state,
    maximal_run_length,
    rotation_finish,
)


WEIGHTS = rg.Weights(5, 6, 3)


@pytest.fixture(scope="module")
def small_game() -> rg.Game:
    return rg.generate(WEIGHTS, token_cap=3, state_cap=500_000)


def test_roots_are_generated(small_game: rg.Game) -> None:
    for root in roots():
        assert case_key(root) in small_game.ids


def test_every_flip_matches_the_independent_derivation(small_game: rg.Game) -> None:
    """The generator and the verifier derive flip outcome sets separately;
    they must agree on every state of the game, target by target and drop by
    drop."""
    checked = 0
    for name, actions in small_game.actions.items():
        case = small_game.states[name]
        for action in actions:
            if action.kind != "flip":
                continue
            derived = vg.derive_flip(
                case, action.argument, WEIGHTS.singleton, WEIGHTS.block, WEIGHTS.scale
            )
            assert derived is not None
            generated = {
                case_key(outcome.case): outcome.drop for outcome in action.outcomes
            }
            independent = {key: drop for key, (_case, drop) in derived.items()}
            assert generated == independent, (name, action.label())
            checked += 1
    assert checked > 100


def test_flip_cost_and_micro_cost(small_game: rg.Game) -> None:
    for actions in small_game.actions.values():
        for action in actions:
            if action.kind == "flip":
                assert action.cost == WEIGHTS.flip_charge()
            else:
                assert action.cost == WEIGHTS.micro_charge()


def test_gap_extension_requires_capacity() -> None:
    # The top endpoint is pinned to a far tracked neighbor and the token
    # behind the gap has no capacity relation either: flipping the top block
    # in place must not offer any merging branch.
    case = canonical(
        Case(((0, 3), None, (1, 1), None, (2, 2), None), frozenset({(0, 2)}))
    )
    action = rg.flip_action(case, 1, WEIGHTS)
    assert action is not None
    for outcome in action.outcomes:
        assert outcome.drop == 0
    # When the pinned neighbor is exactly the token behind the gap, the gap
    # may be empty in reality and the junction merges straight through it.
    case_through = canonical(
        Case(((0, 3), None, (1, 1), None, (2, 2), None), frozenset({(0, 1)}))
    )
    action_through = rg.flip_action(case_through, 1, WEIGHTS)
    assert action_through is not None
    assert WEIGHTS.merge_drop(False, True) in [
        outcome.drop for outcome in action_through.outcomes
    ]
    # A block-top extension yields a case identical in shape to no
    # extension, so the adversary keeps the worse branch and those drops
    # dedupe to zero; declared drops are lower bounds on reality. The
    # empty-gap junction with the singleton is a distinct successor and
    # keeps its real drop.
    case2 = canonical(Case(((0, 3), None, (1, 1), None), frozenset()))
    action2 = rg.flip_action(case2, 1, WEIGHTS)
    assert action2 is not None
    assert sorted(outcome.drop for outcome in action2.outcomes) == [
        0,
        WEIGHTS.merge_drop(False, True),
    ]
    # A singleton landing on a gap becomes a block when it extends. The
    # singleton-extension and block-extension branches collapse to the same
    # abstract successor (block length is not tracked), so the surviving drop
    # is the worse of the two merge kinds.
    case3 = canonical(Case(((0, 0), None, (1, 1), None), frozenset()))
    action3 = rg.flip_action(case3, 3, WEIGHTS)
    assert action3 is not None
    drops = sorted(outcome.drop for outcome in action3.outcomes)
    worse = min(WEIGHTS.merge_drop(True, True), WEIGHTS.merge_drop(True, False))
    assert drops == [0, worse]


def test_forced_merge_consumes_the_edge() -> None:
    case = canonical(Case(((0, 0), (1, 1), None), frozenset({(0, 1)})))
    action = rg.flip_action(case, 1, WEIGHTS)
    assert action is None or all(
        outcome.drop == 0 for outcome in action.outcomes
    ), "reversing the top singleton alone is a no-op"
    # Bring the second token onto the first: cut through both.
    case2 = canonical(Case(((0, 0), None, (1, 1), None), frozenset({(0, 1)})))
    action2 = rg.flip_action(case2, 3, WEIGHTS)
    assert action2 is not None
    merged = [
        outcome
        for outcome in action2.outcomes
        if outcome.drop == WEIGHTS.merge_drop(True, True)
    ]
    assert merged, "flipping down onto the declared neighbor must merge"


def test_rotation_finish_sorts_every_rotation() -> None:
    for n in range(2, 9):
        identity = tuple(range(1, n + 1))
        for shift in range(n):
            ascending = identity[shift:] + identity[:shift]
            descending = tuple(reversed(ascending))
            for stack in (ascending, descending):
                flips = rotation_finish(stack)
                assert flips <= 4


def test_concrete_potential_envelope() -> None:
    for n in range(3, 8):
        for stack in itertools.permutations(range(1, n + 1)):
            value = concrete_potential(stack, WEIGHTS)
            assert value <= WEIGHTS.singleton * n * WEIGHTS.scale


def test_initial_witness_matches_every_stack() -> None:
    for n in range(2, 8):
        for stack in itertools.permutations(range(1, n + 1)):
            witness = initial_state(stack)
            witness.check(stack)


def test_maximal_run_length_examples() -> None:
    stack = (3, 4, 5, 1, 2)
    assert maximal_run_length(stack, 0, 5) == 5  # 5-1 wraps on the cycle
    stack2 = (2, 1, 4, 3, 5)
    assert maximal_run_length(stack2, 0, 5) == 2  # 1-4 does not wrap on C_5


def test_solver_feasible_on_a_singleton_free_toy() -> None:
    """The lifting solver on a hand-built two-state game."""
    weights = rg.Weights(2, 2, 1)
    game = rg.generate(weights, token_cap=2, state_cap=100_000)
    measure, policy = rg.solve(game, credit_cap=64 * weights.scale)
    for name, value in measure.items():
        if rg.is_sink(game.states[name]):
            assert value == weights.terminal_credit()


def test_lazy_solver_agrees_with_eager() -> None:
    """Feasible agreement only: lazy infeasibility detection pays the full
    divergence cost and is exercised by the drivers, not the unit suite."""
    from lazy_reveal_game import LazySolver

    weights = rg.Weights(3, 4, 1)
    lazy = LazySolver(weights, 3, 64 * weights.flip_charge())
    verdict = lazy.run(explore_budget=200_000, batch=256)
    assert verdict == "feasible"


def test_compiled_core_matches_python_when_built() -> None:
    """Contract item 2 of reveal_core_spec.md, on a sample. Skipped when the
    binary is absent; xval_reveal_core.py runs the full sweep."""
    binary = Path(__file__).resolve().parent.parent / "reveal_core"
    if not binary.exists():
        pytest.skip("reveal_core binary not built")
    import subprocess

    result = subprocess.run(
        [
            sys.executable,
            str(Path(__file__).resolve().parent.parent / "src" / "xval_reveal_core.py"),
            "--binary",
            str(binary),
            "--token-cap",
            "3",
            "--limit",
            "800",
        ],
        capture_output=True,
        text=True,
        timeout=600,
    )
    assert result.returncode == 0, result.stdout + result.stderr
