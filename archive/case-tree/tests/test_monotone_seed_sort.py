from __future__ import annotations

from bisect import bisect_left
from collections import deque
from itertools import permutations
import json
from pathlib import Path
import subprocess
import sys

import pytest

from monotone_seed_sort import MonotoneSeed, best_seed, sort_from_seed


def replay(state, word):
    """Independent physical replay; do not use the constructor's flip helper."""
    state = tuple(state)
    for cut in word:
        assert 2 <= cut <= len(state)
        state = state[:cut][::-1] + state[cut:]
    return state


def physical_seed_word(state, seed):
    """Reference construction that actually reverses the stack after each cut."""
    stack = list(state)
    word = []

    def flip(cut):
        if cut <= 1:
            return
        stack[:cut] = reversed(stack[:cut])
        if word and word[-1] == cut:
            word.pop()
        else:
            word.append(cut)

    if seed.descending:
        setup = (len(stack),) if seed.start == 0 else (
            seed.stop, seed.length, len(stack)
        )
    else:
        setup = () if seed.stop == len(stack) else (seed.stop, len(stack))
    for cut in setup:
        flip(cut)
    for pending in range(len(stack) - seed.length, 0, -1):
        cut = bisect_left(stack, stack[0], lo=pending)
        flip(cut)
        flip(cut - 1)
    assert stack == list(range(len(stack)))
    return tuple(word)


def check_certificate(state, selected_seed=None):
    original = tuple(state)
    certificate = sort_from_seed(state, selected_seed)
    assert tuple(state) == original
    assert replay(state, certificate.flips) == tuple(range(len(state)))
    assert len(certificate.flips) <= certificate.flip_bound
    assert all(a != b for a, b in zip(certificate.flips, certificate.flips[1:]))
    if certificate.seed is not None:
        seed = certificate.seed
        block = state[seed.start:seed.stop]
        assert list(block) == sorted(block, reverse=seed.descending)
        assert certificate.flip_bound <= 2 * (len(state) - len(block)) + 2 + seed.descending
    return certificate


@pytest.mark.parametrize("n", range(9))
def test_all_permutations_through_eight(n):
    for state in permutations(range(n)):
        check_certificate(state)


def test_seed_selection_matches_all_monotone_subblocks():
    # A separate quadratic oracle includes nonmaximal subblocks, both
    # directions, and exact physical setup replay instead of _setup().
    for n in range(1, 7):
        for state in permutations(range(n)):
            best_bound = 2 * n + 3
            for start in range(n):
                for stop in range(start + 1, n + 1):
                    for descending in (False, True):
                        block = state[start:stop]
                        if list(block) != sorted(block, reverse=descending):
                            continue
                        if descending:
                            cuts = (n,) if start == 0 else (stop, len(block), n)
                        else:
                            cuts = () if stop == n else (stop, n)
                        cuts = tuple(k for k in cuts if k > 1)
                        endpoint = replay(state, cuts)
                        assert list(endpoint[-len(block):]) == sorted(block)
                        selected = MonotoneSeed(start, stop, descending)
                        certificate = check_certificate(state, selected)
                        assert certificate.flips == physical_seed_word(state, selected)
                        best_bound = min(best_bound, 2 * (n - len(block)) + len(cuts))
            assert sort_from_seed(state).flip_bound == best_bound


def test_shuffled_odd_banks_attain_adjacency_lower_bound():
    # Every internal target adjacency is absent initially. One flip can
    # create at most one, so the replayed n-1 word is also optimal.
    for m in range(3, 9):
        for middle in permutations(range(1, m - 1)):
            odds = (0, *middle, m - 1)
            state = tuple(range(0, 2 * m, 2)) + tuple(2 * i + 1 for i in odds)
            assert all(abs(a - b) != 1 for a, b in zip(state, state[1:]))
            certificate = check_certificate(state, MonotoneSeed(0, m, False))
            assert len(certificate.flips) == len(state) - 1


def test_sharp_seed_family_matches_exact_distances():
    # Independent BFS, including every legal prefix cut, checks the claimed
    # tight 2r+2 bound without relying on the constructor's bookkeeping.
    for n in range(6, 9):
        goal = tuple(range(n))
        distances = {goal: 0}
        queue = deque([goal])
        while queue:
            state = queue.popleft()
            for cut in range(2, n + 1):
                neighbor = state[:cut][::-1] + state[cut:]
                if neighbor not in distances:
                    distances[neighbor] = distances[state] + 1
                    queue.append(neighbor)
        for r in range(1, (n - 4) // 2 + 1):
            omitted = tuple(range(2, 2 * r + 1, 2))
            seed = tuple(x for x in range(n) if x not in omitted)
            for tail in permutations(omitted):
                state = seed + tail
                assert distances[state] == 2 * r + 2
                assert len(check_certificate(state).flips) == distances[state]


def test_large_structured_inputs():
    n = 5000
    for state in (
        list(range(n)),
        list(reversed(range(n))),
        list(range(0, n, 2)) + [1] + list(range(n - 3, 1, -2)) + [n - 1],
    ):
        check_certificate(state)


@pytest.mark.parametrize("state", [(0, 0), (1,), (-1, 0), (0, 2), (False,), (0.0,), ("0",)])
def test_invalid_permutations_are_rejected(state):
    with pytest.raises(ValueError, match="permutation"):
        sort_from_seed(state)


def test_empty_and_singleton():
    assert best_seed(()) is None
    assert sort_from_seed(()).flips == ()
    assert sort_from_seed(()).flip_bound == 0
    assert sort_from_seed([0]).flips == ()
    assert sort_from_seed([0]).flip_bound == 0


@pytest.mark.parametrize("seed", [
    MonotoneSeed(-1, 2, False), MonotoneSeed(0, 4, False),
    MonotoneSeed(1, 1, False), MonotoneSeed(0, 3, False),
    MonotoneSeed(0, 2, True), MonotoneSeed(0.0, 2, False),
    MonotoneSeed(0, 2, 1),
])
def test_invalid_explicit_seeds_are_rejected(seed):
    with pytest.raises(ValueError, match="seed"):
        sort_from_seed((0, 2, 1), seed)


def test_best_budget_does_not_claim_shortest_word():
    state = (0, 2, 4, 1, 3, 5)
    automatic = check_certificate(state)
    explicit = check_certificate(state, MonotoneSeed(0, 3, False))
    assert automatic.flip_bound < explicit.flip_bound
    assert len(explicit.flips) == 5 < len(automatic.flips)


def test_cli_emits_replayable_json():
    script = Path(__file__).resolve().parents[1] / "src" / "monotone_seed_sort.py"
    result = subprocess.run(
        [sys.executable, str(script), "0", "2", "4", "1", "3", "5", "--seed", "0", "3"],
        check=True, capture_output=True, text=True,
    )
    certificate = json.loads(result.stdout)
    assert replay(certificate["input"], certificate["flips"]) == tuple(range(6))
    assert len(certificate["flips"]) == 5
    invalid = subprocess.run(
        [sys.executable, str(script), "0", "0"], capture_output=True, text=True,
    )
    assert invalid.returncode == 2
    assert "expected a permutation" in invalid.stderr
