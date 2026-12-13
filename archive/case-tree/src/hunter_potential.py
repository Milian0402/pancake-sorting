#!/usr/bin/env python3
"""Reference implementation of Hunter's paired cyclic potential.

Values are 0-based and n must be even. Partners are v ^ 1. This module is
intentionally independent of the optimized C scanner in exhaust_potential_gap.c.
"""
from __future__ import annotations

from collections import deque
from itertools import permutations
from math import factorial
from typing import Iterable

State = tuple[int, ...]


def partner(value: int) -> int:
    return value ^ 1


def target_adjacent(left: int, right: int, n: int) -> bool:
    return (left - right) % n in (1, n - 1)


def sim_run_ids(state: State) -> tuple[int, ...]:
    if not state:
        return ()
    n = len(state)
    run = 0
    result = [0]
    for left, right in zip(state, state[1:]):
        if not target_adjacent(left, right, n):
            run += 1
        result.append(run)
    return tuple(result)


def hunter_counts(state: State) -> tuple[int, int]:
    """Return (S,B) for Hunter's equivalence relation approx_state."""
    n = len(state)
    if n == 0 or n % 2:
        raise ValueError("state length must be positive and even")
    if set(state) != set(range(n)):
        raise ValueError("state must be a permutation of range(n)")

    positions = [0] * n
    for index, value in enumerate(state):
        positions[value] = index
    run_ids = sim_run_ids(state)

    singletons = 0
    block_runs: set[int] = set()
    for value in range(n):
        value_run = run_ids[positions[value]]
        partner_run = run_ids[positions[partner(value)]]
        if value_run != partner_run:
            singletons += 1
        else:
            block_runs.add(value_run)
    return singletons, len(block_runs)


def direct_equivalence_counts(state: State) -> tuple[int, int]:
    """Slower definition-level implementation used only as a test oracle."""
    n = len(state)
    positions = {value: index for index, value in enumerate(state)}
    run_ids = sim_run_ids(state)
    free = 0
    covered_runs: set[int] = set()
    for value in range(n):
        run = run_ids[positions[value]]
        if run != run_ids[positions[partner(value)]]:
            free += 1
        else:
            covered_runs.add(run)
    return free, len(covered_runs)


def nu2(state: State) -> int:
    singletons, blocks = hunter_counts(state)
    return 3 * singletons + 4 * blocks


def terminals(n: int) -> frozenset[State]:
    if n <= 0 or n % 2:
        raise ValueError("n must be positive and even")
    base = tuple(range(n))
    result: set[State] = set()
    for shift in range(n):
        rotation = base[shift:] + base[:shift]
        result.add(rotation)
        result.add(tuple(reversed(rotation)))
    if any(hunter_counts(state) != (0, 1) for state in result):
        raise AssertionError("terminal construction disagrees with Hunter counts")
    return frozenset(result)


def flip(state: State, cut: int) -> State:
    if not 2 <= cut <= len(state):
        raise ValueError("cut must lie in [2,n]")
    return tuple(reversed(state[:cut])) + state[cut:]


def exact_distances_to_one_run(n: int) -> dict[State, int]:
    distance = {state: 0 for state in terminals(n)}
    queue = deque(distance)
    while queue:
        state = queue.popleft()
        next_distance = distance[state] + 1
        for cut in range(2, n + 1):
            successor = flip(state, cut)
            if successor not in distance:
                distance[successor] = next_distance
                queue.append(successor)
    if len(distance) != factorial(n):
        raise AssertionError("prefix BFS did not reach the complete pancake graph")
    return distance


def finite_gap_summary(n: int) -> dict[str, int | None]:
    distance = exact_distances_to_one_run(n)
    max_gap2 = max(2 * value - nu2(state) for state, value in distance.items())
    nonterminal = [
        2 * value - nu2(state)
        for state, value in distance.items()
        if value > 0
    ]
    max_nonterminal_gap2 = max(nonterminal) if nonterminal else None
    frontier_count = sum(
        value > 0 and 2 * value - nu2(state) == max_nonterminal_gap2
        for state, value in distance.items()
    )
    return {
        "n": n,
        "states": len(distance),
        "terminals": len(terminals(n)),
        "max_distance": max(distance.values()),
        "max_gap2": max_gap2,
        "max_nonterminal_gap2": max_nonterminal_gap2,
        "frontier_states": frontier_count,
    }
