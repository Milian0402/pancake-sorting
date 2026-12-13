#!/usr/bin/env python3
"""Exhaustively verify the constructive one-free-pair reduction.

For every even permutation through n=8 whose Hunter decomposition has exactly
one split partner pair (S=2), the explicit construction is replayed:

1. bring one free endpoint to the top, if necessary;
2. stop if that delivery already makes the state all-block;
3. otherwise reverse the prefix ending immediately before its mate.

Both cuts must lie outside every current block core.  The result must have
S=0 and at most one more block than the input.  The construction uses at most
two prefix reversals, independently of n.
"""
from __future__ import annotations

import argparse
import itertools
from dataclasses import dataclass

State = tuple[int, ...]


def target_adjacent(a: int, b: int, n: int) -> bool:
    difference = (a - b) % n
    return difference == 1 or difference == n - 1


def partner(value: int) -> int:
    return value ^ 1


@dataclass(frozen=True)
class Decomposition:
    singletons: int
    blocks: int
    forbidden_cuts: frozenset[int]
    free_positions: tuple[int, ...]


def decompose(state: State) -> Decomposition:
    n = len(state)
    run_starts = [0]
    for position in range(1, n):
        if not target_adjacent(state[position - 1], state[position], n):
            run_starts.append(position)
    run_starts.append(n)

    singleton_count = 0
    block_count = 0
    forbidden: set[int] = set()
    free_positions: list[int] = []

    for lo, hi in zip(run_starts, run_starts[1:]):
        run_values = set(state[lo:hi])
        marked = [
            position
            for position in range(lo, hi)
            if partner(state[position]) in run_values
        ]
        if not marked:
            singleton_count += hi - lo
            free_positions.extend(range(lo, hi))
            continue

        first, last = marked[0], marked[-1]
        expected = list(range(first, last + 1))
        if marked != expected:
            raise AssertionError((state, lo, hi, marked))
        if last == first:
            raise AssertionError("a block core cannot have size one")

        singleton_count += (first - lo) + (hi - 1 - last)
        free_positions.extend(range(lo, first))
        free_positions.extend(range(last + 1, hi))
        block_count += 1
        for cut in range(first + 1, last + 1):
            forbidden.add(cut)

    return Decomposition(
        singletons=singleton_count,
        blocks=block_count,
        forbidden_cuts=frozenset(forbidden),
        free_positions=tuple(free_positions),
    )


def flip(state: State, cut: int) -> State:
    if cut < 2 or cut > len(state):
        raise ValueError(f"invalid nontrivial cut {cut}")
    return tuple(reversed(state[:cut])) + state[cut:]


def reduce_one_pair(state: State) -> tuple[State, tuple[int, ...]]:
    initial = decompose(state)
    if initial.singletons != 2:
        raise ValueError("the construction requires exactly one free pair")

    free_values = [state[position] for position in initial.free_positions]
    if len(free_values) != 2 or partner(free_values[0]) != free_values[1]:
        raise AssertionError((state, free_values))

    current = state
    cuts: list[int] = []

    # Prefer a free top.  Otherwise bring the first free endpoint to the top by
    # reversing through it.  Since the endpoint is free, the cut is outside a
    # block core.
    current_dec = decompose(current)
    if 0 in current_dec.free_positions:
        endpoint = current[0]
    else:
        position = current_dec.free_positions[0]
        endpoint = current[position]
        cut = position + 1
        if cut in current_dec.forbidden_cuts:
            raise AssertionError((current, cut, current_dec))
        current = flip(current, cut)
        cuts.append(cut)
        if current[0] != endpoint:
            raise AssertionError("chosen endpoint was not delivered to the top")

    # The delivery can itself fuse the two cyclic runs. A second flip would
    # then cut the newly formed block, so stop as soon as the goal is reached.
    if decompose(current).singletons == 0:
        return current, tuple(cuts)

    mate = partner(endpoint)
    mate_position = current.index(mate)
    if mate_position == 0:
        raise AssertionError("distinct pair endpoints cannot share a position")

    # If the mate is not already second, reverse the prefix immediately before
    # it.  The top endpoint lands immediately above its mate.
    if mate_position > 1:
        cut = mate_position
        current_dec = decompose(current)
        if cut in current_dec.forbidden_cuts:
            raise AssertionError((current, cut, current_dec))
        current = flip(current, cut)
        cuts.append(cut)

    if abs(current.index(endpoint) - current.index(mate)) != 1:
        raise AssertionError((state, cuts, current))

    final = decompose(current)
    if final.singletons != 0:
        raise AssertionError((state, cuts, current, final))
    if final.blocks > initial.blocks + 1:
        raise AssertionError((state, cuts, initial, final))
    if len(cuts) > 2:
        raise AssertionError(cuts)
    return current, tuple(cuts)


def check_n(n: int) -> int:
    checked = 0
    for state in itertools.permutations(range(n)):
        if decompose(state).singletons != 2:
            continue
        reduce_one_pair(state)
        checked += 1
    print(f"n={n}: checked {checked} one-pair states")
    return checked


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--max-n", type=int, default=8)
    args = parser.parse_args()
    total = 0
    for n in range(2, args.max_n + 1, 2):
        total += check_n(n)
    print(f"PASS: explicit one-pair reduction verified on {total} states")


if __name__ == "__main__":
    main()
