#!/usr/bin/env python3
"""Exhaust the mixed signed/paired strip through a small unit count.

A target unit is either:

* B: one signed atomic target interval;
* F: two unsigned atoms which must be adjacent in the terminal chain.

A prefix reversal reverses atom order and toggles the sign of every B atom.
The target is the complete target-unit word or its full reversal. For every
target type pattern whose unit 0 is a block, the checker enumerates every stack
order and every block orientation, computes exact distances by reverse BFS, and
checks the candidate bounds

    p >= 1:  D <= 2q + 3p - 2,
    p == 0:  D <= 2q - 1,

from states with block 0 on top.

This is finite evidence only. It does not prove the arbitrary-size mixed-strip
theorem in notebook/two-pair-handoff-and-mixed-strip.md.
"""
from __future__ import annotations

import argparse
import itertools
from collections import deque

Atom = tuple[str, int, int]
State = tuple[Atom, ...]


def reverse_atom(atom: Atom) -> Atom:
    kind, unit, orientation = atom
    if kind == "B":
        return kind, unit, -orientation
    return atom


def flip(state: State, cut: int) -> State:
    return tuple(reverse_atom(atom) for atom in reversed(state[:cut])) + state[cut:]


def target_word(types: tuple[str, ...]) -> State:
    out: list[Atom] = []
    for unit, kind in enumerate(types):
        if kind == "B":
            out.append(("B", unit, 1))
        else:
            out.extend((("F", unit, 0), ("F", unit, 1)))
    return tuple(out)


def reverse_word(word: State) -> State:
    return tuple(reverse_atom(atom) for atom in reversed(word))


def states(types: tuple[str, ...]):
    base: list[Atom] = []
    block_units: list[int] = []
    for unit, kind in enumerate(types):
        if kind == "B":
            base.append(("B", unit, 1))
            block_units.append(unit)
        else:
            base.extend((("F", unit, 0), ("F", unit, 1)))

    for order in itertools.permutations(base):
        for signs in itertools.product((1, -1), repeat=len(block_units)):
            sign = dict(zip(block_units, signs))
            yield tuple((kind, unit, sign[unit]) if kind == "B" else atom
                        for atom in order
                        for kind, unit, _orientation in (atom,))


def exact_distances(types: tuple[str, ...]) -> dict[State, int]:
    goal = target_word(types)
    goals = {goal, reverse_word(goal)}
    distance = {state: 0 for state in goals}
    queue: deque[State] = deque(goals)
    while queue:
        state = queue.popleft()
        next_distance = distance[state] + 1
        for cut in range(1, len(state) + 1):
            nxt = flip(state, cut)
            if nxt == state or nxt in distance:
                continue
            distance[nxt] = next_distance
            queue.append(nxt)
    return distance


def type_patterns(units: int):
    # Unit 0 is the designated top-capable block. Every remaining target unit
    # is independently preformed (B) or split (F).
    for tail in itertools.product(("B", "F"), repeat=units - 1):
        yield ("B",) + tail


def check_pattern(types: tuple[str, ...]) -> tuple[int, State, int, int]:
    distance = exact_distances(types)
    q = types.count("B")
    p = types.count("F")
    bound = 2 * q + 3 * p - (2 if p else 1)

    worst = -1
    witness: State | None = None
    enumerated = 0
    for state in states(types):
        enumerated += 1
        if state[0][:2] != ("B", 0):
            continue
        value = distance[state]
        if value > worst:
            worst = value
            witness = state
    if witness is None:
        raise AssertionError("no block-0-top states")
    if worst > bound:
        raise AssertionError(
            f"types={types}: exact worst {worst} exceeds {bound}; witness={witness}"
        )
    return worst, witness, bound, enumerated


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--max-units", type=int, default=4)
    args = parser.parse_args()
    if not 1 <= args.max_units <= 5:
        raise SystemExit("--max-units must lie in 1..5; five is already a larger finite run")

    print("types\tq\tp\tworst\tbound\tenumerated")
    checked = 0
    for units in range(1, args.max_units + 1):
        for types in type_patterns(units):
            worst, _witness, bound, enumerated = check_pattern(types)
            print(
                f"{''.join(types)}\t{types.count('B')}\t{types.count('F')}\t"
                f"{worst}\t{bound}\t{enumerated}"
            )
            checked += 1
    print(f"PASS: {checked} target-type patterns through {args.max_units} units")


if __name__ == "__main__":
    main()
