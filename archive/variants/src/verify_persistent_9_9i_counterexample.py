#!/usr/bin/env python3
"""Standalone verifier for one coarse persistent-9-9i counterexample."""

from __future__ import annotations

import json

SINGLETON_WEIGHT = 1799
BLOCK_WEIGHT = 2395
FLIP_COST = 1100
TWO_RETURN_DEBT = 22

TOKENS = (
    (0, 1),
    None,
    (2, 2),
    None,
    (3, 3),
    None,
    (4, 4),
    (5, 6),
    None,
    (7, 7),
    None,
    (8, 9),
    None,
    (10, 11),
    None,
    (12, 13),
    None,
)
KNOWN_EDGES = frozenset(
    {(0, 6), (1, 4), (2, 9), (3, 11), (4, 7), (5, 13)}
)
OBJECT_CUTS = (12, 9, 11, 6, 14, 8, 11)
TARGET_CYCLE = (12, 13, 5, 6, 0, 1, 4, 7, 8, 9, 2, 3, 11, 10)
EXPECTED_PHYSICAL_CUTS = (10, 7, 10, 6, 14, 6, 13)
EXPECTED_FINAL = (8, 9, 2, 1, 0, 6, 5, 13, 12, 11, 10, 3, 4, 7)


def edge(left: int, right: int) -> tuple[int, int]:
    return (left, right) if left < right else (right, left)


def target_edges() -> frozenset[tuple[int, int]]:
    return frozenset(
        edge(TARGET_CYCLE[index], TARGET_CYCLE[(index + 1) % len(TARGET_CYCLE)])
        for index in range(len(TARGET_CYCLE))
    )


def known_internal_edges() -> frozenset[tuple[int, int]]:
    return frozenset(
        edge(left, right)
        for token in TOKENS
        if token is not None
        for left, right in (token,)
        if left != right
    )


def maximal_runs(
    stack: tuple[int, ...], adjacency: frozenset[tuple[int, int]]
) -> tuple[tuple[int, ...], ...]:
    runs: list[tuple[int, ...]] = []
    current = [stack[0]]
    for left, right in zip(stack, stack[1:]):
        if edge(left, right) in adjacency:
            current.append(right)
        else:
            runs.append(tuple(current))
            current = [right]
    runs.append(tuple(current))
    return tuple(runs)


def potential(runs: tuple[tuple[int, ...], ...]) -> int:
    return sum(
        SINGLETON_WEIGHT if len(run) == 1 else BLOCK_WEIGHT for run in runs
    )


def reverse_object(obj: tuple[int, ...] | None) -> tuple[int, ...] | None:
    return None if obj is None else tuple(reversed(obj))


def advance_objects(
    objects: tuple[tuple[int, ...] | None, ...], cut: int
) -> tuple[tuple[tuple[int, ...] | None, ...], int]:
    physical_cut = sum(len(obj) for obj in objects[:cut] if obj is not None)
    sequence = tuple(
        reverse_object(obj) for obj in reversed(objects[:cut])
    ) + objects[cut:]
    collapsed: list[tuple[int, ...] | None] = []
    for obj in sequence:
        if (
            obj is not None
            and collapsed
            and collapsed[-1] is not None
            and edge(collapsed[-1][-1], obj[0]) in KNOWN_EDGES
        ):
            previous = collapsed.pop()
            assert previous is not None
            collapsed.append(previous + obj)
        else:
            collapsed.append(obj)
    return tuple(collapsed), physical_cut


def verify() -> dict[str, object]:
    if set(TARGET_CYCLE) != set(range(14)):
        raise AssertionError("target cycle is not a 14-cycle")
    adjacency = target_edges()
    required = known_internal_edges() | KNOWN_EDGES
    if not required <= adjacency:
        raise AssertionError("witness does not realize the emitted target forest")

    objects: tuple[tuple[int, ...] | None, ...] = tuple(
        None
        if token is None
        else ((token[0],) if token[0] == token[1] else token)
        for token in TOKENS
    )
    stack = tuple(node for obj in objects if obj is not None for node in obj)
    initial = stack
    physical_cuts: list[int] = []
    for object_cut in OBJECT_CUTS:
        objects, physical_cut = advance_objects(objects, object_cut)
        if physical_cut < 2:
            raise AssertionError("chosen witness uses a trivial physical flip")
        physical_cuts.append(physical_cut)
        stack = tuple(reversed(stack[:physical_cut])) + stack[physical_cut:]
        projected = tuple(
            node for obj in objects if obj is not None for node in obj
        )
        if stack != projected:
            raise AssertionError("symbolic cuts do not project to the concrete stack")

    if tuple(physical_cuts) != EXPECTED_PHYSICAL_CUTS:
        raise AssertionError("physical cuts changed")
    if stack != EXPECTED_FINAL:
        raise AssertionError("final stack changed")

    initial_runs = maximal_runs(initial, adjacency)
    final_runs = maximal_runs(stack, adjacency)
    initial_potential = potential(initial_runs)
    final_potential = potential(final_runs)
    escape_gain = (
        initial_potential
        - final_potential
        - FLIP_COST * len(physical_cuts)
    )
    batch_gain = escape_gain - TWO_RETURN_DEBT
    if initial_potential != 16169 or final_potential != 11379:
        raise AssertionError("witness potentials changed")
    if escape_gain != -2910 or batch_gain != -2932:
        raise AssertionError("witness no longer refutes the coarse controller")
    return {
        "branch": "exact-double-0",
        "target_cycle": TARGET_CYCLE,
        "initial_stack": initial,
        "object_cuts": OBJECT_CUTS,
        "physical_cuts": tuple(physical_cuts),
        "initial_runs": initial_runs,
        "final_stack": stack,
        "final_runs": final_runs,
        "initial_potential": initial_potential,
        "final_potential": final_potential,
        "escape_gain": escape_gain,
        "two_return_batch_gain": batch_gain,
    }


def main() -> int:
    print(json.dumps(verify(), indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
