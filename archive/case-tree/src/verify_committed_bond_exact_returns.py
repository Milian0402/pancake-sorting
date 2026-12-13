#!/usr/bin/env python3
"""Replay two exact 9-9i returns under the committed-bond potential."""
from __future__ import annotations

import argparse
import json
from pathlib import Path
from typing import Sequence

A = 1799
B = 2395
C = 1100
SOURCE = (
    1, 2, 10, 11, 3, 26, 0, 7, 6, 12, 5, 9, 8, 17, 16, 22, 15,
    19, 18, 14, 21, 20, 4, 24, 25, 23, 13,
)
CUTS = (
    (7, 25, 23, 3, 25, 20),
    (6, 25, 23, 2, 25, 21),
)
EXPECTED_ADDITIONS = (
    ((25, 26), (2, 3), (0, 1)),
    ((9, 10), (5, 6), (7, 8)),
)


def edge(left: int, right: int) -> tuple[int, int]:
    if left == right:
        raise ValueError("target edges cannot be loops")
    return (left, right) if left < right else (right, left)


def cycle_edges(size: int) -> frozenset[tuple[int, int]]:
    return frozenset(edge(value, (value + 1) % size) for value in range(size))


def physical_edges(stack: Sequence[int]) -> frozenset[tuple[int, int]]:
    return frozenset(edge(left, right) for left, right in zip(stack, stack[1:]))


def component_lengths(
    stack: Sequence[int], marked: frozenset[tuple[int, int]]
) -> tuple[int, ...]:
    if not marked <= physical_edges(stack):
        raise AssertionError("a committed bond is not physically realized")
    lengths = [1]
    for left, right in zip(stack, stack[1:]):
        if edge(left, right) in marked:
            lengths[-1] += 1
        else:
            lengths.append(1)
    return tuple(lengths)


def potential(stack: Sequence[int], marked: frozenset[tuple[int, int]]) -> int:
    return sum(A if length == 1 else B for length in component_lengths(stack, marked))


def build_report() -> dict[str, object]:
    stack = SOURCE
    target = cycle_edges(len(stack))
    marked = frozenset(target & physical_edges(stack))
    initial_potential = potential(stack, marked)
    gains: list[int] = []
    additions_by_stage: list[list[list[int]]] = []
    component_lengths_by_stage: list[list[int]] = []

    for cuts in CUTS:
        before = potential(stack, marked)
        additions: list[tuple[int, int]] = []
        for cut in cuts:
            if cut < 1 or cut > len(stack):
                raise AssertionError("cut outside the stack")
            if cut < len(stack):
                old_boundary = edge(stack[cut - 1], stack[cut])
                if old_boundary in marked:
                    raise AssertionError("archived return cuts a committed bond")
            stack = tuple(reversed(stack[:cut])) + stack[cut:]
            if cut < len(stack):
                landing = edge(stack[cut - 1], stack[cut])
                if landing in target and landing not in marked:
                    marked = frozenset(set(marked) | {landing})
                    additions.append(landing)
            if not marked <= physical_edges(stack):
                raise AssertionError("archived return loses a committed bond")
        gains.append(before - potential(stack, marked) - C * len(cuts))
        additions_by_stage.append([list(item) for item in additions])
        component_lengths_by_stage.append(list(component_lengths(stack, marked)))

    if tuple(gains) != (-11, -11):
        raise AssertionError(f"committed return scores changed: {gains}")
    if tuple(tuple(tuple(item) for item in stage) for stage in additions_by_stage) != EXPECTED_ADDITIONS:
        raise AssertionError("committed landing schedule changed")
    final_potential = potential(stack, marked)
    if initial_potential != 37746 or final_potential != 24568:
        raise AssertionError("committed return potentials changed")

    return {
        "status": "two exact returns replayed under one committed potential",
        "source_size": len(SOURCE),
        "weights": {"singleton": A, "block": B, "flip": C},
        "cuts": [list(stage) for stage in CUTS],
        "committed_additions": additions_by_stage,
        "stage_gains": gains,
        "total_return_debt": -sum(gains),
        "initial_potential": initial_potential,
        "final_potential": final_potential,
        "component_lengths_after_each_return": component_lengths_by_stage,
        "no_committed_bond_split": True,
    }


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--json-out", type=Path)
    args = parser.parse_args()
    report = build_report()
    rendered = json.dumps(report, indent=2, sort_keys=True) + "\n"
    print(rendered, end="")
    if args.json_out is not None:
        args.json_out.parent.mkdir(parents=True, exist_ok=True)
        args.json_out.write_text(rendered, encoding="utf-8")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
