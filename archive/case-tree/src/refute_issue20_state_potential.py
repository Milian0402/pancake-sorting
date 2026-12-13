#!/usr/bin/env python3
"""Exact counterexample to the queue-free issue #20 state potential.

The lower bound is a target-dihedral meet-in-the-middle exhaustion. Prefix
reversals commute with target rotations and reflections, so quotienting cannot
remove a path. The default n=14 certificate is small enough for a focused test.
"""
from __future__ import annotations

import argparse
import json
from dataclasses import asdict, dataclass
from pathlib import Path

FLIP_COST = 28
START_14 = (0, 1, 11, 12, 13, 8, 9, 10, 6, 7, 3, 2, 4, 5)
PATH_14 = (2, 8, 14, 4, 2, 6, 2, 11, 3)
START_21 = tuple(
    value
    for block in range(7)
    for value in range(3 * block + 2, 3 * block - 1, -1)
)
PATH_21 = (3, 18, 3, 12, 15, 12, 21, 12, 6, 18, 3)


@dataclass(frozen=True, slots=True)
class Features:
    singleton: int
    block: int
    hard: int
    bb: int
    ends: int
    two_end_blocks: int
    no_block: int


@dataclass(frozen=True, slots=True)
class Certificate:
    n: int
    start: tuple[int, ...]
    features: Features
    potential: int
    terminal_potential: int
    potential_budget_flips: int
    exact_distance: int
    upper_path: tuple[int, ...]
    forward_level_sizes: tuple[int, ...]
    backward_level_sizes: tuple[int, ...]
    quotient_forward_states: int
    quotient_backward_states: int
    no_path_at_or_below: int
    original_issue20_budget_flips: int | None


def adjacent(left: int, right: int, size: int) -> bool:
    return abs(left - right) in (1, size - 1)


def signed_gap(value: int, size: int) -> int:
    value %= size
    if value > size // 2:
        value -= size
    return value


def features(permutation: tuple[int, ...]) -> Features:
    size = len(permutation)
    runs: list[tuple[int, int, int, int]] = []
    begin = 0
    while begin < size:
        end = begin
        while end + 1 < size and adjacent(
            permutation[end], permutation[end + 1], size
        ):
            end += 1
        length = end - begin + 1
        orientation = 0
        if length > 1:
            orientation = (
                1
                if (permutation[begin + 1] - permutation[begin]) % size == 1
                else -1
            )
        runs.append(
            (permutation[begin], permutation[end], length, orientation)
        )
        begin = end + 1

    singleton = sum(length == 1 for _, _, length, _ in runs)
    block = len(runs) - singleton
    hard = bb = 0
    for left, right in zip(runs, runs[1:]):
        if left[2] > 1 and right[2] > 1:
            bb += 1
            hard += int(
                left[3] == right[3]
                and abs(signed_gap(right[0] - left[1], size)) == 3
            )
    top = int(runs[0][2] > 1)
    bottom = int(runs[-1][2] > 1)
    return Features(
        singleton=singleton,
        block=block,
        hard=hard,
        bb=bb,
        ends=top + bottom,
        two_end_blocks=int(top and bottom and block >= 2),
        no_block=int(block == 0),
    )


def state_potential(
    permutation: tuple[int, ...], *, two_end_weight: int = 84
) -> int:
    value = features(permutation)
    return (
        30 * value.singleton
        + 47 * value.block
        + 28 * value.hard
        - 19 * value.bb
        - 82 * value.ends
        + two_end_weight * value.two_end_blocks
        + 62 * value.no_block
        + 4
    )


def original_issue20_potential(permutation: tuple[int, ...]) -> int:
    value = features(permutation)
    return (
        15 * value.singleton
        + 30 * value.block
        + 2
        - value.hard
        - 3 * value.bb
        - 17 * value.ends
        + 5 * value.two_end_blocks
        + 31 * value.no_block
    )


def flip(permutation: tuple[int, ...], length: int) -> tuple[int, ...]:
    return tuple(reversed(permutation[:length])) + permutation[length:]


def apply(
    permutation: tuple[int, ...], path: tuple[int, ...]
) -> tuple[int, ...]:
    for length in path:
        permutation = flip(permutation, length)
    return permutation


def terminal(size: int) -> tuple[int, ...]:
    return tuple(range(size))


def is_terminal(permutation: tuple[int, ...]) -> bool:
    value = features(permutation)
    return value.singleton == 0 and value.block == 1


def canonical_target_dihedral(
    permutation: tuple[int, ...],
) -> tuple[int, ...]:
    size = len(permutation)
    offset = permutation[0]
    rotated = tuple((value - offset) % size for value in permutation)
    reflected = tuple((-value) % size for value in rotated)
    return min(rotated, reflected)


def quotient_levels(
    seeds: set[tuple[int, ...]], depth: int
) -> tuple[tuple[frozenset[tuple[int, ...]], ...], int]:
    normalized = {canonical_target_dihedral(seed) for seed in seeds}
    levels: list[set[tuple[int, ...]]] = [normalized]
    seen = set(normalized)
    size = len(next(iter(normalized)))
    for _ in range(depth):
        next_level: set[tuple[int, ...]] = set()
        for state in levels[-1]:
            for length in range(2, size + 1):
                successor = canonical_target_dihedral(flip(state, length))
                if successor not in seen:
                    seen.add(successor)
                    next_level.add(successor)
        levels.append(next_level)
    return tuple(frozenset(level) for level in levels), len(seen)


def certify(
    start: tuple[int, ...],
    upper_path: tuple[int, ...],
    *,
    two_end_weight: int,
    original_budget: bool,
) -> Certificate:
    size = len(start)
    end = apply(start, upper_path)
    assert is_terminal(end), end

    lower_cutoff = len(upper_path) - 1
    left_depth = lower_cutoff // 2
    right_depth = lower_cutoff - left_depth
    forward, forward_count = quotient_levels({start}, left_depth)
    backward, backward_count = quotient_levels({terminal(size)}, right_depth)
    for left, left_level in enumerate(forward):
        for right, right_level in enumerate(backward):
            if left + right <= lower_cutoff:
                assert left_level.isdisjoint(right_level), (left, right)

    terminal_value = state_potential(
        end, two_end_weight=two_end_weight
    )
    start_value = state_potential(
        start, two_end_weight=two_end_weight
    )
    difference = start_value - terminal_value
    assert difference % FLIP_COST == 0

    original_flips: int | None = None
    if original_budget:
        original_difference = (
            original_issue20_potential(start)
            - original_issue20_potential(end)
        )
        assert original_difference % 14 == 0
        original_flips = original_difference // 14

    return Certificate(
        n=size,
        start=start,
        features=features(start),
        potential=start_value,
        terminal_potential=terminal_value,
        potential_budget_flips=difference // FLIP_COST,
        exact_distance=len(upper_path),
        upper_path=upper_path,
        forward_level_sizes=tuple(len(level) for level in forward),
        backward_level_sizes=tuple(len(level) for level in backward),
        quotient_forward_states=forward_count,
        quotient_backward_states=backward_count,
        no_path_at_or_below=lower_cutoff,
        original_issue20_budget_flips=original_flips,
    )


def certify_n14() -> Certificate:
    result = certify(
        START_14,
        PATH_14,
        two_end_weight=84,
        original_budget=True,
    )
    assert result.features == Features(0, 6, 0, 5, 2, 1, 0)
    assert result.potential_budget_flips == 8
    assert result.exact_distance == 9
    assert result.original_issue20_budget_flips == 10
    return result


def certify_endpoint_patch() -> Certificate:
    result = certify(
        START_21,
        PATH_21,
        two_end_weight=112,
        original_budget=False,
    )
    assert result.features == Features(0, 7, 0, 6, 2, 1, 0)
    assert result.potential_budget_flips == 10
    assert result.exact_distance == 11
    return result


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--extended", action="store_true")
    parser.add_argument("--json-out", type=Path)
    args = parser.parse_args()

    report: dict[str, object] = {
        "status": "queue-free state potential refuted",
        "n14": asdict(certify_n14()),
    }
    if args.extended:
        report["endpoint_weight_112"] = asdict(
            certify_endpoint_patch()
        )

    text = json.dumps(report, indent=2, sort_keys=True)
    print(text)
    if args.json_out is not None:
        args.json_out.parent.mkdir(parents=True, exist_ok=True)
        args.json_out.write_text(text + "\n", encoding="utf-8")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
