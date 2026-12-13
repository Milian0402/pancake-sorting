#!/usr/bin/env python3
"""Independent audit for the queue-free issue #20 potential.

The checker does not share state representation or feature code with the C++
target-dihedral scanner. Exhaustive results are finite falsification evidence,
not an arbitrary-n proof.
"""
from __future__ import annotations

import argparse
import itertools
import json
import math
from collections import deque
from dataclasses import dataclass
from pathlib import Path

FLIP_COST = 28
EXPECTED_CLOSING_DEPTH = {4: 1, 5: 3, 6: 3, 7: 5, 8: 6, 9: 8}


@dataclass(frozen=True, slots=True)
class Run:
    left: int
    right: int
    length: int
    orientation: int


@dataclass(frozen=True, slots=True)
class Features:
    singleton: int
    block: int
    hard: int
    top_block: int
    bottom_block: int
    two_end_blocks: int
    no_block: int
    ss: int
    sb: int
    bb: int

    @property
    def ends(self) -> int:
        return self.top_block + self.bottom_block


def adjacent(left: int, right: int, size: int) -> bool:
    return abs(left - right) in (1, size - 1)


def signed_gap(value: int, size: int) -> int:
    value %= size
    if value > size // 2:
        value -= size
    return value


def features(permutation: tuple[int, ...]) -> Features:
    size = len(permutation)
    decomposition: list[Run] = []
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
        decomposition.append(
            Run(
                left=permutation[begin],
                right=permutation[end],
                length=length,
                orientation=orientation,
            )
        )
        begin = end + 1

    singleton = sum(run.length == 1 for run in decomposition)
    block = len(decomposition) - singleton
    hard = ss = sb = bb = 0
    for left, right in zip(decomposition, decomposition[1:]):
        left_block = left.length > 1
        right_block = right.length > 1
        if left_block and right_block:
            bb += 1
        elif left_block or right_block:
            sb += 1
        else:
            ss += 1
        hard += int(
            left_block
            and right_block
            and left.orientation == right.orientation
            and abs(signed_gap(right.left - left.right, size)) == 3
        )

    top = int(decomposition[0].length > 1)
    bottom = int(decomposition[-1].length > 1)
    return Features(
        singleton=singleton,
        block=block,
        hard=hard,
        top_block=top,
        bottom_block=bottom,
        two_end_blocks=int(top and bottom and block >= 2),
        no_block=int(block == 0),
        ss=ss,
        sb=sb,
        bb=bb,
    )


def original_potential(value: Features) -> int:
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


def state_potential(value: Features) -> int:
    return (
        30 * value.singleton
        + 47 * value.block
        + 28 * value.hard
        - 19 * value.bb
        - 82 * value.ends
        + 84 * value.two_end_blocks
        + 62 * value.no_block
        + 4
    )


def potential(permutation: tuple[int, ...]) -> int:
    return state_potential(features(permutation))


def relation_to_original(value: Features) -> int:
    return (
        2 * original_potential(value)
        - 13 * value.block
        - 13 * value.bb
        + 30 * value.hard
        - 48 * value.ends
        + 74 * value.two_end_blocks
    )


def flip(permutation: tuple[int, ...], length: int) -> tuple[int, ...]:
    return tuple(reversed(permutation[:length])) + permutation[length:]


def apply(
    permutation: tuple[int, ...], lengths: tuple[int, ...]
) -> tuple[int, ...]:
    for length in lengths:
        permutation = flip(permutation, length)
    return permutation


def opening_move(permutation: tuple[int, ...]) -> tuple[int, tuple[int, ...], int]:
    value = features(permutation)
    if not value.no_block:
        raise ValueError("opening_move requires an all-singleton state")
    size = len(permutation)
    top = permutation[0]
    positions = sorted(
        permutation.index(neighbor)
        for neighbor in ((top - 1) % size, (top + 1) % size)
    )
    length = next(position for position in positions if position >= 2)
    after = flip(permutation, length)
    assert features(after).block == 1
    drop = potential(permutation) - potential(after)
    assert drop >= 75
    return length, after, drop


def check_envelope(max_runs: int) -> int:
    checked = 0
    for run_count in range(1, max_runs + 1):
        for word in itertools.product((0, 1), repeat=run_count):
            singleton = word.count(0)
            block = word.count(1)
            bb = sum(left and right for left, right in zip(word, word[1:]))
            top = word[0]
            bottom = word[-1]
            ends = top + bottom
            both = int(top and bottom and block >= 2)
            no_block = int(block == 0)
            # H <= BB, so H=BB is the envelope-maximizing choice.
            upper = (
                30 * singleton
                + 47 * block
                + 28 * bb
                - 19 * bb
                - 82 * ends
                + 84 * both
                + 62 * no_block
                + 4
            )
            minimum_size = singleton + 2 * block
            assert upper <= 30 * minimum_size + 66, (word, upper)
            checked += 1
    return checked


def direct_data(size: int) -> tuple[
    list[tuple[int, ...]],
    list[tuple[int, ...]],
    list[Features],
    list[int],
    list[bool],
]:
    permutations = list(itertools.permutations(range(size)))
    index = {state: position for position, state in enumerate(permutations)}
    transitions = [
        tuple(index[flip(state, length)] for length in range(2, size + 1))
        for state in permutations
    ]
    feature_rows = [features(state) for state in permutations]
    base = [state_potential(value) for value in feature_rows]
    terminal = [value.singleton == 0 and value.block == 1 for value in feature_rows]
    return permutations, transitions, feature_rows, base, terminal


def direct_closing_depth(size: int, max_depth: int) -> int | None:
    _, transitions, _, base, terminal = direct_data(size)
    current = base[:]
    best = [10**9] * len(base)
    for depth in range(1, max_depth + 1):
        current = [
            FLIP_COST + min(current[next_state] for next_state in row)
            for row in transitions
        ]
        best = [min(old, new) for old, new in zip(best, current)]
        failing = [
            state
            for state in range(len(base))
            if not terminal[state] and best[state] > base[state]
        ]
        if not failing:
            return depth
    return None


def check_all_block(size: int) -> dict[str, int]:
    _, transitions, feature_rows, _, terminal = direct_data(size)
    unseen = -1
    distance = [unseen] * len(transitions)
    queue: deque[int] = deque()
    for state, is_terminal in enumerate(terminal):
        if is_terminal:
            distance[state] = 0
            queue.append(state)
    while queue:
        state = queue.popleft()
        for next_state in transitions[state]:
            if distance[next_state] == unseen:
                distance[next_state] = distance[state] + 1
                queue.append(next_state)

    count = equality = 0
    max_distance = 0
    min_slack = 10**9
    for state, value in enumerate(feature_rows):
        if terminal[state] or value.singleton != 0:
            continue
        count += 1
        bound = value.block + value.hard + 2
        slack = bound - distance[state]
        assert slack >= 0, (size, state, value, distance[state], bound)
        equality += slack == 0
        max_distance = max(max_distance, distance[state])
        min_slack = min(min_slack, slack)
    return {
        "states": count,
        "max_distance": max_distance,
        "min_slack": min_slack if count else -1,
        "equality": equality,
    }


def shifted(value: int, layer: int) -> int:
    return value + 7 * layer


def xi(layer: int) -> tuple[int, ...]:
    return tuple(shifted(value, layer) for value in (1, 7, 5, 3, 6, 4, 2))


def heydari_sudborough(blocks: int) -> tuple[int, ...]:
    return tuple(value for layer in range(blocks) for value in xi(layer))


def s0() -> tuple[int, ...]:
    return (6, 2, 4, 3, 2)


def generic_build_word(layer: int) -> tuple[int, ...]:
    first = tuple(shifted(value, layer) for value in (4, 6, 5, 4, 3, 7, 5))
    return first + (3, 5, 4, 3, 2, 6)


def f1(blocks: int) -> tuple[int, ...]:
    result = list(s0())
    for layer in range(2, blocks, 2):
        result.extend(generic_build_word(layer))
    return tuple(result)


def f2_parts(
    blocks: int,
) -> tuple[
    tuple[int, ...],
    tuple[tuple[int, tuple[int, ...]], ...],
    tuple[int, ...],
]:
    half = blocks // 2
    if blocks % 4 == 2:
        prefix = (
            shifted(2, blocks - 1),
            shifted(7, blocks - 1),
            shifted(3, 0),
            shifted(3, half),
            shifted(5, half),
            shifted(0, half),
            shifted(6, 0),
            shifted(6, blocks - 1),
            shifted(3, half),
            shifted(5, half),
            shifted(4, half),
            shifted(6, blocks - 1),
        )
        middle = tuple(
            (layer, (shifted(5, layer), shifted(6, 0)))
            for layer in range(blocks - 3, 2, -2)
        )
        suffix = (shifted(5, 1), shifted(5, blocks - 1))
    else:
        prefix = (
            shifted(2, blocks - 1),
            shifted(0, half),
            shifted(2, half),
            shifted(4, half - 1),
            shifted(6, 0),
            shifted(7, blocks - 1),
            shifted(3, 0),
            shifted(4, 0),
            shifted(2, 0),
            shifted(6, half),
            shifted(7, blocks - 1),
        )
        middle = tuple(
            (layer, (shifted(6, layer), shifted(6, 0)))
            for layer in range(blocks - 3, 2, -2)
        )
        suffix = (
            shifted(6, 1),
            shifted(2, 0),
            shifted(6, blocks - 1),
        )
    return prefix, middle, suffix


def f2(blocks: int) -> tuple[int, ...]:
    prefix, middle, suffix = f2_parts(blocks)
    return prefix + tuple(value for _, word in middle for value in word) + suffix


def check_amano(max_blocks: int) -> dict[str, int]:
    cells = 0
    for blocks in range(4, max_blocks + 1, 2):
        state = heydari_sudborough(blocks)
        identity = tuple(range(1, 7 * blocks + 1))
        initial = potential(state)

        state = apply(state, s0())
        state = apply(state, generic_build_word(2))
        for layer in range(4, blocks, 2):
            before = potential(state)
            state = apply(state, generic_build_word(layer))
            assert before - potential(state) == FLIP_COST * 13
            cells += 1

        prefix, middle, suffix = f2_parts(blocks)
        state = apply(state, prefix)
        for _, word in middle:
            before = potential(state)
            state = apply(state, word)
            assert before - potential(state) == FLIP_COST * 2
        state = apply(state, suffix)
        assert state == identity

        full_word = f1(blocks) + f2(blocks)
        final = apply(heydari_sudborough(blocks), full_word)
        assert final == identity
        assert initial - potential(final) - FLIP_COST * len(full_word) == 123
    return {"max_blocks": max_blocks, "generic_cells": cells, "surplus": 123}


def audit(max_n: int, max_depth: int, max_amano_blocks: int) -> dict[str, object]:
    if max_n > 9:
        raise ValueError("the independent unquotiented checker supports max_n <= 9")
    envelope_words = check_envelope(14)
    opening_states = relation_checks = 0
    direct_rows: list[dict[str, object]] = []

    for size in range(4, max_n + 1):
        for state in itertools.permutations(range(size)):
            value = features(state)
            assert state_potential(value) == relation_to_original(value)
            assert state_potential(value) <= 30 * size + 66
            relation_checks += 1
            if value.no_block:
                opening_move(state)
                opening_states += 1
            if value.singleton == 0 and value.block == 1:
                assert state_potential(value) == -113

        closing_depth = direct_closing_depth(size, max_depth)
        assert closing_depth == EXPECTED_CLOSING_DEPTH[size], (
            size,
            closing_depth,
        )
        all_block = check_all_block(size)
        direct_rows.append(
            {
                "n": size,
                "permutations": math.factorial(size),
                "closing_depth": closing_depth,
                "all_block": all_block,
            }
        )

    amano = check_amano(max_amano_blocks)
    return {
        "status": "finite audit only; arbitrary-n coverage open",
        "potential": "30S+47B+28H-19BB-82T+84E+62U+4",
        "flip_cost": FLIP_COST,
        "envelope": "Psi <= 30n+66",
        "terminal": -113,
        "envelope_words": envelope_words,
        "relation_checks": relation_checks,
        "opening_states": opening_states,
        "direct": direct_rows,
        "amano": amano,
    }


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--max-n", type=int, default=8)
    parser.add_argument("--max-depth", type=int, default=12)
    parser.add_argument("--max-amano-blocks", type=int, default=16)
    parser.add_argument("--json-out", type=Path)
    args = parser.parse_args()

    report = audit(args.max_n, args.max_depth, args.max_amano_blocks)
    text = json.dumps(report, indent=2, sort_keys=True)
    print(text)
    if args.json_out is not None:
        args.json_out.parent.mkdir(parents=True, exist_ok=True)
        args.json_out.write_text(text + "\n", encoding="utf-8")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
