#!/usr/bin/env python3
"""Verify the issue #20 all-block theorem in the maximal hard-link case H=B-1.

The arbitrary-size proof has three ingredients:
1. classify Hamilton paths in the directed target graph i -> i+2 or i-1;
2. replay explicit prefix-signed words for every non-reverse class;
3. handle the all-minus class using accepted burnt-pancake bounds:
   bounded exact values through B=27, the exact odd-size theorems, and
   T(B) <= T(B-1)+2 for even B>=28.

Finite enumeration audits the path classification only for small B and
replays physical arbitrary-length lifts.
"""
from __future__ import annotations

import argparse
import itertools
import json
import math
import random
from pathlib import Path
from typing import Iterable

REVERSE_BASE_WORDS: dict[int, tuple[int, ...]] = {
    4: (1, 3, 4, 3, 1),
    5: (3, 4, 3, 4, 3, 4, 3),
    6: (1, 5, 1, 3, 6, 3, 1, 5, 1),
    7: (4, 6, 4, 7, 2, 4, 2, 6, 3, 5, 3),
    8: (1, 7, 8, 7, 8, 7, 8, 7, 8, 7, 8, 7, 1),
    9: (2, 7, 1, 6, 8, 2, 6, 9, 4, 2, 8, 9, 8, 1),
}

# T(B), the exact distance of the all-burnt identity [-1,...,-B].
# Jäger--Oijid (arXiv:2601.09447) state that the published values through 27
# are correct except T(24)=37 and T(26)=40, which are the corrected values
# used here.
EXACT_T_10_27: dict[int, int] = {
    10: 18, 11: 19, 12: 21, 13: 22, 14: 23, 15: 24,
    16: 26, 17: 28, 18: 29, 19: 30, 20: 32, 21: 33,
    22: 35, 23: 36, 24: 37, 25: 39, 26: 40, 27: 42,
}


def signed_flip(state: tuple[int, ...], length: int) -> tuple[int, ...]:
    return tuple(-value for value in reversed(state[:length])) + state[length:]


def apply_word(state: tuple[int, ...], word: Iterable[int]) -> tuple[int, ...]:
    for length in word:
        if not 1 <= length <= len(state):
            raise AssertionError((len(state), length))
        state = signed_flip(state, length)
    return state


def cyclic_goal(state: tuple[int, ...]) -> bool:
    blocks = len(state)
    if all(value > 0 for value in state):
        return all((state[i + 1] - state[i]) % blocks == 1 for i in range(blocks - 1))
    if all(value < 0 for value in state):
        labels = tuple(-value for value in state)
        return all(
            (labels[i + 1] - labels[i]) % blocks == blocks - 1
            for i in range(blocks - 1)
        )
    return False


def path_from_steps(blocks: int, steps: str) -> tuple[int, ...] | None:
    current = 0
    path = [current]
    seen = {current}
    for step in steps:
        current = (current + (2 if step == "+" else -1)) % blocks
        if current in seen:
            return None
        seen.add(current)
        path.append(current)
    return tuple(path)


def brute_step_words(blocks: int) -> set[str]:
    return {
        word
        for bits in itertools.product("+-", repeat=blocks - 1)
        if path_from_steps(blocks, word := "".join(bits)) is not None
    }


def symmetric_parameters(blocks: int) -> tuple[tuple[int, int], ...]:
    result = []
    for q in range(1, (blocks + 1) // 3 + 1):
        remainder = blocks + 1 - 3 * q
        if remainder >= 0 and remainder % 2 == 0:
            result.append((remainder // 2, q))
    return tuple(result)


def classified_step_words(blocks: int) -> set[str]:
    if blocks < 4:
        raise ValueError("classification is stated for B>=4")
    result = {"-" * (blocks - 1)}
    if blocks % 2:
        result.add("+" * (blocks - 1))
    for a, q in symmetric_parameters(blocks):
        result.add("+" * a + "-++" * (q - 1) + "-" + "+" * a)
    if blocks % 3 == 0:
        q = blocks // 3
        result.add("+" + "-++" * (q - 1) + "-")
        result.add("-++" * (q - 1) + "-+")
    return result


def all_plus_word(blocks: int) -> tuple[int, ...]:
    assert blocks % 2 == 1
    return ((blocks - 1) // 2, *range(blocks - 1, 0, -1))


def symmetric_word(blocks: int, a: int, q: int) -> tuple[int, ...]:
    assert 2 * a + 3 * q == blocks + 1
    result: list[int] = []
    if a >= 2:
        for j in range(q - 1, 0, -1):
            result.extend((a + 3*j, a + 3*j + 1, a + 3*j + 2, a + 3*j + 1))
        result.extend((a + 1, a + 2, a + 1, a, a - 1))
        result.extend(range(blocks - 1, 3*q, -1))
    elif a == 1:
        for j in range(q, 0, -1):
            result.extend((3*j - 1, 3*j, 3*j - 1, 3*j - 2))
    else:
        assert q >= 2
        result.extend((blocks - 2, blocks - 1, 2, 3, 2))
        for j in range(2, q):
            result.extend((3*j - 2, 3*j - 1, 3*j, 3*j - 1))
    return tuple(result)


def asymmetric_right_word(blocks: int, q: int) -> tuple[int, ...]:
    assert blocks == 3*q and q >= 2
    result: list[int] = []
    for j in range(q - 1, 0, -1):
        result.extend((3*j, 3*j + 1, 3*j + 2, 3*j + 1))
    result.extend((1, 2, 1))
    return tuple(result)


def asymmetric_left_word(blocks: int, q: int) -> tuple[int, ...]:
    assert blocks == 3*q and q >= 2
    result: list[int] = []
    for j in range(q - 2, 0, -1):
        result.extend((3*j + 1, 3*j + 2, 3*j + 3, 3*j + 2))
    result.extend((2, 3, 2, 1, blocks - 2, blocks - 1, 1))
    return tuple(result)


def explicit_word(blocks: int, steps: str) -> tuple[int, ...] | None:
    if steps == "-" * (blocks - 1):
        return REVERSE_BASE_WORDS.get(blocks)
    if steps == "+" * (blocks - 1):
        return all_plus_word(blocks)
    for a, q in symmetric_parameters(blocks):
        if steps == "+" * a + "-++" * (q - 1) + "-" + "+" * a:
            return symmetric_word(blocks, a, q)
    if blocks % 3 == 0:
        q = blocks // 3
        if steps == "-++" * (q - 1) + "-+":
            return asymmetric_right_word(blocks, q)
        if steps == "+" + "-++" * (q - 1) + "-":
            return asymmetric_left_word(blocks, q)
    raise AssertionError((blocks, steps))


def state_from_steps(blocks: int, steps: str) -> tuple[int, ...]:
    path = path_from_steps(blocks, steps)
    assert path is not None and len(path) == blocks
    return tuple(vertex + 1 for vertex in path)


def endpoint_drop(blocks: int) -> int:
    return 26 * blocks - 21


def reverse_distance_bound(blocks: int) -> int:
    """Upper bound for the all-minus path, target-rotation equivalent to -f_B."""
    if blocks in REVERSE_BASE_WORDS:
        return len(REVERSE_BASE_WORDS[blocks])
    if 10 <= blocks <= 27:
        return EXACT_T_10_27[blocks] - 1
    if blocks >= 28:
        if blocks % 2:
            return math.ceil(3 * blocks / 2)
        return 3 * blocks // 2 + 1
    raise ValueError(blocks)


def required_dominoes(blocks: int, steps: str) -> frozenset[int]:
    path = path_from_steps(blocks, steps)
    assert path is not None
    result: set[int] = set()
    for source, step in zip(path, steps):
        if step == "+":
            result.add((source + 1) % blocks)
        else:
            result.add(source)
            result.add((source - 1) % blocks)
    return frozenset(result)


def target_intervals(lengths: tuple[int, ...]) -> tuple[tuple[int, ...], ...]:
    start = 0
    intervals = []
    for length in lengths:
        intervals.append(tuple(range(start, start + length)))
        start += length
    return tuple(intervals)


def physical_state(blocks: int, steps: str, lengths: tuple[int, ...]) -> tuple[int, ...]:
    intervals = target_intervals(lengths)
    path = path_from_steps(blocks, steps)
    assert path is not None
    return tuple(value for vertex in path for value in intervals[vertex])


def adjacent(left: int, right: int, size: int) -> bool:
    return abs(left - right) in (1, size - 1)


def physical_runs(permutation: tuple[int, ...]) -> tuple[tuple[tuple[int, ...], int], ...]:
    size = len(permutation)
    result = []
    begin = 0
    while begin < size:
        end = begin
        while end + 1 < size and adjacent(permutation[end], permutation[end + 1], size):
            end += 1
        values = permutation[begin:end + 1]
        orientation = 0 if len(values) == 1 else (
            1 if (values[1] - values[0]) % size == 1 else -1
        )
        result.append((values, orientation))
        begin = end + 1
    return tuple(result)


def hard_links(permutation: tuple[int, ...]) -> int:
    size = len(permutation)
    result = 0
    decomposition = physical_runs(permutation)
    for (left, lo), (right, ro) in zip(decomposition, decomposition[1:]):
        if len(left) == 1 or len(right) == 1 or lo != ro:
            continue
        gap = (right[0] - left[-1]) % size
        if gap > size // 2:
            gap -= size
        result += abs(gap) == 3
    return result


def lift_word(blocks: int, steps: str, lengths: tuple[int, ...], word: tuple[int, ...]) -> tuple[int, ...]:
    atom_state = state_from_steps(blocks, steps)
    permutation = physical_state(blocks, steps, lengths)
    for length in word:
        physical_length = sum(lengths[abs(atom) - 1] for atom in atom_state[:length])
        permutation = tuple(reversed(permutation[:physical_length])) + permutation[physical_length:]
        atom_state = signed_flip(atom_state, length)
    assert cyclic_goal(atom_state)
    return permutation


def audit(max_classification_blocks: int, max_formula_blocks: int, physical_trials: int) -> dict[str, object]:
    classification_checks = 0
    for blocks in range(4, max_classification_blocks + 1):
        exact = brute_step_words(blocks)
        assert exact == classified_step_words(blocks)
        classification_checks += len(exact)

    formula_checks = 0
    minimum_margin = 10**9
    family_counts = {"all_plus": 0, "symmetric": 0, "asymmetric": 0, "reverse": 0}
    for blocks in range(4, max_formula_blocks + 1):
        for steps in classified_step_words(blocks):
            state = state_from_steps(blocks, steps)
            if steps == "-" * (blocks - 1):
                family_counts["reverse"] += 1
                distance = reverse_distance_bound(blocks)
                margin = endpoint_drop(blocks) - 14 * distance
                assert margin >= 0, (blocks, distance, margin)
                minimum_margin = min(minimum_margin, margin)
                if blocks in REVERSE_BASE_WORDS:
                    assert cyclic_goal(apply_word(state, REVERSE_BASE_WORDS[blocks]))
            else:
                word = explicit_word(blocks, steps)
                assert word is not None
                assert cyclic_goal(apply_word(state, word)), (blocks, steps, word)
                margin = endpoint_drop(blocks) - 14 * len(word)
                assert margin >= 0, (blocks, steps, len(word), margin)
                minimum_margin = min(minimum_margin, margin)
                if steps == "+" * (blocks - 1):
                    family_counts["all_plus"] += 1
                elif blocks % 3 == 0 and steps in {
                    "+" + "-++" * (blocks // 3 - 1) + "-",
                    "-++" * (blocks // 3 - 1) + "-+",
                }:
                    family_counts["asymmetric"] += 1
                else:
                    family_counts["symmetric"] += 1
            formula_checks += 1

    random.seed(20260826)
    physical_checks = 0
    for blocks in range(4, min(max_formula_blocks, 24) + 1):
        for steps in classified_step_words(blocks):
            word = explicit_word(blocks, steps)
            if word is None:
                continue
            required = required_dominoes(blocks, steps)
            for _ in range(physical_trials):
                lengths = tuple(2 if index in required else random.randint(2, 9) for index in range(blocks))
                start = physical_state(blocks, steps, lengths)
                assert len(physical_runs(start)) == blocks
                assert hard_links(start) == blocks - 1
                final = lift_word(blocks, steps, lengths, word)
                assert len(physical_runs(final)) == 1
                physical_checks += 1

    return {
        "status": "maximal hard-link all-block family proved",
        "theorem": "every all-block stack with H=B-1 has a complete issue-20-paying word",
        "classification": {
            "graph": "Hamilton paths in i->i+2 or i->i-1",
            "small_blocks_checked_through": max_classification_blocks,
            "checks": classification_checks,
        },
        "formula": {
            "blocks_checked_through": max_formula_blocks,
            "checks": formula_checks,
            "minimum_margin": minimum_margin,
            "family_counts": family_counts,
        },
        "reverse_family": {
            "direct_base_sizes": sorted(REVERSE_BASE_WORDS),
            "exact_table_sizes": [10, 27],
            "odd_exact_theorem": "T(B)=(3B+3)/2 for solved odd B; all odd B>=29 plus B=27",
            "even_upper_from": 28,
            "even_upper": "d(-f_B)<=3B/2+1",
        },
        "physical_lifts": {
            "trials_per_family_size": physical_trials,
            "checks": physical_checks,
        },
    }


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--max-classification-blocks", type=int, default=16)
    parser.add_argument("--max-formula-blocks", type=int, default=128)
    parser.add_argument("--physical-trials", type=int, default=8)
    parser.add_argument("--json-out", type=Path, default=Path("data/issue20_max_hard_chain.json"))
    args = parser.parse_args()
    report = audit(args.max_classification_blocks, args.max_formula_blocks, args.physical_trials)
    text = json.dumps(report, indent=2, sort_keys=True)
    print(text)
    args.json_out.parent.mkdir(parents=True, exist_ok=True)
    args.json_out.write_text(text + "\n", encoding="utf-8")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
