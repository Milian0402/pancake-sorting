#!/usr/bin/env python3
"""Verify the arbitrary-size simple-breakpoint all-block theorem for issue #20.

The theorem uses Labarre and Cibulka's exact prefix signed reversal distance
formula for simple signed permutations. The code independently checks the
breakpoint-graph identities, the issue-#20 payment inequality, and every small
signed state needed below the symbolic threshold.

Finite enumeration here is verification of bounded base cases only. The
arbitrary-size step is the algebra in ``simple_payment_bound``.
"""
from __future__ import annotations

import argparse
import itertools
import json
import math
from collections import deque
from dataclasses import asdict, dataclass
from pathlib import Path


@dataclass(frozen=True, slots=True)
class BaseCaseRow:
    blocks: int
    signed_states: int
    contracted_states: int
    simple_contracted_states: int
    maximum_cyclic_distance: int
    minimum_issue20_slack: int
    failures: int


def signed_prefix_flip(state: tuple[int, ...], length: int) -> tuple[int, ...]:
    if length < 1 or length > len(state):
        raise ValueError(length)
    return tuple(-value for value in reversed(state[:length])) + state[length:]


def expanded_signed_permutation(state: tuple[int, ...]) -> tuple[int, ...]:
    expanded = [0]
    for value in state:
        label = abs(value)
        if value > 0:
            expanded.extend((2 * label - 1, 2 * label))
        else:
            expanded.extend((2 * label, 2 * label - 1))
    expanded.append(2 * len(state) + 1)
    return tuple(expanded)


def breakpoint_cycle_lengths(state: tuple[int, ...]) -> tuple[int, ...]:
    """Return alternating-cycle lengths, counted in black edges."""
    size = len(state)
    expanded = expanded_signed_permutation(state)
    black: dict[int, int] = {}
    grey: dict[int, int] = {}
    for index in range(size + 1):
        left, right = expanded[2 * index], expanded[2 * index + 1]
        black[left] = right
        black[right] = left
        left, right = 2 * index, 2 * index + 1
        grey[left] = right
        grey[right] = left

    unseen = set(range(2 * size + 2))
    lengths: list[int] = []
    while unseen:
        start = min(unseen)
        current = start
        use_black = True
        black_edges = 0
        while True:
            unseen.discard(current)
            if use_black:
                current = black[current]
                black_edges += 1
            else:
                current = grey[current]
            use_black = not use_black
            if current == start and use_black:
                break
        lengths.append(black_edges)
    assert sum(lengths) == size + 1
    return tuple(sorted(lengths))


def is_simple(state: tuple[int, ...]) -> bool:
    return max(breakpoint_cycle_lengths(state)) <= 2


def simple_distance_upper_bound(state: tuple[int, ...]) -> int:
    """Labarre-Cibulka distance formula, weakened to a closed upper bound."""
    if not is_simple(state):
        raise ValueError("state is not simple")
    blocks = len(state)
    cycle_lengths = breakpoint_cycle_lengths(state)
    c1 = cycle_lengths.count(1)
    cycles = len(cycle_lengths)
    assert blocks + 1 == c1 + 2 * (cycles - c1)

    if state[0] == 1:
        # The black edge {0,1} is then a trivial alternating cycle.
        assert c1 >= 1
        formula_upper = blocks + 1 + cycles - 2 * c1
    else:
        # The exceptional t term is at most one, while the prefix correction is two.
        formula_upper = blocks + 1 + cycles - 2 * c1 - 1
    return formula_upper


def issue20_all_block_potential(blocks: int, hard_links: int) -> int:
    if blocks < 2 or not 0 <= hard_links <= blocks - 1:
        raise ValueError((blocks, hard_links))
    return 27 * blocks - 24 - hard_links


def issue20_terminal_budget(blocks: int, hard_links: int) -> int:
    return (issue20_all_block_potential(blocks, hard_links) + 2) // 14


def simple_payment_bound(blocks: int, hard_links: int) -> tuple[int, int]:
    """Return (simple sorting bound, issue-20 budget), asserting payment.

    This is the arbitrary-size theorem. H <= B-1 is the only property of the
    issue-20 hard-link count used here.
    """
    if blocks < 6:
        raise ValueError("symbolic threshold is B >= 6")
    distance_bound = math.ceil(3 * blocks / 2)
    budget = issue20_terminal_budget(blocks, hard_links)
    assert 14 * distance_bound <= 27 * blocks - 22 - hard_links
    assert distance_bound <= budget
    return distance_bound, budget


def target_join(left: int, right: int, blocks: int) -> bool:
    left_label = abs(left) - 1
    right_label = abs(right) - 1
    if left > 0 and right > 0:
        return right_label == (left_label + 1) % blocks
    if left < 0 and right < 0:
        return right_label == (left_label - 1) % blocks
    return False


def is_contracted(state: tuple[int, ...]) -> bool:
    blocks = len(state)
    return all(
        not target_join(left, right, blocks)
        for left, right in zip(state, state[1:])
    )


def domino_hard_links(state: tuple[int, ...]) -> int:
    """Issue-20 H for a physical realization by target-consecutive dominoes."""
    blocks = len(state)
    pancakes = 2 * blocks

    def endpoints(atom: int) -> tuple[int, int]:
        label = abs(atom) - 1
        return (2 * label, 2 * label + 1) if atom > 0 else (2 * label + 1, 2 * label)

    hard = 0
    for left, right in zip(state, state[1:]):
        if (left > 0) != (right > 0):
            continue
        gap = (endpoints(right)[0] - endpoints(left)[1]) % pancakes
        if gap > pancakes // 2:
            gap -= pancakes
        hard += abs(gap) == 3
    return hard


def cyclic_goals(blocks: int) -> tuple[tuple[int, ...], ...]:
    positive = tuple(range(1, blocks + 1))
    negative = tuple(-value for value in range(blocks, 0, -1))
    goals = set()
    for sequence in (positive, negative):
        for shift in range(blocks):
            goals.add(sequence[shift:] + sequence[:shift])
    return tuple(sorted(goals))


def signed_states(blocks: int):
    for order in itertools.permutations(range(1, blocks + 1)):
        for signs in range(1 << blocks):
            yield tuple(
                -order[index] if (signs >> index) & 1 else order[index]
                for index in range(blocks)
            )


def exact_cyclic_distances(blocks: int) -> dict[tuple[int, ...], int]:
    distance = {goal: 0 for goal in cyclic_goals(blocks)}
    queue = deque(distance)
    while queue:
        state = queue.popleft()
        next_distance = distance[state] + 1
        for length in range(1, blocks + 1):
            successor = signed_prefix_flip(state, length)
            if successor not in distance:
                distance[successor] = next_distance
                queue.append(successor)
    assert len(distance) == math.factorial(blocks) * (1 << blocks)
    return distance


def exact_identity_distances(blocks: int) -> dict[tuple[int, ...], int]:
    """Return exact prefix signed reversal distances to the signed identity."""
    identity = tuple(range(1, blocks + 1))
    distance = {identity: 0}
    queue = deque(distance)
    while queue:
        state = queue.popleft()
        next_distance = distance[state] + 1
        for length in range(1, blocks + 1):
            successor = signed_prefix_flip(state, length)
            if successor not in distance:
                distance[successor] = next_distance
                queue.append(successor)
    assert len(distance) == math.factorial(blocks) * (1 << blocks)
    return distance


def verify_base_cases(max_blocks: int = 5) -> list[BaseCaseRow]:
    rows: list[BaseCaseRow] = []
    for blocks in range(2, max_blocks + 1):
        distances = exact_cyclic_distances(blocks)
        contracted_count = simple_count = failures = 0
        maximum_distance = 0
        minimum_slack = 10**9
        for state, distance in distances.items():
            if not is_contracted(state):
                continue
            contracted_count += 1
            simple_count += is_simple(state)
            hard = domino_hard_links(state)
            budget = issue20_terminal_budget(blocks, hard)
            slack = budget - distance
            failures += slack < 0
            maximum_distance = max(maximum_distance, distance)
            minimum_slack = min(minimum_slack, slack)
        assert failures == 0
        rows.append(
            BaseCaseRow(
                blocks=blocks,
                signed_states=len(distances),
                contracted_states=contracted_count,
                simple_contracted_states=simple_count,
                maximum_cyclic_distance=maximum_distance,
                minimum_issue20_slack=minimum_slack,
                failures=failures,
            )
        )
    return rows


def verify_simple_formula(max_blocks: int = 6) -> dict[str, int]:
    checked = simple = contracted_simple = exact_distance_checks = 0
    for blocks in range(2, max_blocks + 1):
        distances = exact_identity_distances(blocks)
        for state, exact_distance in distances.items():
            checked += 1
            if not is_simple(state):
                continue
            simple += 1
            upper = simple_distance_upper_bound(state)
            # Theorem 3's omitted t term is zero or one.  Our weakened formula
            # chooses one when the first atom is not +1, so exact distance is
            # either the bound or one below it.
            assert upper - exact_distance in (0, 1)
            if state[0] == 1:
                assert upper == exact_distance
            exact_distance_checks += 1
            assert upper <= math.ceil(3 * blocks / 2)
            if is_contracted(state):
                contracted_simple += 1
    return {
        "signed_states": checked,
        "simple_states": simple,
        "contracted_simple_states": contracted_simple,
        "exact_distance_checks": exact_distance_checks,
    }


def audit(max_formula_blocks: int, max_symbolic_blocks: int) -> dict[str, object]:
    formula = verify_simple_formula(max_formula_blocks)
    base_cases = verify_base_cases(5)
    algebra_checks = 0
    for blocks in range(6, max_symbolic_blocks + 1):
        for hard in range(blocks):
            simple_payment_bound(blocks, hard)
            algebra_checks += 1
    return {
        "status": "simple all-block contraction proved; non-simple contraction remains",
        "simple_definition": "every breakpoint cycle has length at most two",
        "distance_bound": "psrd <= ceil(3B/2)",
        "payment": "14*ceil(3B/2) <= 27B-22-H for B>=6 and H<=B-1",
        "symbolic_threshold": 6,
        "formula_audit": formula,
        "base_cases": [asdict(row) for row in base_cases],
        "algebra_checks": algebra_checks,
    }


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--max-formula-blocks", type=int, default=6)
    parser.add_argument("--max-symbolic-blocks", type=int, default=512)
    parser.add_argument(
        "--json-out",
        type=Path,
        default=Path("data/issue20_breakpoint_simple.json"),
    )
    args = parser.parse_args()
    report = audit(args.max_formula_blocks, args.max_symbolic_blocks)
    text = json.dumps(report, indent=2, sort_keys=True)
    print(text)
    args.json_out.parent.mkdir(parents=True, exist_ok=True)
    args.json_out.write_text(text + "\n", encoding="utf-8")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
