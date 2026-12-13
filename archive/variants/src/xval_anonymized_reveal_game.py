#!/usr/bin/env python3
"""Concrete small-n coverage checker for endpoint-anonymized transitions.

The certificate verifier proves that a TSV exactly matches the symbolic action
rules. This script checks a different boundary: for a bounded reachable
frontier, every concrete stack and every compatible object segmentation must be
covered by at least one declared symbolic outcome, with no overstated potential
drop.

It is intentionally independent of ``model_check_reveal_policy``. In
particular it reconstructs witnesses by exhaustive compositions, performs the
physical prefix reversal itself, and recomputes the concrete run potential from
the resulting stack.
"""

from __future__ import annotations

import argparse
import itertools
import json
from collections import deque
from collections.abc import Iterable, Iterator, Sequence

import anonymized_reveal_game as ar
import reveal_game as rg
from cyclic_cases import (
    ANON,
    Case,
    Token,
    case_key,
    is_singleton_token,
    roots,
)


def cyclic_adjacent(left: int, right: int, n: int) -> bool:
    difference = (left - right) % n
    return difference == 1 or difference == n - 1


def compositions(total: int, minimums: Sequence[int]) -> Iterator[tuple[int, ...]]:
    remainder = total - sum(minimums)
    if remainder < 0:
        return

    def visit(index: int, left: int, prefix: list[int]) -> Iterator[tuple[int, ...]]:
        if index == len(minimums) - 1:
            yield tuple(prefix + [minimums[index] + left])
            return
        for extra in range(left + 1):
            yield from visit(
                index + 1,
                left - extra,
                prefix + [minimums[index] + extra],
            )

    yield from visit(0, remainder, [])


def minimum_lengths(tokens: Sequence[Token]) -> list[int]:
    return [
        0
        if token is None
        else 1
        if is_singleton_token(token)
        else 2
        for token in tokens
    ]


def witness_lengths(case: Case, stack: tuple[int, ...]) -> Iterator[tuple[int, ...]]:
    """Enumerate every concrete segmentation represented by ``case``."""
    n = len(stack)
    for lengths in compositions(n, minimum_lengths(case.tokens)):
        position = 0
        endpoint_values: dict[int, int] = {}
        nonempty: list[tuple[int, int]] = []
        valid = True

        for token, length in zip(case.tokens, lengths):
            if length:
                nonempty.append((position, length))
            if token is not None:
                segment = stack[position : position + length]
                singleton = is_singleton_token(token)
                if singleton and length != 1:
                    valid = False
                    break
                if not singleton and length < 2:
                    valid = False
                    break
                if any(
                    not cyclic_adjacent(left, right, n)
                    for left, right in zip(segment, segment[1:])
                ):
                    valid = False
                    break
                for endpoint, value in (
                    (token[0], segment[0]),
                    (token[1], segment[-1]),
                ):
                    if endpoint == ANON:
                        continue
                    previous = endpoint_values.setdefault(endpoint, value)
                    if previous != value:
                        valid = False
                        break
                if not valid:
                    break
            position += length

        if not valid:
            continue
        if len(endpoint_values) != len(set(endpoint_values.values())):
            continue
        if any(
            left not in endpoint_values
            or right not in endpoint_values
            or not cyclic_adjacent(
                endpoint_values[left], endpoint_values[right], n
            )
            for left, right in case.edges
        ):
            continue
        if any(
            cyclic_adjacent(
                stack[left_start + left_length - 1],
                stack[right_start],
                n,
            )
            for (left_start, left_length), (right_start, _right_length)
            in zip(nonempty, nonempty[1:])
        ):
            continue
        if case.cycle and any(token is None for token in case.tokens):
            continue
        yield lengths


def concrete_potential(
    stack: tuple[int, ...], weights: rg.Weights
) -> int:
    n = len(stack)
    run_lengths: list[int] = []
    current = 1
    for left, right in zip(stack, stack[1:]):
        if cyclic_adjacent(left, right, n):
            current += 1
        else:
            run_lengths.append(current)
            current = 1
    run_lengths.append(current)
    return sum(
        (
            weights.singleton
            if length == 1
            else weights.block
        )
        * weights.scale
        for length in run_lengths
    )


def flip_prefix(stack: tuple[int, ...], length: int) -> tuple[int, ...]:
    return tuple(reversed(stack[:length])) + stack[length:]


def outcome_covers(
    outcomes: Iterable[rg.Outcome],
    before: tuple[int, ...],
    after: tuple[int, ...],
    weights: rg.Weights,
) -> bool:
    actual_drop = (
        concrete_potential(before, weights)
        - concrete_potential(after, weights)
    )
    return any(
        actual_drop >= outcome.drop
        and any(witness_lengths(outcome.case, after))
        for outcome in outcomes
    )


def reachable_frontier(
    weights: rg.Weights,
    token_cap: int,
    depth: int,
    state_cap: int,
) -> list[Case]:
    queue = deque((root, 0) for root in roots())
    seen = {case_key(root): root for root in roots()}
    while queue and len(seen) < state_cap:
        case, level = queue.popleft()
        for action in ar.enumerate_actions(case, weights, token_cap):
            if level >= depth:
                continue
            for outcome in action.outcomes:
                key = case_key(outcome.case)
                if key in seen:
                    continue
                seen[key] = outcome.case
                queue.append((outcome.case, level + 1))
                if len(seen) >= state_cap:
                    break
            if len(seen) >= state_cap:
                break
    return list(seen.values())


def check(
    weights: rg.Weights,
    token_cap: int,
    depth: int,
    state_cap: int,
    max_n: int,
    n_slack: int,
    witness_cap: int,
) -> dict[str, int]:
    cases = reachable_frontier(weights, token_cap, depth, state_cap)
    witnesses = 0
    action_checks = 0
    cases_with_witnesses = 0

    for case_index, case in enumerate(cases):
        actions = ar.enumerate_actions(case, weights, token_cap)
        if not actions:
            continue
        minimum_n = sum(minimum_lengths(case.tokens))
        upper_n = min(max_n, minimum_n + n_slack)
        found_for_case = False
        for n in range(max(3, minimum_n), upper_n + 1):
            for stack in itertools.permutations(range(1, n + 1)):
                for lengths in witness_lengths(case, stack):
                    found_for_case = True
                    witnesses += 1
                    for action in actions:
                        after = stack
                        if action.kind == "flip":
                            physical_cut = sum(lengths[: action.argument])
                            after = flip_prefix(stack, physical_cut)
                        if not outcome_covers(
                            action.outcomes, stack, after, weights
                        ):
                            raise AssertionError(
                                "uncovered concrete transition: "
                                f"case={case_index} tokens={case.tokens} "
                                f"edges={sorted(case.edges)} n={n} "
                                f"stack={stack} lengths={lengths} "
                                f"action={action.label()}"
                            )
                        action_checks += 1
                    if witnesses >= witness_cap:
                        return {
                            "states": len(cases),
                            "cases_with_witnesses": (
                                cases_with_witnesses + int(found_for_case)
                            ),
                            "witnesses": witnesses,
                            "action_checks": action_checks,
                        }
        cases_with_witnesses += int(found_for_case)

    return {
        "states": len(cases),
        "cases_with_witnesses": cases_with_witnesses,
        "witnesses": witnesses,
        "action_checks": action_checks,
    }


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--singleton", type=int, default=5)
    parser.add_argument("--block", type=int, default=6)
    parser.add_argument("--flip-cost", type=int, default=3)
    parser.add_argument("--scale", type=int, default=64)
    parser.add_argument("--token-cap", type=int, default=4)
    parser.add_argument("--depth", type=int, default=3)
    parser.add_argument("--state-cap", type=int, default=500)
    parser.add_argument("--max-n", type=int, default=6)
    parser.add_argument("--n-slack", type=int, default=2)
    parser.add_argument("--witness-cap", type=int, default=100_000)
    args = parser.parse_args()

    weights = rg.Weights(
        args.singleton,
        args.block,
        args.flip_cost,
        args.scale,
    )
    weights.validate()
    report = check(
        weights,
        args.token_cap,
        args.depth,
        args.state_cap,
        args.max_n,
        args.n_slack,
        args.witness_cap,
    )
    print(json.dumps(report, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
