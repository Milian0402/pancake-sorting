#!/usr/bin/env python3
"""Independent verifier for the one-return fixed-word refutation.

This verifier does not import the search implementation. It regenerates the
blocked mode, saturates all zero-setup contractions at each setup level, and
checks the emitted witness with the repository's path verifier.
"""
from __future__ import annotations

import argparse
import json
from pathlib import Path
from typing import Any, Sequence

from audit_persistent_9_9i_modes import persistent_return_modes
from verify_gap_end_certificates import verify_path

A, B, C = 1799, 2395, 1100
DEBT = 11
MODE = "core-g0-oldE-g0"
GAP = -1
EXPECTED_STATES = 327_155
EXPECTED_BEST = -11
EXPECTED_PATH = (8, 12, 11, 6, 10, 4)

Object = tuple[int, int] | int
State = tuple[Object, ...]


def edge(a: int, b: int) -> tuple[int, int]:
    return (a, b) if a < b else (b, a)


def reverse(obj: Object) -> Object:
    if obj == GAP:
        return GAP
    assert isinstance(obj, tuple)
    return obj[1], obj[0]


def initial(tokens: Sequence[tuple[int, int] | None]) -> State:
    return tuple(GAP if token is None else token for token in tokens)


def count_tokens(state: State) -> int:
    return sum(obj != GAP for obj in state)


def potential(state: State) -> int:
    total = 0
    for obj in state:
        if obj == GAP:
            continue
        assert isinstance(obj, tuple)
        total += A if obj[0] == obj[1] else B
    return total


def step(state: State, cut: int, edges: frozenset[tuple[int, int]]) -> State:
    sequence = [reverse(obj) for obj in reversed(state[:cut])] + list(state[cut:])
    result: list[Object] = []
    for obj in sequence:
        if obj != GAP and result and result[-1] != GAP:
            left = result[-1]
            assert isinstance(left, tuple) and isinstance(obj, tuple)
            if edge(left[1], obj[0]) in edges:
                result[-1] = left[0], obj[1]
                continue
        result.append(obj)
    return tuple(result)


def independent_exhaustion(tokens, edges) -> tuple[int, int]:
    start = initial(tokens)
    initial_tokens = count_tokens(start)
    initial_potential = potential(start)
    seen_at_or_before: set[State] = set()
    layer: set[State] = {start}
    best = -10**18

    for setup in range(6):
        closure = set(layer)
        pending = list(layer)
        while pending:
            state = pending.pop()
            contractions = initial_tokens - count_tokens(state)
            flips = setup + contractions
            if flips:
                best = max(best, initial_potential - potential(state) - C * flips)
            for cut in range(1, len(state) + 1):
                following = step(state, cut, edges)
                if following == state or count_tokens(following) >= count_tokens(state):
                    continue
                if following not in closure:
                    closure.add(following)
                    pending.append(following)

        seen_at_or_before.update(closure)
        if setup == 5:
            break
        following_layer: set[State] = set()
        for state in closure:
            for cut in range(1, len(state) + 1):
                following = step(state, cut, edges)
                if following == state or count_tokens(following) < count_tokens(state):
                    continue
                if following not in seen_at_or_before:
                    following_layer.add(following)
        layer = following_layer

    return len(seen_at_or_before), best


def verify_report(path: Path) -> dict[str, Any]:
    report = json.loads(path.read_text(encoding="utf-8"))
    case = dict(persistent_return_modes())[MODE]
    states, best = independent_exhaustion(case.tokens, case.edges)
    if states != EXPECTED_STATES or best != EXPECTED_BEST:
        raise AssertionError(f"independent exhaustion changed: states={states}, best={best}")
    if report.get("blocked_mode") != MODE:
        raise AssertionError("report names the wrong blocked mode")
    if report.get("quotient_states_exhausted") != states:
        raise AssertionError("report state count disagrees")
    if report.get("best_continuation_slack") != best:
        raise AssertionError("report best slack disagrees")
    if tuple(report.get("best_path", ())) != EXPECTED_PATH:
        raise AssertionError("report witness path changed")
    replay = verify_path(
        case.tokens,
        case.edges,
        EXPECTED_PATH,
        singleton_weight=A,
        block_weight=B,
        end_credit=0,
        flip_cost=C,
    )
    if replay.slack != EXPECTED_BEST:
        raise AssertionError("best witness does not replay")
    if report.get("combined_margin") != EXPECTED_BEST - DEBT:
        raise AssertionError("combined one-return margin changed")
    return {
        "verified": True,
        "blocked_mode": MODE,
        "states": states,
        "best_continuation_slack": best,
        "combined_margin": best - DEBT,
    }


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("report", type=Path)
    args = parser.parse_args()
    print(json.dumps(verify_report(args.report), indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
