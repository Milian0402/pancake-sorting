#!/usr/bin/env python3
"""Exactly refute the fixed whole-gap one-return 9-9i escape.

The first persistent-return mode has no continuation with enough tracked
singleton/block slack to repay the 11-unit exact-return debt. The search uses
an exact quotient that forgets gap identities and orientations, which do not
affect token contractions when the end credit is zero.
"""
from __future__ import annotations

import argparse
import json
from collections import deque
from dataclasses import dataclass
from pathlib import Path
from typing import Any, Sequence

from audit_persistent_9_9i_modes import persistent_return_modes
from cyclic_cases import Case
from verify_gap_end_certificates import verify_path

SINGLETON_WEIGHT = 1799
BLOCK_WEIGHT = 2395
FLIP_COST = 1100
RETURN_DEBT = 11
BLOCKED_MODE = "core-g0-oldE-g0"
EXPECTED_TOKENS = (
    (0, 1), None, (2, 2), None, (3, 4), None, (5, 5), (6, 7),
    None, (8, 8), None, (9, 10), None,
)
EXPECTED_EDGES = frozenset({(0, 7), (1, 5), (2, 4), (5, 8), (6, 10)})
EXPECTED_STATE_COUNT = 327_155
EXPECTED_BEST_SLACK = -11
EXPECTED_BEST_PATH = (8, 12, 11, 6, 10, 4)

# Gap identity and orientation are intentionally erased. Neither enters the
# transition predicate or the zero-end-credit potential.
GAP = 0xFF
State = bytes


@dataclass(frozen=True, slots=True)
class SearchResult:
    states: int
    maximum_setup_flips: int
    best_slack: int
    best_path: tuple[int, ...]


def normalized_edge(left: int, right: int) -> tuple[int, int]:
    return (left, right) if left < right else (right, left)


def encode_token(left: int, right: int) -> int:
    if not (0 <= left < 16 and 0 <= right < 16):
        raise ValueError("one-return quotient needs endpoint ids below 16")
    return (left << 4) | right


def reverse_object(obj: int) -> int:
    return obj if obj == GAP else ((obj & 0x0F) << 4) | (obj >> 4)


def initial_state(case: Case) -> State:
    return bytes(
        GAP if token is None else encode_token(*token) for token in case.tokens
    )


def token_count(state: Sequence[int]) -> int:
    return sum(obj != GAP for obj in state)


def potential(state: Sequence[int]) -> int:
    return sum(
        SINGLETON_WEIGHT if (obj >> 4) == (obj & 0x0F) else BLOCK_WEIGHT
        for obj in state
        if obj != GAP
    )


def advance(
    state: State,
    cut: int,
    declared_edges: frozenset[tuple[int, int]],
) -> State:
    if cut < 1 or cut > len(state):
        raise ValueError(f"cut {cut} outside state of length {len(state)}")
    sequence = bytearray(reverse_object(obj) for obj in reversed(state[:cut]))
    sequence.extend(state[cut:])
    result = bytearray()
    for obj in sequence:
        if obj != GAP and result and result[-1] != GAP:
            boundary = normalized_edge(result[-1] & 0x0F, obj >> 4)
            if boundary in declared_edges:
                result[-1] = (result[-1] & 0xF0) | (obj & 0x0F)
                continue
        result.append(obj)
    return bytes(result)


def setup_bound(maximum_contractions: int) -> int:
    """Bound noncontracting flips in any hypothetical paying word.

    A normalized prefix reversal changes only its cut boundary, so it creates
    at most one declared contraction. Every contraction drops the tracked
    potential by at most BLOCK_WEIGHT. If a word has m contractions and s
    other flips, its slack is at most

        m*(BLOCK_WEIGHT-FLIP_COST) - s*FLIP_COST.

    Maximizing over m <= maximum_contractions gives the asserted bound on s.
    """
    numerator = (
        maximum_contractions * (BLOCK_WEIGHT - FLIP_COST) - RETURN_DEBT
    )
    return max(0, numerator // FLIP_COST)


def exact_search(case: Case) -> SearchResult:
    start = initial_state(case)
    initial_tokens = token_count(start)
    initial_potential = potential(start)
    maximum_contractions = len(case.edges)
    maximum_setup = setup_bound(maximum_contractions)
    if maximum_contractions != 5 or maximum_setup != 5:
        raise AssertionError("blocked-mode contraction bound changed")

    best_setup: dict[State, int] = {start: 0}
    parent: dict[State, tuple[State | None, int]] = {start: (None, 0)}
    queue: deque[State] = deque([start])
    best_slack = -10**18
    best_state = start

    while queue:
        state = queue.popleft()
        setup = best_setup[state]
        contractions = initial_tokens - token_count(state)
        flips = setup + contractions
        slack = initial_potential - potential(state) - FLIP_COST * flips
        if flips and slack > best_slack:
            best_slack = slack
            best_state = state

        for cut in range(1, len(state) + 1):
            following = advance(state, cut, case.edges)
            if following == state:
                continue
            contracted = token_count(following) < token_count(state)
            following_setup = setup + (0 if contracted else 1)
            if following_setup > maximum_setup:
                continue
            if following_setup >= best_setup.get(following, maximum_setup + 1):
                continue
            best_setup[following] = following_setup
            parent[following] = (state, cut)
            if contracted:
                queue.appendleft(following)
            else:
                queue.append(following)

    path: list[int] = []
    state = best_state
    while parent[state][0] is not None:
        previous, cut = parent[state]
        path.append(cut)
        assert previous is not None
        state = previous
    path.reverse()
    return SearchResult(
        states=len(best_setup),
        maximum_setup_flips=maximum_setup,
        best_slack=best_slack,
        best_path=tuple(path),
    )


def build_report() -> dict[str, Any]:
    modes = dict(persistent_return_modes())
    if set(modes) != {
        "core-g0-oldE-g0",
        "core-g1-oldE-g0",
        "core-g1-oldE-g1",
        "core-g2-oldE-g0",
        "core-g2-oldE-g1",
        "core-g2-oldE-g2",
        "core-g2-oldE-E",
        "core-g3-oldE-g0",
        "core-g3-oldE-g1",
        "core-g3-oldE-g2",
        "core-g3-oldE-g3",
        "core-g3-oldE-E",
    }:
        raise AssertionError("persistent one-return mode universe changed")
    case = modes[BLOCKED_MODE]
    if case.tokens != EXPECTED_TOKENS or case.edges != EXPECTED_EDGES:
        raise AssertionError("blocked one-return mode changed")

    result = exact_search(case)
    if (
        result.states,
        result.maximum_setup_flips,
        result.best_slack,
        result.best_path,
    ) != (
        EXPECTED_STATE_COUNT,
        5,
        EXPECTED_BEST_SLACK,
        EXPECTED_BEST_PATH,
    ):
        raise AssertionError(f"one-return refutation changed: {result}")

    replay = verify_path(
        case.tokens,
        case.edges,
        result.best_path,
        singleton_weight=SINGLETON_WEIGHT,
        block_weight=BLOCK_WEIGHT,
        end_credit=0,
        flip_cost=FLIP_COST,
    )
    if replay.slack != result.best_slack:
        raise AssertionError("witness replay and quotient search disagree")

    return {
        "schema": "persistent-9-9i-one-return-refutation-v1",
        "status": "fixed-whole-gap-one-return-route-refuted",
        "mode_count": len(modes),
        "blocked_mode": BLOCKED_MODE,
        "weights": {
            "singleton": SINGLETON_WEIGHT,
            "block": BLOCK_WEIGHT,
            "flip": FLIP_COST,
        },
        "incoming_return_debt": RETURN_DEBT,
        "required_continuation_slack": RETURN_DEBT,
        "maximum_declared_contractions": len(case.edges),
        "maximum_setup_flips_needing_search": result.maximum_setup_flips,
        "quotient_states_exhausted": result.states,
        "best_continuation_slack": result.best_slack,
        "best_path": list(result.best_path),
        "combined_margin": result.best_slack - RETURN_DEBT,
        "gap_quotient": (
            "Gap identity and orientation are erased. With end credit zero, "
            "the projection commutes with every object cut and preserves the "
            "tracked token potential, so a paying full-state word would project "
            "to a paying quotient word."
        ),
        "conclusion": (
            "The proposed fixed whole-gap continuation cannot close every exact "
            "fine 9-9i return after one traversal. A richer observation, a "
            "different action language, or the two-return history is necessary."
        ),
    }


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    report = build_report()
    rendered = json.dumps(report, indent=2, sort_keys=True) + "\n"
    print(rendered, end="")
    if args.output is not None:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(rendered, encoding="utf-8")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
