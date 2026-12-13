#!/usr/bin/env python3
"""Independent exact audit of the two headline split-recount witnesses.

The signed-strip witnesses are realized exactly as distinct integers, following
``src/split_recount_probe.py`` with two pancakes per A-block. Any prefix cut of
length at least two is legal, including cuts through a formed block.

For both states the target values 0,...,7 must become one contiguous monotone
run; the three inert spectators may appear in any order before or after that
run. Complete radius-4 balls prove that no path of length at most eight exists.
A radius-5 goal ball supplies a replayed path of length nine.

Thus block splitting does not reduce either headline r=2 witness below its
atomic distance 9. The local potential drop is 7, so even one Case-3 surplus
only raises the budget to 8. Route B does not discharge these boundaries.
"""
from __future__ import annotations

from collections import deque
from dataclasses import dataclass
from itertools import permutations
from typing import Iterable, Sequence

State = tuple[int, ...]


def flip(state: State, cut: int) -> State:
    assert 2 <= cut <= len(state)
    return tuple(reversed(state[:cut])) + state[cut:]


def goal_states(n_targets: int, spectators: State) -> tuple[State, ...]:
    increasing = tuple(range(n_targets))
    goals: set[State] = set()
    for run in (increasing, tuple(reversed(increasing))):
        for order in permutations(spectators):
            for split in range(len(spectators) + 1):
                goals.add(tuple(order[:split]) + run + tuple(order[split:]))
    return tuple(sorted(goals))


def ball(
    starts: Iterable[State], radius: int
) -> tuple[dict[State, int], dict[State, tuple[State, int] | None]]:
    distance: dict[State, int] = {}
    parent: dict[State, tuple[State, int] | None] = {}
    queue: deque[State] = deque()
    for state in starts:
        if state in distance:
            continue
        distance[state] = 0
        parent[state] = None
        queue.append(state)
    while queue:
        state = queue.popleft()
        depth = distance[state]
        if depth == radius:
            continue
        for cut in range(2, len(state) + 1):
            nxt = flip(state, cut)
            if nxt in distance:
                continue
            distance[nxt] = depth + 1
            parent[nxt] = (state, cut)
            queue.append(nxt)
    return distance, parent


def cuts_from_start(
    meet: State, parent: dict[State, tuple[State, int] | None]
) -> tuple[int, ...]:
    cuts: list[int] = []
    state = meet
    while parent[state] is not None:
        previous, cut = parent[state]  # type: ignore[misc]
        cuts.append(cut)
        state = previous
    cuts.reverse()
    return tuple(cuts)


def cuts_to_goal(
    meet: State, parent: dict[State, tuple[State, int] | None]
) -> tuple[int, ...]:
    cuts: list[int] = []
    state = meet
    while parent[state] is not None:
        closer, cut = parent[state]  # type: ignore[misc]
        cuts.append(cut)
        state = closer
    return tuple(cuts)


def replay(initial: State, cuts: Sequence[int]) -> State:
    state = initial
    for cut in cuts:
        state = flip(state, cut)
    return state


@dataclass(frozen=True)
class Result:
    distance: int
    cuts: tuple[int, ...]
    final: State
    forward_states: int
    backward_states_4: int
    backward_states_5: int


def exact_nine(initial: State, goals: tuple[State, ...]) -> Result:
    forward, forward_parent = ball((initial,), 4)
    backward4, _ = ball(goals, 4)
    short_meets = set(forward).intersection(backward4)
    if short_meets:
        best = min(forward[state] + backward4[state] for state in short_meets)
        raise AssertionError(f"found a path of length {best} <= 8")

    backward5, backward_parent5 = ball(goals, 5)
    meets = set(forward).intersection(backward5)
    if not meets:
        raise AssertionError("no path of length at most 9 found")
    meet = min(meets, key=lambda state: (forward[state] + backward5[state], state))
    distance = forward[meet] + backward5[meet]
    if distance != 9:
        raise AssertionError(f"expected exact distance 9, got {distance}")

    cuts = cuts_from_start(meet, forward_parent) + cuts_to_goal(meet, backward_parent5)
    final = replay(initial, cuts)
    if final not in goals or len(cuts) != 9:
        raise AssertionError("replayed certificate is invalid")
    return Result(
        distance=distance,
        cuts=cuts,
        final=final,
        forward_states=len(forward),
        backward_states_4=len(backward4),
        backward_states_5=len(backward5),
    )


def main() -> None:
    spectators = (100, 150, 200)
    goals = goal_states(8, spectators)

    # pair@bottom: A0+ s p s A1+ A2+ s q
    bottom = (4, 5, 100, 7, 150, 2, 3, 0, 1, 200, 6)
    # pair@top: A0- s A1+ A2+ s q s p
    top = (7, 6, 100, 4, 5, 2, 3, 150, 0, 200, 1)

    print("witness\tdistance\tcuts\tforward_r4\tgoal_r4\tgoal_r5")
    for name, state in (("pair@bottom", bottom), ("pair@top", top)):
        result = exact_nine(state, goals)
        print(
            f"{name}\t{result.distance}\t{','.join(map(str, result.cuts))}\t"
            f"{result.forward_states}\t{result.backward_states_4}\t"
            f"{result.backward_states_5}"
        )

    nu_drop = 7
    one_surplus_budget = nu_drop + 1
    assert 9 > one_surplus_budget
    print("PASS: both split-allowed distances are exactly 9")
    print("PASS: 9 > nu_drop + 1 = 8; one surplus unit does not discharge them")


if __name__ == "__main__":
    main()
