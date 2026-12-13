#!/usr/bin/env python3
"""Exhaustive finite check of the unrestricted no-splitting prefix game.

For even n, Hunter pairs (0,1), (2,3), ... . A block is a non-singleton
approx-class: within one maximal cyclic-adjacency run, all values whose partners
are also in that run. A legal prefix reversal may end only at a block boundary.

The target set is every Hamiltonian path of the target cycle, namely every
rotation of (0,1,...,n-1) and its reversal. Reverse BFS is directed: for a
candidate predecessor s=flip(t,k), the edge s->t is admitted only when k does
not split a block of s.

The checked inequality is

    d_ns(pi, terminal) <= nu(pi) - 2,
    2*nu(pi) = 3*S(pi) + 4*B(pi).

This is finite evidence, not an n-uniform proof.
"""
from __future__ import annotations

import argparse
import itertools
import math
from collections import Counter, deque
from dataclasses import dataclass

State = tuple[int, ...]


def target_adjacent(a: int, b: int, n: int) -> bool:
    return (a - b) % n in (1, n - 1)


def partner(value: int) -> int:
    return value ^ 1


@dataclass(frozen=True)
class Decomposition:
    singletons: int
    blocks: int
    forbidden_cuts: frozenset[int]

    @property
    def twice_nu(self) -> int:
        return 3 * self.singletons + 4 * self.blocks


def decompose(state: State) -> Decomposition:
    n = len(state)
    run_starts = [0]
    for i in range(1, n):
        if not target_adjacent(state[i - 1], state[i], n):
            run_starts.append(i)
    run_starts.append(n)

    singleton_count = 0
    block_count = 0
    forbidden: set[int] = set()

    for lo, hi in zip(run_starts, run_starts[1:]):
        run_values = set(state[lo:hi])
        marked_positions = [i for i in range(lo, hi) if partner(state[i]) in run_values]
        if not marked_positions:
            singleton_count += hi - lo
            continue

        first, last = marked_positions[0], marked_positions[-1]
        if marked_positions != list(range(first, last + 1)):
            raise AssertionError((state, lo, hi, marked_positions))
        if last == first:
            raise AssertionError("a partner-contained approx-class cannot have size one")

        singleton_count += (first - lo) + (hi - 1 - last)
        block_count += 1
        for cut in range(first + 1, last + 1):
            forbidden.add(cut)

    if singleton_count + 2 * block_count > n:
        raise AssertionError((state, singleton_count, block_count))
    return Decomposition(singleton_count, block_count, frozenset(forbidden))


def flip(state: State, cut: int) -> State:
    return tuple(reversed(state[:cut])) + state[cut:]


def terminals(n: int) -> tuple[State, ...]:
    base = tuple(range(n))
    out: set[State] = set()
    for shift in range(n):
        rotation = base[shift:] + base[:shift]
        out.add(rotation)
        out.add(tuple(reversed(rotation)))
    return tuple(sorted(out))


def exact_directed_distances(n: int) -> dict[State, int]:
    goals = terminals(n)
    distance: dict[State, int] = {goal: 0 for goal in goals}
    queue: deque[State] = deque(goals)

    while queue:
        target = queue.popleft()
        next_distance = distance[target] + 1
        for cut in range(2, n + 1):
            predecessor = flip(target, cut)
            if predecessor in distance:
                continue
            if cut in decompose(predecessor).forbidden_cuts:
                continue
            distance[predecessor] = next_distance
            queue.append(predecessor)
    return distance


def check_n(n: int) -> None:
    if n % 2:
        raise ValueError("n must be even")
    distance = exact_directed_distances(n)
    expected_states = math.factorial(n)
    if len(distance) != expected_states:
        missing = expected_states - len(distance)
        raise AssertionError(f"n={n}: {missing} states cannot reach a terminal without splitting")

    max_deficit2 = -10**9
    maximizers: list[State] = []
    slack_hist: Counter[int] = Counter()
    distance_hist: Counter[int] = Counter()
    nonterminal_tight = 0
    max_distance = max(distance.values())

    for state in itertools.permutations(range(n)):
        d = distance[state]
        dec = decompose(state)
        budget2 = dec.twice_nu - 4
        deficit2 = 2 * d - budget2
        slack2 = -deficit2
        slack_hist[slack2] += 1
        distance_hist[d] += 1
        if deficit2 > max_deficit2:
            max_deficit2 = deficit2
            maximizers = [state]
        elif deficit2 == max_deficit2 and len(maximizers) < 12:
            maximizers.append(state)
        if deficit2 == 0 and d > 0:
            nonterminal_tight += 1

    if max_deficit2 > 0:
        raise AssertionError(
            f"n={n}: potential inequality fails by {max_deficit2}/2; examples={maximizers}"
        )

    min_positive_slack2 = min((s for s in slack_hist if s > 0), default=None)
    print(
        f"n={n} states={len(distance)} terminals={len(terminals(n))} "
        f"max_distance={max_distance} max_deficit={max_deficit2}/2 "
        f"nonterminal_tight={nonterminal_tight} min_positive_slack={min_positive_slack2}/2"
    )
    print("  max-deficit examples:")
    for state in maximizers:
        dec = decompose(state)
        print(
            f"    {state} d={distance[state]} S={dec.singletons} B={dec.blocks} "
            f"2nu={dec.twice_nu}"
        )
    print("  distance histogram:", " ".join(f"{d}:{distance_hist[d]}" for d in sorted(distance_hist)))
    print("  slack/2 histogram:", " ".join(f"{s}/2:{slack_hist[s]}" for s in sorted(slack_hist)))


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--max-n", type=int, default=8)
    args = parser.parse_args()
    for n in range(2, args.max_n + 1, 2):
        check_n(n)
    print("PASS: d_ns(pi, terminal) <= nu(pi)-2 for every checked state")


if __name__ == "__main__":
    main()
