#!/usr/bin/env python3
"""Exact small-cell checks for the corrected Hunter potential.

This module contains three independent finite statements:

1. directed no-splitting distance to the one-run terminal set;
2. a constructive reduction when exactly one partner pair is free;
3. the complete signed-atom two-pair cell through three existing blocks.

All flips are prefix reversals. Existing Hunter block cores are never cut in
(1) and (2). In (3), each existing block is one signed atom, so every chunk
sequence is valid for arbitrary positive even physical block lengths.

These are finite/parametric lemmas, not an arbitrary-n sorting theorem.
"""
from __future__ import annotations

import argparse
from collections import deque
from dataclasses import dataclass
from functools import lru_cache
from itertools import combinations, permutations
from math import factorial
from pathlib import Path
from typing import Iterator

from hunter_potential import (
    State,
    flip,
    hunter_counts,
    nu2,
    partner,
    sim_run_ids,
    terminals,
)


@dataclass(frozen=True)
class Decomposition:
    singletons: int
    blocks: int
    forbidden_cuts: frozenset[int]
    free_positions: tuple[int, ...]


@lru_cache(maxsize=None)
def decompose(state: State) -> Decomposition:
    """Return Hunter counts plus the block-core cuts forbidden in `state`."""
    n = len(state)
    positions = [0] * n
    for index, value in enumerate(state):
        positions[value] = index
    run_ids = sim_run_ids(state)

    run_positions: dict[int, list[int]] = {}
    for index, run in enumerate(run_ids):
        run_positions.setdefault(run, []).append(index)

    forbidden: set[int] = set()
    free_positions: list[int] = []
    blocks = 0
    for run, members in run_positions.items():
        marked = [
            index
            for index in members
            if run_ids[positions[partner(state[index])]] == run
        ]
        if not marked:
            free_positions.extend(members)
            continue
        first, last = marked[0], marked[-1]
        if marked != list(range(first, last + 1)):
            raise AssertionError((state, run, marked))
        if first == last:
            raise AssertionError("a Hunter block core cannot have size one")
        blocks += 1
        free_positions.extend(range(members[0], first))
        free_positions.extend(range(last + 1, members[-1] + 1))
        forbidden.update(range(first + 1, last + 1))

    result = Decomposition(
        singletons=len(free_positions),
        blocks=blocks,
        forbidden_cuts=frozenset(forbidden),
        free_positions=tuple(sorted(free_positions)),
    )
    if (result.singletons, result.blocks) != hunter_counts(state):
        raise AssertionError((state, result, hunter_counts(state)))
    return result


def exact_no_split_distances(n: int) -> dict[State, int]:
    """Directed distance when a move may not cut a source block core."""
    if n <= 0 or n % 2:
        raise ValueError("n must be positive and even")
    distance = {state: 0 for state in terminals(n)}
    queue = deque(distance)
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
    if len(distance) != factorial(n):
        raise AssertionError(
            f"{factorial(n) - len(distance)} states cannot reach a terminal "
            "without splitting a Hunter block"
        )
    return distance


def no_split_summary(n: int) -> dict[str, int | None]:
    distance = exact_no_split_distances(n)
    deficits = {
        state: 2 * value - (nu2(state) - 4)
        for state, value in distance.items()
    }
    nonterminal = [
        deficit for state, deficit in deficits.items() if distance[state] > 0
    ]
    max_nonterminal = max(nonterminal) if nonterminal else None
    return {
        "n": n,
        "states": len(distance),
        "terminals": len(terminals(n)),
        "max_distance": max(distance.values()),
        "max_deficit2": max(deficits.values()),
        "max_nonterminal_deficit2": max_nonterminal,
        "frontier_states": (
            sum(
                distance[state] > 0 and deficit == max_nonterminal
                for state, deficit in deficits.items()
            )
            if max_nonterminal is not None
            else 0
        ),
    }


def reduce_one_free_pair(state: State) -> tuple[State, tuple[int, ...]]:
    """Eliminate the only free partner pair in at most two legal flips.

    The construction stops early when the first delivery flip joins the two
    formerly separate cyclic runs. This early-stop clause is load-bearing.
    """
    initial = decompose(state)
    if initial.singletons != 2:
        raise ValueError("the construction requires exactly one free pair")

    free_values = [state[index] for index in initial.free_positions]
    if len(free_values) != 2 or partner(free_values[0]) != free_values[1]:
        raise AssertionError((state, free_values))

    current = state
    cuts: list[int] = []

    current_dec = decompose(current)
    if 0 in current_dec.free_positions:
        endpoint = current[0]
    else:
        position = current_dec.free_positions[0]
        endpoint = current[position]
        cut = position + 1
        if cut in current_dec.forbidden_cuts:
            raise AssertionError((current, cut, current_dec))
        current = flip(current, cut)
        cuts.append(cut)
        if current[0] != endpoint:
            raise AssertionError("the selected endpoint was not delivered")

    # A delivery flip can itself fuse the two cyclic runs. Do not force a
    # second physical adjacency after the state has already become all-block.
    if decompose(current).singletons == 0:
        return current, tuple(cuts)

    mate_position = current.index(partner(endpoint))
    if mate_position <= 0:
        raise AssertionError((state, current, endpoint))
    cut = mate_position
    current_dec = decompose(current)
    if cut in current_dec.forbidden_cuts:
        raise AssertionError((current, cut, current_dec))
    current = flip(current, cut)
    cuts.append(cut)

    final = decompose(current)
    if final.singletons != 0:
        raise AssertionError((state, cuts, current, final))
    if final.blocks > initial.blocks + 1:
        raise AssertionError((state, cuts, initial, final))
    if len(cuts) > 2:
        raise AssertionError(cuts)
    return current, tuple(cuts)


def check_one_free_pair(n: int) -> dict[str, object]:
    histogram: dict[int, int] = {}
    checked = 0
    for state in permutations(range(n)):
        if hunter_counts(state)[0] != 2:
            continue
        _final, cuts = reduce_one_free_pair(state)
        histogram[len(cuts)] = histogram.get(len(cuts), 0) + 1
        checked += 1
    return {"n": n, "states": checked, "flip_histogram": histogram}


SignedAtom = tuple[str, int]
CellAtom = str | SignedAtom
CellState = tuple[CellAtom, ...]


def reverse_atom(atom: CellAtom) -> CellAtom:
    if isinstance(atom, tuple):
        return atom[0], -atom[1]
    return atom


def cell_flip(state: CellState, cut: int) -> CellState:
    return (
        tuple(reverse_atom(atom) for atom in reversed(state[:cut]))
        + state[cut:]
    )


def reverse_cell_word(state: CellState) -> CellState:
    return tuple(reverse_atom(atom) for atom in reversed(state))


def rotations(state: CellState) -> frozenset[CellState]:
    return frozenset(state[index:] + state[:index] for index in range(len(state)))


def cell_unit_orders(blocks: int) -> Iterator[tuple[str, ...]]:
    """All placements of Q and X in the target cycle, with A fixed first."""
    if blocks < 1:
        raise ValueError("a cell needs at least one existing block")
    block_names = ["A"] + [f"B{index}" for index in range(1, blocks)]
    unit_count = blocks + 2
    for position_q, position_x in combinations(range(1, unit_count), 2):
        order = ["A"]
        remaining_blocks = iter(block_names[1:])
        for position in range(1, unit_count):
            if position == position_q:
                order.append("Q")
            elif position == position_x:
                order.append("X")
            else:
                order.append(next(remaining_blocks))
        yield tuple(order)


def flatten_cell_order(order: tuple[str, ...]) -> CellState:
    result: list[CellAtom] = []
    for unit in order:
        if unit == "Q":
            result.extend(("q", "q'"))
        elif unit == "X":
            result.extend(("x", "x'"))
        else:
            result.append((unit, 1))
    return tuple(result)


def format_cell_atom(atom: CellAtom) -> str:
    if isinstance(atom, tuple):
        return f"{atom[0]}{'+' if atom[1] > 0 else '-'}"
    return atom


def format_cell_state(state: CellState) -> str:
    return ",".join(format_cell_atom(atom) for atom in state)


def parse_cell_state(text: str) -> CellState:
    atoms: list[CellAtom] = []
    for token in text.split(","):
        if token.endswith(("+", "-")):
            atoms.append((token[:-1], 1 if token[-1] == "+" else -1))
        else:
            atoms.append(token)
    return tuple(atoms)


def expand_cell_state(order: tuple[str, ...], state: CellState) -> State:
    """Expand signed block atoms to length two for Hunter-count validation."""
    values: dict[str, tuple[int, ...]] = {}
    next_value = 0
    for unit in order:
        if unit == "Q":
            values["q"] = (next_value,)
            values["q'"] = (next_value + 1,)
            next_value += 2
        elif unit == "X":
            values["x"] = (next_value,)
            values["x'"] = (next_value + 1,)
            next_value += 2
        else:
            values[unit] = (next_value, next_value + 1)
            next_value += 2

    expanded: list[int] = []
    for atom in state:
        if isinstance(atom, tuple):
            name, orientation = atom
            chunk = values[name]
            expanded.extend(chunk if orientation > 0 else reversed(chunk))
        else:
            expanded.extend(values[atom])
    return tuple(expanded)


def is_two_pair_cell_start(
    order: tuple[str, ...], state: CellState, block_count: int
) -> bool:
    """Return whether a state really has two free pairs and q Hunter blocks."""
    return hunter_counts(expand_cell_state(order, state)) == (4, block_count)


def exact_cell_distances(order: tuple[str, ...]) -> dict[CellState, int]:
    target = flatten_cell_order(order)
    goals = rotations(target) | rotations(reverse_cell_word(target))
    distance = {state: 0 for state in goals}
    queue = deque(sorted(goals, key=format_cell_state))
    while queue:
        state = queue.popleft()
        next_distance = distance[state] + 1
        for cut in range(1, len(state) + 1):
            successor = cell_flip(state, cut)
            if successor == state or successor in distance:
                continue
            distance[successor] = next_distance
            queue.append(successor)
    expected = factorial(len(target)) * (2 ** (len(order) - 2))
    if len(distance) != expected:
        raise AssertionError((order, len(distance), expected))
    return distance


def shortest_cell_path(
    state: CellState, distance: dict[CellState, int]
) -> tuple[int, ...]:
    cuts: list[int] = []
    while distance[state] > 0:
        for cut in range(1, len(state) + 1):
            successor = cell_flip(state, cut)
            if distance.get(successor) == distance[state] - 1:
                cuts.append(cut)
                state = successor
                break
        else:
            raise AssertionError("distance table has no descending edge")
    return tuple(cuts)


def two_pair_cell_rows(max_blocks: int = 3) -> list[dict[str, object]]:
    """Exact A-top two-pair cell table for 1..max_blocks signed blocks."""
    if not 1 <= max_blocks <= 3:
        raise ValueError("the retained exact cell audit is limited to 1..3 blocks")
    rows: list[dict[str, object]] = []
    for block_count in range(1, max_blocks + 1):
        for order_number, order in enumerate(
            cell_unit_orders(block_count), start=1
        ):
            distance = exact_cell_distances(order)
            valid_a_top = [
                state
                for state in distance
                if isinstance(state[0], tuple) and state[0][0] == "A"
                and is_two_pair_cell_start(order, state, block_count)
            ]
            worst = max(distance[state] for state in valid_a_top)
            witnesses = [
                state for state in valid_a_top if distance[state] == worst
            ]
            witness = min(witnesses, key=format_cell_state)
            cuts = shortest_cell_path(witness, distance)
            budget = 2 * block_count + 4
            if worst > 2 * block_count + 2 or worst > budget:
                raise AssertionError((order, worst, budget))
            rows.append(
                {
                    "blocks": block_count,
                    "order": order_number,
                    "target_units": "-".join(order),
                    "complete_states": len(distance),
                    "valid_a_top_states": len(valid_a_top),
                    "worst": worst,
                    "potential_budget": budget,
                    "slack": budget - worst,
                    "witness": format_cell_state(witness),
                    "cuts": ",".join(map(str, cuts)),
                }
            )
    return rows


NO_SPLIT_FIELDS = (
    "n",
    "states",
    "terminals",
    "max_distance",
    "max_deficit2",
    "max_nonterminal_deficit2",
    "frontier_states",
)

CELL_FIELDS = (
    "blocks",
    "order",
    "target_units",
    "complete_states",
    "valid_a_top_states",
    "worst",
    "potential_budget",
    "slack",
    "witness",
    "cuts",
)


def render_tsv(rows: list[dict[str, object]], fields: tuple[str, ...]) -> str:
    lines = ["\t".join(fields)]
    for row in rows:
        lines.append(
            "\t".join(
                "NA" if row[field] is None else str(row[field])
                for field in fields
            )
        )
    return "\n".join(lines) + "\n"


def render_no_split_tsv(rows: list[dict[str, object]]) -> str:
    return render_tsv(rows, NO_SPLIT_FIELDS)


def render_two_pair_cells_tsv(rows: list[dict[str, object]]) -> str:
    return render_tsv(rows, CELL_FIELDS)


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--max-n", type=int, default=8)
    parser.add_argument("--max-cell-blocks", type=int, default=3)
    parser.add_argument("--write-data-dir", type=Path)
    args = parser.parse_args()
    if args.max_n < 2 or args.max_n > 8 or args.max_n % 2:
        raise SystemExit("--max-n must be even and lie in [2,8]")

    no_split_rows = [
        no_split_summary(n) for n in range(2, args.max_n + 1, 2)
    ]
    one_pair_rows = [
        check_one_free_pair(n) for n in range(2, args.max_n + 1, 2)
    ]
    cell_rows = two_pair_cell_rows(args.max_cell_blocks)

    print("== directed no-splitting audit ==")
    for row in no_split_rows:
        print(row)
    print("== one-free-pair reduction ==")
    for row in one_pair_rows:
        print(row)
    print("== exact two-pair cells ==")
    for row in cell_rows:
        print(row)

    if args.write_data_dir is not None:
        args.write_data_dir.mkdir(parents=True, exist_ok=True)
        (args.write_data_dir / "hunter_nosplit_exact.tsv").write_text(
            render_no_split_tsv(no_split_rows), encoding="utf-8"
        )
        (args.write_data_dir / "hunter_two_pair_cells.tsv").write_text(
            render_two_pair_cells_tsv(cell_rows), encoding="utf-8"
        )


if __name__ == "__main__":
    main()
