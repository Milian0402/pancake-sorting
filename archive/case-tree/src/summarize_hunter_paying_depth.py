#!/usr/bin/env python3
"""Validate and quotient maximum-depth Hunter paying-macro witnesses.

Input is the raw maximum-depth dump produced by audit_hunter_paying_depth.c.
The fixed matching is preserved by the n even rotations/reflections used in
summarize_hunter_frontier.py. Output retains one canonical representative per
orbit and independently checks both the witness and the absence of a shorter
paying word.
"""
from __future__ import annotations

import argparse
import csv
from collections import Counter, defaultdict
from dataclasses import dataclass
from pathlib import Path

from hunter_potential import flip, hunter_counts, nu2

State = tuple[int, ...]


@dataclass(frozen=True)
class PayingRow:
    n: int
    state: State
    singletons: int
    blocks: int
    potential2: int
    macro_depth: int
    cuts: tuple[int, ...]
    final_potential2: int


def relabelings(state: State) -> tuple[State, ...]:
    n = len(state)
    images: list[State] = []
    for shift in range(0, n, 2):
        images.append(tuple((value + shift) % n for value in state))
        images.append(tuple((1 - value + shift) % n for value in state))
    if len(set(images)) != n:
        raise AssertionError("matching-preserving action is not free")
    return tuple(images)


def canonical(state: State) -> State:
    return min(relabelings(state))


def read_rows(path: Path) -> list[PayingRow]:
    rows: list[PayingRow] = []
    with path.open("r", newline="", encoding="utf-8") as handle:
        for raw in csv.DictReader(handle, delimiter="\t"):
            rows.append(
                PayingRow(
                    n=int(raw["n"]),
                    state=tuple(map(int, raw["state"].split(","))),
                    singletons=int(raw["S"]),
                    blocks=int(raw["B"]),
                    potential2=int(raw["nu2"]),
                    macro_depth=int(raw["macro_depth"]),
                    cuts=tuple(map(int, raw["cuts"].split(","))),
                    final_potential2=int(raw["final_nu2"]),
                )
            )
    return rows


def apply_cuts(state: State, cuts: tuple[int, ...]) -> State:
    for cut in cuts:
        state = flip(state, cut)
    return state


def has_paying_word(state: State, depth: int) -> bool:
    start_potential2 = nu2(state)

    def search(current: State, remaining: int, previous_cut: int) -> bool:
        if remaining == 0:
            return start_potential2 - nu2(current) >= 2 * depth
        for cut in range(2, len(state) + 1):
            if cut == previous_cut:
                continue
            if search(flip(current, cut), remaining - 1, cut):
                return True
        return False

    return search(state, depth, 0)


def validate_row(row: PayingRow, check_minimality: bool = True) -> State:
    if row.n != len(row.state):
        raise AssertionError(row)
    if len(row.cuts) != row.macro_depth:
        raise AssertionError(row)
    if hunter_counts(row.state) != (row.singletons, row.blocks):
        raise AssertionError(row)
    if nu2(row.state) != row.potential2:
        raise AssertionError(row)

    final = apply_cuts(row.state, row.cuts)
    if nu2(final) != row.final_potential2:
        raise AssertionError((row, final))
    if row.potential2 - row.final_potential2 < 2 * row.macro_depth:
        raise AssertionError((row, "nonpaying"))

    if check_minimality:
        for depth in range(1, row.macro_depth):
            if has_paying_word(row.state, depth):
                raise AssertionError((row.state, "shorter paying word", depth))
    return final


def quotient(
    rows: list[PayingRow],
    check_minimality: bool = True,
) -> list[dict[str, object]]:
    groups: dict[tuple[int, State], list[PayingRow]] = defaultdict(list)
    for row in rows:
        validate_row(row, check_minimality=check_minimality)
        groups[(row.n, canonical(row.state))].append(row)

    output: list[dict[str, object]] = []
    orbit_number: Counter[int] = Counter()
    for (n, representative), members in sorted(groups.items()):
        orbit_number[n] += 1
        if len(members) != n:
            raise AssertionError((n, representative, len(members)))
        if {member.state for member in members} != set(relabelings(representative)):
            raise AssertionError((n, representative, "incomplete orbit"))
        metrics = {
            (
                member.singletons,
                member.blocks,
                member.potential2,
                member.macro_depth,
            )
            for member in members
        }
        if len(metrics) != 1:
            raise AssertionError((representative, metrics))

        source = next(member for member in members if member.state == representative)
        final = apply_cuts(representative, source.cuts)
        output.append(
            {
                "n": n,
                "orbit": orbit_number[n],
                "orbit_size": len(members),
                "canonical_state": ",".join(map(str, representative)),
                "S": source.singletons,
                "B": source.blocks,
                "nu2": source.potential2,
                "macro_depth": source.macro_depth,
                "cuts": ",".join(map(str, source.cuts)),
                "final_state": ",".join(map(str, final)),
                "final_nu2": source.final_potential2,
                "drop2": source.potential2 - source.final_potential2,
            }
        )
    return output


def write_rows(rows: list[dict[str, object]], path: Path) -> None:
    fields = [
        "n",
        "orbit",
        "orbit_size",
        "canonical_state",
        "S",
        "B",
        "nu2",
        "macro_depth",
        "cuts",
        "final_state",
        "final_nu2",
        "drop2",
    ]
    with path.open("w", newline="", encoding="utf-8") as handle:
        writer = csv.DictWriter(
            handle,
            delimiter="\t",
            fieldnames=fields,
            lineterminator="\n",
        )
        writer.writeheader()
        writer.writerows(rows)


def summary(rows: list[dict[str, object]]) -> dict[int, dict[str, int]]:
    result: dict[int, dict[str, int]] = {}
    for n in sorted({int(row["n"]) for row in rows}):
        selected = [row for row in rows if int(row["n"]) == n]
        depths = {int(row["macro_depth"]) for row in selected}
        if len(depths) != 1:
            raise AssertionError((n, depths))
        result[n] = {
            "orbits": len(selected),
            "maximum_depth": depths.pop(),
        }
    return result


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("input", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument(
        "--skip-minimality",
        action="store_true",
        help="skip the independent search excluding shorter paying words",
    )
    args = parser.parse_args()

    result = quotient(
        read_rows(args.input),
        check_minimality=not args.skip_minimality,
    )
    write_rows(result, args.output)
    for n, values in summary(result).items():
        print(
            f"n={n} max_depth={values['maximum_depth']} "
            f"max_depth_orbits={values['orbits']}"
        )


if __name__ == "__main__":
    main()
