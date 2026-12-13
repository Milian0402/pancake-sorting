#!/usr/bin/env python3
"""Quotient exact Hunter-frontier states by matching-preserving dihedral maps.

The fixed partner matching is preserved by even target rotations and by the
reflections v -> 1-v+shift (mod n) for even shift. These n relabelings preserve
prefix cut depths, Hunter's potential, and distance to the one-run terminal set.

Input is the exact frontier dump produced by:

    ./exhaust_potential_gap 10 --dump-frontier /tmp/hunter_frontier_exact.tsv
    gzip -9n -c /tmp/hunter_frontier_exact.tsv > data/hunter_frontier_exact.tsv.gz

Output retains one canonical representative and a paying optimal macro for each
orbit. It is a finite classification aid, not an arbitrary-n coverage proof.
"""
from __future__ import annotations

import argparse
import csv
import gzip
from collections import Counter, defaultdict
from dataclasses import dataclass
from pathlib import Path

from hunter_potential import flip, nu2, partner, target_adjacent

State = tuple[int, ...]


@dataclass(frozen=True)
class FrontierRow:
    n: int
    state: State
    distance: int
    singletons: int
    blocks: int
    gap2: int
    macro_depth: int
    cuts: tuple[int, ...]


def relabelings(state: State) -> tuple[State, ...]:
    n = len(state)
    images: list[State] = []
    for shift in range(0, n, 2):
        images.append(tuple((value + shift) % n for value in state))
        images.append(tuple((1 - value + shift) % n for value in state))
    if len(set(images)) != n:
        raise AssertionError("matching-preserving dihedral action is not free")
    return tuple(images)


def canonical(state: State) -> State:
    return min(relabelings(state))


def read_rows(path: Path) -> list[FrontierRow]:
    rows: list[FrontierRow] = []
    if path.suffix == ".gz":
        context = gzip.open(path, "rt", newline="", encoding="utf-8")
    else:
        context = path.open("r", newline="", encoding="utf-8")
    with context as handle:
        for raw in csv.DictReader(handle, delimiter="\t"):
            rows.append(
                FrontierRow(
                    n=int(raw["n"]),
                    state=tuple(map(int, raw["state"].split(","))),
                    distance=int(raw["distance"]),
                    singletons=int(raw["S"]),
                    blocks=int(raw["B"]),
                    gap2=int(raw["gap2"]),
                    macro_depth=int(raw["macro_depth"]),
                    cuts=tuple(map(int, raw["cuts"].split(","))),
                )
            )
    return rows


def quotient(rows: list[FrontierRow]) -> list[dict[str, object]]:
    groups: dict[tuple[int, State], list[FrontierRow]] = defaultdict(list)
    for row in rows:
        if row.n != len(row.state):
            raise AssertionError(row)
        groups[(row.n, canonical(row.state))].append(row)

    output: list[dict[str, object]] = []
    orbit_number: Counter[int] = Counter()
    for (n, representative), members in sorted(groups.items()):
        orbit_number[n] += 1
        if len(members) != n:
            raise AssertionError((n, representative, len(members)))
        metrics = {
            (row.distance, row.singletons, row.blocks, row.gap2, row.macro_depth)
            for row in members
        }
        if len(metrics) != 1:
            raise AssertionError((representative, metrics))

        source = members[0]
        state = representative
        for cut in source.cuts:
            state = flip(state, cut)
        if nu2(representative) - nu2(state) < 2 * source.macro_depth:
            raise AssertionError((representative, source.cuts))

        output.append(
            {
                "n": n,
                "orbit": orbit_number[n],
                "orbit_size": len(members),
                "canonical_state": ",".join(map(str, representative)),
                "distance": source.distance,
                "S": source.singletons,
                "B": source.blocks,
                "gap2": source.gap2,
                "macro_depth": source.macro_depth,
                "cuts": ",".join(map(str, source.cuts)),
            }
        )
    return output


def validate_group() -> None:
    for n in range(2, 22, 2):
        for shift in range(0, n, 2):
            maps = (
                lambda value, shift=shift: (value + shift) % n,
                lambda value, shift=shift: (1 - value + shift) % n,
            )
            for mapping in maps:
                for value in range(n):
                    if mapping(partner(value)) != partner(mapping(value)):
                        raise AssertionError((n, shift, value, "partner"))
                for left in range(n):
                    for right in range(n):
                        if target_adjacent(left, right, n) != target_adjacent(
                            mapping(left), mapping(right), n
                        ):
                            raise AssertionError((n, shift, left, right, "adjacency"))


def write_rows(rows: list[dict[str, object]], path: Path) -> None:
    fields = [
        "n",
        "orbit",
        "orbit_size",
        "canonical_state",
        "distance",
        "S",
        "B",
        "gap2",
        "macro_depth",
        "cuts",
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


def summary(rows: list[dict[str, object]]) -> dict[int, dict[str, object]]:
    result: dict[int, dict[str, object]] = {}
    for n in sorted({int(row["n"]) for row in rows}):
        selected = [row for row in rows if int(row["n"]) == n]
        depths = Counter(int(row["macro_depth"]) for row in selected)
        result[n] = {
            "orbits": len(selected),
            "depths": dict(sorted(depths.items())),
        }
    return result


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("input", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()

    validate_group()
    result = quotient(read_rows(args.input))
    write_rows(result, args.output)
    for n, values in summary(result).items():
        depth_text = ",".join(f"{depth}:{count}" for depth, count in values["depths"].items())
        print(f"n={n} orbits={values['orbits']} macro_depths={depth_text}")


if __name__ == "__main__":
    main()
