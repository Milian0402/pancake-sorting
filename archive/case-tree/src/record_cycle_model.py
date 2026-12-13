"""Policy-edge model and exact difference-constraint primitives."""

from __future__ import annotations

import csv
from collections import defaultdict
from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path
from typing import Callable, Iterable, Optional, Sequence


@dataclass(frozen=True)
class PolicyEdge:
    index: int
    source: str
    target: str
    action: str
    d_singletons: int
    d_blocks: int
    flips: int

    def weight(self, singleton: Fraction | int, block: Fraction | int,
               flip_cost: Fraction | int) -> Fraction:
        return (
            Fraction(singleton) * self.d_singletons
            + Fraction(block) * self.d_blocks
            - Fraction(flip_cost) * self.flips
        )


@dataclass(frozen=True)
class CycleWitness:
    edges: tuple[PolicyEdge, ...]

    @property
    def d_singletons(self) -> int:
        return sum(edge.d_singletons for edge in self.edges)

    @property
    def d_blocks(self) -> int:
        return sum(edge.d_blocks for edge in self.edges)

    @property
    def flips(self) -> int:
        return sum(edge.flips for edge in self.edges)

    def states(self) -> list[str]:
        if not self.edges:
            return []
        return [edge.source for edge in self.edges] + [self.edges[-1].target]


WeightFn = Callable[[PolicyEdge], Fraction | int]


def fraction_text(value: Fraction | int) -> str:
    value = Fraction(value)
    if value.denominator == 1:
        return str(value.numerator)
    return f"{value.numerator}/{value.denominator}"


def classify_drop(drop: int, *, scale: int, singleton: int,
                  block: int) -> tuple[int, int]:
    """Recover the unique merge-count vector from a certificate drop."""
    if drop % scale:
        raise ValueError(f"drop {drop} is not divisible by scale {scale}")
    units = drop // scale
    candidates: dict[int, list[tuple[int, int]]] = defaultdict(list)
    candidates[0].append((0, 0))
    candidates[2 * singleton - block].append((2, -1))
    candidates[singleton].append((1, 0))
    candidates[block].append((0, 1))
    matches = candidates.get(units, [])
    if len(matches) != 1:
        raise ValueError(
            f"drop {units} does not identify one merge vector: "
            f"{matches or 'none'}"
        )
    return matches[0]


def parse_certificate(
    path: Path, *, singleton: int, block: int, flip_cost: int, scale: int
) -> tuple[set[str], list[PolicyEdge]]:
    states: set[str] = set()
    targets: set[str] = set()
    edges: list[PolicyEdge] = []
    with path.open(newline="") as handle:
        reader = csv.DictReader(handle, delimiter="\t")
        required = {"state", "action", "target", "drop", "cost"}
        if reader.fieldnames is None or not required.issubset(reader.fieldnames):
            raise ValueError(f"unexpected certificate header: {reader.fieldnames}")
        for line_number, row in enumerate(reader, 2):
            source = row["state"]
            states.add(source)
            action = row["action"]
            if action == "terminal":
                continue
            target = row["target"]
            if not target or target == "-":
                raise ValueError(f"line {line_number}: nonterminal row lacks a target")
            targets.add(target)
            flips = int(action.startswith("flip:"))
            if flips and int(row["cost"]) != flip_cost * scale:
                raise ValueError(
                    f"line {line_number}: flip cost differs from "
                    f"{flip_cost * scale}"
                )
            d_singletons, d_blocks = classify_drop(
                int(row["drop"]), scale=scale, singleton=singleton, block=block
            )
            if not flips and (d_singletons or d_blocks):
                raise ValueError(
                    f"line {line_number}: zero-flip action has a merge drop"
                )
            edges.append(
                PolicyEdge(
                    len(edges), source, target, action,
                    d_singletons, d_blocks, flips,
                )
            )
    missing = targets - states
    if missing:
        raise ValueError(f"targets missing from state table: {sorted(missing)}")
    return states, edges


def validate_cycle(edges: Sequence[PolicyEdge]) -> tuple[PolicyEdge, ...]:
    if not edges:
        raise AssertionError("empty cycle witness")
    for index, edge in enumerate(edges):
        if edge.target != edges[(index + 1) % len(edges)].source:
            raise AssertionError("witness is not a directed cycle")
    return tuple(edges)


def shortest_potential(
    vertices: Iterable[str], edges: Sequence[PolicyEdge], weight: WeightFn
) -> tuple[dict[str, Fraction], Optional[CycleWitness]]:
    """Bellman-Ford from a zero-cost super-source, with a cycle witness."""
    order = sorted(set(vertices))
    distance = {vertex: Fraction(0) for vertex in order}
    predecessor: dict[str, PolicyEdge] = {}
    updated: Optional[str] = None
    for _ in range(len(order)):
        updated = None
        for edge in edges:
            candidate = distance[edge.source] + Fraction(weight(edge))
            if candidate < distance[edge.target]:
                distance[edge.target] = candidate
                predecessor[edge.target] = edge
                updated = edge.target
        if updated is None:
            return distance, None

    assert updated is not None
    vertex = updated
    for _ in order:
        incoming = predecessor.get(vertex)
        if incoming is None:
            raise AssertionError("negative-cycle extraction lost a predecessor")
        vertex = incoming.source

    start = vertex
    backwards: list[PolicyEdge] = []
    while True:
        incoming = predecessor.get(vertex)
        if incoming is None:
            raise AssertionError("negative-cycle extraction reached super-source")
        backwards.append(incoming)
        vertex = incoming.source
        if vertex == start:
            break
        if len(backwards) > len(order) + 1:
            raise AssertionError("negative-cycle extraction did not close")
    cycle = validate_cycle(list(reversed(backwards)))
    if sum(Fraction(weight(edge)) for edge in cycle) >= 0:
        raise AssertionError("Bellman-Ford returned a nonnegative cycle")
    return distance, CycleWitness(cycle)


def reduced_weight(edge: PolicyEdge, potential: dict[str, Fraction],
                   weight: WeightFn) -> Fraction:
    return Fraction(weight(edge)) + potential[edge.source] - potential[edge.target]
