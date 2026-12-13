"""Exact fixed-policy ratio optimization and proof-object reporting."""

from __future__ import annotations

from collections import defaultdict, deque
from dataclasses import dataclass
from fractions import Fraction
from typing import Iterable, Optional, Sequence

from record_cycle_cycles import (
    cyclic_components,
    distinct_cycle_vectors,
    find_directed_cycle,
)
from record_cycle_model import (
    CycleWitness,
    PolicyEdge,
    fraction_text,
    reduced_weight,
    shortest_potential,
)


@dataclass(frozen=True)
class PolicyOptimum:
    singleton: Fraction
    block: Fraction
    potential: dict[str, Fraction]
    separating_cycles: tuple[CycleWitness, ...]

    @property
    def ratio(self) -> Fraction:
        return self.singleton


def solve_ratio_relaxation(
    constraints: Sequence[tuple[int, int, int]],
) -> Optional[tuple[Fraction, Fraction]]:
    """Minimize A with C=1, dS*A+dB*B>=f, and 0<=B<=2A."""
    all_constraints = [(1, 0, 0), (0, 1, 0), (2, -1, 0), *constraints]
    candidates: set[tuple[Fraction, Fraction]] = set()
    for index, (a1_i, b1_i, g1_i) in enumerate(all_constraints):
        for a2_i, b2_i, g2_i in all_constraints[index + 1:]:
            a1, b1, g1 = map(Fraction, (a1_i, b1_i, g1_i))
            a2, b2, g2 = map(Fraction, (a2_i, b2_i, g2_i))
            determinant = a1 * b2 - a2 * b1
            if determinant:
                candidates.add((
                    (g1 * b2 - g2 * b1) / determinant,
                    (a1 * g2 - a2 * g1) / determinant,
                ))
    feasible = [
        (a, b)
        for a, b in candidates
        if all(Fraction(ds) * a + Fraction(db) * b >= flips
               for ds, db, flips in all_constraints)
    ]
    return min(feasible, key=lambda pair: (pair[0], pair[1])) if feasible else None


def optimize_policy_ratio(
    vertices: set[str], edges: Sequence[PolicyEdge], *, max_cuts: int = 10_000
) -> Optional[PolicyOptimum]:
    """Exact cutting-plane optimization over every recurrent policy cycle."""
    constraints: list[tuple[int, int, int]] = []
    seen: set[tuple[int, int, int]] = set()
    witnesses: list[CycleWitness] = []
    for _ in range(max_cuts):
        candidate = solve_ratio_relaxation(constraints)
        if candidate is None:
            return None
        singleton, block = candidate
        potential, negative = shortest_potential(
            vertices, edges, lambda edge: edge.weight(singleton, block, 1)
        )
        if negative is None:
            return PolicyOptimum(
                singleton, block, potential, tuple(witnesses)
            )
        constraint = (
            negative.d_singletons, negative.d_blocks, negative.flips
        )
        if constraint in seen:
            raise AssertionError("separator returned an enforced cycle")
        seen.add(constraint)
        constraints.append(constraint)
        witnesses.append(negative)
    raise RuntimeError(f"ratio optimizer exceeded {max_cuts} cuts")


def zero_flip_ranking(
    vertices: Iterable[str], edges: Sequence[PolicyEdge]
) -> Optional[dict[str, int]]:
    vertex_set = set(vertices)
    adjacency: dict[str, list[str]] = defaultdict(list)
    indegree = {vertex: 0 for vertex in vertex_set}
    for edge in edges:
        if edge.flips:
            continue
        adjacency[edge.source].append(edge.target)
        indegree[edge.target] = indegree.get(edge.target, 0) + 1
        indegree.setdefault(edge.source, 0)
    for neighbours in adjacency.values():
        neighbours.sort()

    available = deque(sorted(v for v, degree in indegree.items() if degree == 0))
    order: list[str] = []
    while available:
        vertex = available.popleft()
        order.append(vertex)
        newly_free: list[str] = []
        for target in adjacency.get(vertex, []):
            indegree[target] -= 1
            if indegree[target] == 0:
                newly_free.append(target)
        if newly_free:
            available = deque(sorted([*available, *newly_free]))
    if len(order) != len(indegree):
        return None
    size = len(order)
    rank = {vertex: size - index for index, vertex in enumerate(order)}
    for edge in edges:
        if not edge.flips and rank[edge.source] <= rank[edge.target]:
            raise AssertionError("termination rank does not decrease")
    return rank


def shifted_credit(potential: dict[str, Fraction]) -> dict[str, Fraction]:
    minimum = min(potential.values(), default=Fraction(0))
    offset = -minimum if minimum < 0 else Fraction(0)
    return {state: value + offset for state, value in potential.items()}


def cycle_json(cycle: Optional[CycleWitness]) -> Optional[dict[str, object]]:
    if cycle is None:
        return None
    return {
        "states": cycle.states(),
        "edges": [edge.index for edge in cycle.edges],
        "d_singletons": cycle.d_singletons,
        "d_blocks": cycle.d_blocks,
        "flips": cycle.flips,
    }


def analyze_policy(
    vertices: set[str], edges: Sequence[PolicyEdge], *,
    singleton: int, block: int, flip_cost: int, max_cuts: int = 10_000,
) -> dict[str, object]:
    base_weight = lambda edge: edge.weight(singleton, block, flip_cost)
    base_potential, negative = shortest_potential(vertices, edges, base_weight)
    if negative is not None:
        return {"base_feasible": False, "negative_cycle": negative}

    base_tight = [
        edge for edge in edges
        if reduced_weight(edge, base_potential, base_weight) == 0
    ]
    rank = zero_flip_ranking(vertices, edges)
    zero_flip_cycle = None if rank is not None else find_directed_cycle(
        vertices, [edge for edge in edges if not edge.flips]
    )
    return {
        "base_feasible": True,
        "base_potential": base_potential,
        "base_tight": base_tight,
        "base_sccs": cyclic_components(vertices, base_tight),
        "termination_rank": rank,
        "zero_flip_cycle": zero_flip_cycle,
        "optimum": optimize_policy_ratio(vertices, edges, max_cuts=max_cuts),
    }


def report_json(
    vertices: set[str], edges: Sequence[PolicyEdge], analysis: dict[str, object],
    *, singleton: int, block: int, flip_cost: int,
) -> dict[str, object]:
    if not analysis["base_feasible"]:
        return {
            "states": len(vertices),
            "outcomes": len(edges),
            "base_weights": [singleton, block, flip_cost],
            "base_ratio": fraction_text(Fraction(singleton, flip_cost)),
            "base_feasible": False,
            "negative_cycle": cycle_json(analysis["negative_cycle"]),
        }

    rank: Optional[dict[str, int]] = analysis["termination_rank"]  # type: ignore[assignment]
    optimum: Optional[PolicyOptimum] = analysis["optimum"]  # type: ignore[assignment]
    optimum_report = None
    if optimum is not None:
        weight = lambda edge: edge.weight(optimum.singleton, optimum.block, 1)
        tight = [
            edge for edge in edges
            if reduced_weight(edge, optimum.potential, weight) == 0
        ]
        critical = []
        for component in cyclic_components(vertices, tight):
            members = set(component)
            component_edges = [
                edge for edge in tight
                if edge.source in members and edge.target in members
            ]
            vectors, truncated = distinct_cycle_vectors(
                component, component_edges
            )
            critical.append({
                "states": list(component),
                "size": len(component),
                "tight_edges": len(component_edges),
                "representative_cycle": cycle_json(
                    find_directed_cycle(component, component_edges)
                ),
                "cycle_vectors": [cycle_json(cycle) for cycle in vectors],
                "cycle_enumeration_truncated": truncated,
            })
        credit = shifted_credit(optimum.potential)
        optimum_report = {
            "singleton": fraction_text(optimum.singleton),
            "block": fraction_text(optimum.block),
            "flip_cost": "1",
            "ratio": fraction_text(optimum.ratio),
            "ratio_decimal": float(optimum.ratio),
            "beats_base": optimum.ratio < Fraction(singleton, flip_cost),
            "cuts": [cycle_json(cycle) for cycle in optimum.separating_cycles],
            "tight_edges": len(tight),
            "state_credit": {
                state: fraction_text(credit[state]) for state in sorted(credit)
            },
            "critical_sccs": critical,
        }

    return {
        "states": len(vertices),
        "outcomes": len(edges),
        "base_weights": [singleton, block, flip_cost],
        "base_ratio": fraction_text(Fraction(singleton, flip_cost)),
        "base_feasible": True,
        "base_tight_edges": len(analysis["base_tight"]),
        "base_zero_slack_sccs": [
            {"states": list(component), "size": len(component)}
            for component in analysis["base_sccs"]
        ],
        "termination": {
            "zero_flip_acyclic": rank is not None,
            "cycle": cycle_json(analysis["zero_flip_cycle"]),
            "rank": None if rank is None else {
                state: rank[state] for state in sorted(rank)
            },
        },
        "fixed_policy_optimum": optimum_report,
    }
