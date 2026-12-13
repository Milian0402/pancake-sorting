"""Recursion-safe SCC and diagnostic critical-cycle extraction."""

from __future__ import annotations

import sys
from collections import defaultdict, deque
from typing import Iterable, Optional, Sequence

from record_cycle_model import CycleWitness, PolicyEdge, validate_cycle


def strongly_connected_components(
    vertices: Iterable[str], edges: Sequence[PolicyEdge]
) -> list[tuple[str, ...]]:
    vertex_set = set(vertices)
    adjacency: dict[str, list[str]] = defaultdict(list)
    reverse: dict[str, list[str]] = defaultdict(list)
    for edge in edges:
        vertex_set.update((edge.source, edge.target))
        adjacency[edge.source].append(edge.target)
        reverse[edge.target].append(edge.source)
    for graph in (adjacency, reverse):
        for neighbours in graph.values():
            neighbours.sort()

    finished: list[str] = []
    seen: set[str] = set()
    for root in sorted(vertex_set):
        if root in seen:
            continue
        seen.add(root)
        stack: list[tuple[str, int]] = [(root, 0)]
        while stack:
            vertex, offset = stack[-1]
            neighbours = adjacency.get(vertex, [])
            if offset < len(neighbours):
                target = neighbours[offset]
                stack[-1] = (vertex, offset + 1)
                if target not in seen:
                    seen.add(target)
                    stack.append((target, 0))
                continue
            stack.pop()
            finished.append(vertex)

    components: list[tuple[str, ...]] = []
    assigned: set[str] = set()
    for root in reversed(finished):
        if root in assigned:
            continue
        assigned.add(root)
        component: list[str] = []
        stack = [root]
        while stack:
            vertex = stack.pop()
            component.append(vertex)
            for target in reversed(reverse.get(vertex, [])):
                if target not in assigned:
                    assigned.add(target)
                    stack.append(target)
        components.append(tuple(sorted(component)))
    components.sort()
    return components


def cyclic_components(
    vertices: Iterable[str], edges: Sequence[PolicyEdge]
) -> list[tuple[str, ...]]:
    self_loops = {edge.source for edge in edges if edge.source == edge.target}
    return [
        component
        for component in strongly_connected_components(vertices, edges)
        if len(component) > 1 or component[0] in self_loops
    ]


def find_directed_cycle(
    vertices: Iterable[str], edges: Sequence[PolicyEdge]
) -> Optional[CycleWitness]:
    ordered = sorted(edges, key=lambda item: (item.source, item.target, item.index))
    adjacency: dict[str, list[PolicyEdge]] = defaultdict(list)
    for edge in ordered:
        adjacency[edge.source].append(edge)
    for component in cyclic_components(vertices, ordered):
        members = set(component)
        internal = [
            edge for edge in ordered
            if edge.source in members and edge.target in members
        ]
        for first in internal:
            if first.source == first.target:
                return CycleWitness((first,))
            queue = deque([first.target])
            seen = {first.target}
            parent: dict[str, PolicyEdge] = {}
            while queue:
                vertex = queue.popleft()
                if vertex == first.source:
                    backwards: list[PolicyEdge] = []
                    cursor = vertex
                    while cursor != first.target:
                        incoming = parent[cursor]
                        backwards.append(incoming)
                        cursor = incoming.source
                    return CycleWitness(
                        validate_cycle([first, *reversed(backwards)])
                    )
                for edge in adjacency.get(vertex, []):
                    if edge.target in members and edge.target not in seen:
                        seen.add(edge.target)
                        parent[edge.target] = edge
                        queue.append(edge.target)
    return None


def enumerate_simple_cycles(
    vertices: Iterable[str], edges: Sequence[PolicyEdge], *, cap: int = 100_000
) -> tuple[list[CycleWitness], bool]:
    """Diagnostic enumeration only; no proof depends on its completeness."""
    order = sorted(set(vertices))
    sys.setrecursionlimit(max(sys.getrecursionlimit(), 2 * len(order) + 2_000))
    rank = {vertex: index for index, vertex in enumerate(order)}
    adjacency: dict[str, list[PolicyEdge]] = defaultdict(list)
    for edge in edges:
        adjacency[edge.source].append(edge)
    for available in adjacency.values():
        available.sort(key=lambda item: (rank[item.target], item.index))

    cycles: list[CycleWitness] = []
    truncated = False
    for start in order:
        start_rank = rank[start]
        visited = {start}
        path: list[PolicyEdge] = []

        def dfs(vertex: str) -> None:
            nonlocal truncated
            if truncated:
                return
            for edge in adjacency.get(vertex, []):
                target = edge.target
                if rank[target] < start_rank:
                    continue
                if target == start:
                    cycles.append(CycleWitness(validate_cycle([*path, edge])))
                    if len(cycles) >= cap:
                        truncated = True
                        return
                elif target not in visited:
                    visited.add(target)
                    path.append(edge)
                    dfs(target)
                    path.pop()
                    visited.remove(target)
                    if truncated:
                        return

        dfs(start)
        if truncated:
            break
    return cycles, truncated


def distinct_cycle_vectors(
    vertices: Iterable[str], edges: Sequence[PolicyEdge], *, cap: int = 100_000
) -> tuple[list[CycleWitness], bool]:
    cycles, truncated = enumerate_simple_cycles(vertices, edges, cap=cap)
    by_vector: dict[tuple[int, int, int], CycleWitness] = {}
    for cycle in cycles:
        key = (cycle.d_singletons, cycle.d_blocks, cycle.flips)
        by_vector.setdefault(key, cycle)
    return sorted(
        by_vector.values(),
        key=lambda cycle: (cycle.flips, cycle.d_singletons, cycle.d_blocks),
    ), truncated
