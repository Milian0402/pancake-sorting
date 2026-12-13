#!/usr/bin/env python3
"""Independently verify the one-observation one-return 9-9i policy.

This file imports neither the certificate builder, cyclic_cases, the persistent
mode constructor, nor the repository path verifier. It independently
implements target-neighbor expansion, canonicalization, symbolic reversal,
contraction, and potential accounting.
"""
from __future__ import annotations

import argparse
import json
from dataclasses import dataclass
from pathlib import Path
from typing import Any, Iterable, Sequence

A = 1799
B = 2395
C = 1100
SCALE = 64
RETURN_DEBT = 11
OBSERVATION_COST_MICRO = 8
OBSERVATION_ENDPOINT = 9

Token = tuple[int, int] | None
Edge = tuple[int, int]
Object = tuple[str, int, int]


@dataclass(frozen=True)
class Case:
    tokens: tuple[Token, ...]
    edges: frozenset[Edge]
    cycle: bool = False


def edge(left: int, right: int) -> Edge:
    if left == right:
        raise ValueError("target-cycle edges cannot be loops")
    return (left, right) if left < right else (right, left)


def token_ids(tokens: Sequence[Token]) -> list[int]:
    result: list[int] = []
    for token in tokens:
        if token is None:
            continue
        left, right = token
        result.append(left)
        if right != left:
            result.append(right)
    return result


def analyze(
    case: Case,
) -> tuple[dict[int, int], dict[int, int], dict[int, int], list[Edge]]:
    token_of: dict[int, int] = {}
    capacity: dict[int, int] = {}
    internals: list[Edge] = []
    for index, token in enumerate(case.tokens):
        if token is None:
            continue
        left, right = token
        if left == right:
            if left in token_of:
                raise ValueError("endpoint appears in multiple tokens")
            token_of[left] = index
            capacity[left] = 2
        else:
            for endpoint in (left, right):
                if endpoint in token_of:
                    raise ValueError("endpoint appears in multiple tokens")
                token_of[endpoint] = index
                capacity[endpoint] = 1
            internals.append(edge(left, right))
    used = {node: 0 for node in token_of}
    for left, right in case.edges:
        if left not in used or right not in used:
            raise ValueError("declared edge references an absent endpoint")
        used[left] += 1
        used[right] += 1
    if any(used[node] > capacity[node] for node in token_of):
        raise ValueError("target degree capacity exceeded")
    return token_of, capacity, used, internals


def graph_components(
    case: Case, extra: Edge | None = None
) -> tuple[list[set[int]], int]:
    token_of, _capacity, _used, internals = analyze(case)
    nodes = set(token_of)
    adjacency: dict[int, list[int]] = {node: [] for node in nodes}
    graph_edges = list(internals) + list(case.edges)
    if extra is not None:
        graph_edges.append(extra)
    for left, right in graph_edges:
        adjacency[left].append(right)
        adjacency[right].append(left)

    components: list[set[int]] = []
    cycles = 0
    seen: set[int] = set()
    for start in sorted(nodes):
        if start in seen:
            continue
        pending = [start]
        component: set[int] = set()
        while pending:
            node = pending.pop()
            if node in seen:
                continue
            seen.add(node)
            component.add(node)
            pending.extend(
                neighbor for neighbor in adjacency[node] if neighbor not in seen
            )
        component_edges = sum(len(adjacency[node]) for node in component) // 2
        cycles += component_edges - len(component) + 1
        components.append(component)
    return components, cycles


def canonical(case: Case) -> Case:
    mapping: dict[int, int] = {}
    next_id = 0
    tokens: list[Token] = []
    for token in case.tokens:
        if token is None:
            if not tokens or tokens[-1] is None:
                continue
            tokens.append(None)
            continue
        left, right = token
        if left not in mapping:
            mapping[left] = next_id
            next_id += 1
        if right not in mapping:
            mapping[right] = next_id
            next_id += 1
        tokens.append((mapping[left], mapping[right]))
    if case.cycle:
        tokens = [token for token in tokens if token is not None]
    normalized = frozenset(
        edge(mapping[left], mapping[right]) for left, right in case.edges
    )
    result = Case(tuple(tokens), normalized, case.cycle)
    analyze(result)
    if result.cycle:
        components, cycles = graph_components(result)
        if len(components) != 1 or cycles != 1:
            raise ValueError("invalid spanning target cycle")
    elif graph_components(result)[1]:
        raise ValueError("nonterminal case contains a target cycle")
    return result


def case_key(case: Case) -> tuple[Any, ...]:
    tokens = tuple((-1, -1) if token is None else token for token in case.tokens)
    return tokens, tuple(sorted(case.edges)), case.cycle


def expand_at(case: Case, endpoint: int) -> tuple[Case, ...]:
    token_of, capacity, used, _internals = analyze(case)
    if case.cycle or endpoint not in token_of or used[endpoint] >= capacity[endpoint]:
        raise ValueError("endpoint is not free")

    children: set[Case] = set()
    for other in sorted(token_of):
        if other == endpoint or used[other] >= capacity[other]:
            continue
        new_edge = edge(endpoint, other)
        if new_edge in case.edges:
            continue
        components, cycles = graph_components(case, new_edge)
        if cycles:
            if cycles != 1 or len(components) != 1:
                continue
            tokens = tuple(token for token in case.tokens if token is not None)
            children.add(canonical(Case(tokens, case.edges | {new_edge}, True)))
        else:
            children.add(canonical(Case(case.tokens, case.edges | {new_edge})))

    ids = token_ids(case.tokens)
    fresh, other = max(ids) + 1, max(ids) + 2
    for gap_index, token in enumerate(case.tokens):
        if token is not None:
            continue
        for shape in ((fresh, fresh), (fresh, other), (other, fresh)):
            tokens = (
                case.tokens[:gap_index]
                + (None, shape, None)
                + case.tokens[gap_index + 1 :]
            )
            children.add(
                canonical(Case(tokens, case.edges | {edge(endpoint, fresh)}))
            )
    return tuple(sorted(children, key=case_key))


def format_tokens(tokens: Sequence[Token]) -> str:
    return ";".join(
        "g" if token is None else f"{token[0]},{token[1]}" for token in tokens
    )


def format_edges(edges: Iterable[Edge]) -> str:
    return ",".join(f"{left}-{right}" for left, right in sorted(edges))


def case_matches_row(case: Case, row: dict[str, Any]) -> bool:
    return (
        format_tokens(case.tokens) == row.get("tokens")
        and format_edges(case.edges) == row.get("edges")
        and case.cycle is bool(row.get("cycle", False))
    )


def object_state(tokens: Sequence[Token]) -> tuple[Object, ...]:
    result: list[Object] = []
    gap_id = 0
    for token in tokens:
        if token is None:
            result.append(("g", gap_id, 0))
            gap_id += 1
        else:
            result.append(("t", token[0], token[1]))
    return tuple(result)


def reverse_object(obj: Object) -> Object:
    if obj[0] == "g":
        return ("g", obj[1], 1 - obj[2])
    return ("t", obj[2], obj[1])


def advance(
    state: Sequence[Object], cut: int, edges: frozenset[Edge]
) -> tuple[Object, ...]:
    if cut < 1 or cut > len(state):
        raise ValueError("symbolic cut outside state")
    sequence = [reverse_object(obj) for obj in reversed(state[:cut])]
    sequence.extend(state[cut:])
    result: list[Object] = []
    for obj in sequence:
        if obj[0] == "t" and result and result[-1][0] == "t":
            previous = result[-1]
            if edge(previous[2], obj[1]) in edges:
                result[-1] = ("t", previous[1], obj[2])
                continue
        result.append(obj)
    return tuple(result)


def potential(state: Sequence[Object]) -> int:
    return sum(
        A if obj[1] == obj[2] else B for obj in state if obj[0] == "t"
    )


def path_slack(case: Case, raw_path: Sequence[Any]) -> int:
    path = tuple(int(cut) for cut in raw_path)
    if not path:
        raise ValueError("escape path is empty")
    state = object_state(case.tokens)
    initial = potential(state)
    for cut in path:
        following = advance(state, cut, case.edges)
        if following == state:
            raise ValueError("certificate contains a symbolic no-op")
        state = following
    return initial - potential(state) - C * len(path)


BASE = Case(
    (
        (0, 1),
        None,
        (2, 2),
        None,
        (3, 4),
        None,
        (5, 5),
        (6, 7),
        None,
        (8, 8),
        None,
        (9, 10),
        None,
    ),
    frozenset({(0, 7), (1, 5), (2, 4), (5, 8), (6, 10)}),
)


def verify_certificate(path: Path) -> dict[str, Any]:
    certificate = json.loads(path.read_text(encoding="utf-8"))
    if certificate.get("schema") != "observed-one-return-9-9i-v2":
        raise ValueError("unexpected certificate schema")
    if certificate.get("weights") != {
        "singleton": A,
        "block": B,
        "flip": C,
    }:
        raise ValueError("certificate weights changed")
    if certificate.get("scale") != SCALE:
        raise ValueError("certificate scale changed")
    if certificate.get("return_debt") != RETURN_DEBT:
        raise ValueError("return debt changed")
    if certificate.get("observation_cost_micro") != OBSERVATION_COST_MICRO:
        raise ValueError("observation charge changed")
    if certificate.get("observation_endpoint") != OBSERVATION_ENDPOINT:
        raise ValueError("observation endpoint changed")
    if canonical(BASE) != BASE or not case_matches_row(BASE, certificate["base"]):
        raise ValueError("certificate base mode changed")

    children = expand_at(BASE, OBSERVATION_ENDPOINT)
    rows = certificate.get("children")
    if not isinstance(rows, list) or len(rows) != len(children):
        raise ValueError("observation is not completely covered")

    slacks: list[int] = []
    depths: list[int] = []
    signatures: set[tuple[Any, ...]] = set()
    for index, (case, row) in enumerate(zip(children, rows)):
        if not isinstance(row, dict):
            raise ValueError(f"child {index} is not an object")
        if row.get("index") != index or not case_matches_row(case, row):
            raise ValueError(f"child {index} changed")
        slack = path_slack(case, row.get("path", ()))
        if slack != row.get("slack") or slack < 92:
            raise ValueError(f"child {index} escape has slack {slack}")
        signature = (
            format_tokens(case.tokens),
            format_edges(case.edges),
            case.cycle,
        )
        if signature in signatures:
            raise ValueError("canonical observation produced duplicate children")
        signatures.add(signature)
        slacks.append(slack)
        depths.append(len(row["path"]))

    margins = [
        SCALE * slack - SCALE * RETURN_DEBT - OBSERVATION_COST_MICRO
        for slack in slacks
    ]
    summary = {
        "observed_child_count": len(children),
        "terminal_branch_count": len(children),
        "minimum_continuation_slack": min(slacks),
        "maximum_continuation_slack": max(slacks),
        "maximum_continuation_flips": max(depths),
        "maximum_observations": 1,
        "minimum_net_margin_micro": min(margins),
    }
    expected = {
        "observed_child_count": 20,
        "terminal_branch_count": 20,
        "minimum_continuation_slack": 92,
        "maximum_continuation_slack": 688,
        "maximum_continuation_flips": 8,
        "maximum_observations": 1,
        "minimum_net_margin_micro": 5176,
    }
    if summary != expected or certificate.get("summary") != expected:
        raise ValueError(f"certificate summary changed: {summary}")

    return {
        "verified": True,
        "observation_endpoint": OBSERVATION_ENDPOINT,
        "children": len(children),
        "terminal_branches": len(children),
        "minimum_continuation_slack": min(slacks),
        "maximum_continuation_flips": max(depths),
        "maximum_observations": 1,
        "minimum_net_margin_micro": min(margins),
    }


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument(
        "certificate",
        type=Path,
        nargs="?",
        default=Path("data/observed_one_return_9_9i_certificate.json"),
    )
    args = parser.parse_args()
    print(json.dumps(verify_certificate(args.certificate), indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
