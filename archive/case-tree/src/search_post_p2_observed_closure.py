#!/usr/bin/env python3
"""Search one-observation committed-bond continuations for deficient exits.

This is a discovery tool.  It fixes two limitations of the fixed-word search:
anonymous block ends remain anonymous, and one target-neighbor observation may
refine a gap before the continuation runs.  A policy is retained only when
every canonical observation child has a paying fixed continuation.
"""
from __future__ import annotations

import argparse
import heapq
import json
import time
from dataclasses import dataclass
from pathlib import Path
from typing import Any, Sequence

from search_post_p2_exact_closure import (
    A,
    B,
    C,
    State,
    build_groups,
    objects,
)

Token = tuple[int, int] | None
Edge = tuple[int, int]
Object = tuple[str, int, int]
Problem = tuple[tuple[Object, ...], frozenset[Edge]]


@dataclass(frozen=True, slots=True)
class Case:
    tokens: tuple[Token, ...]
    edges: frozenset[Edge]
    cycle: bool = False


class InfeasibleCase(ValueError):
    """The symbolic constraints cannot embed in one target cycle."""


def edge(left: int, right: int) -> Edge:
    if left == right:
        raise ValueError("target edges cannot be loops")
    return (left, right) if left < right else (right, left)


def case_key(case: Case) -> tuple[Any, ...]:
    return (
        tuple((-1, -1) if token is None else token for token in case.tokens),
        tuple(sorted(case.edges)),
        case.cycle,
    )


def case_row(case: Case) -> dict[str, Any]:
    return {
        "tokens": [None if token is None else list(token) for token in case.tokens],
        "edges": [list(item) for item in sorted(case.edges)],
        "cycle": case.cycle,
    }


def token_ids(tokens: Sequence[Token]) -> list[int]:
    ids: list[int] = []
    for token in tokens:
        if token is None:
            continue
        left, right = token
        ids.append(left)
        if right != left:
            ids.append(right)
    return ids


def analyze(case: Case) -> tuple[dict[int, int], dict[int, int], dict[int, int]]:
    token_of: dict[int, int] = {}
    capacity: dict[int, int] = {}
    for index, token in enumerate(case.tokens):
        if token is None:
            continue
        left, right = token
        for endpoint in {left, right}:
            if endpoint in token_of:
                raise ValueError("endpoint occurs in multiple tokens")
            token_of[endpoint] = index
            capacity[endpoint] = 2 if left == right else 1
    used = {endpoint: 0 for endpoint in token_of}
    for left, right in case.edges:
        if left not in used or right not in used:
            raise ValueError("declared edge references an absent endpoint")
        used[left] += 1
        used[right] += 1
    if any(used[node] > capacity[node] for node in used):
        raise ValueError("target degree capacity exceeded")
    return token_of, capacity, used


def graph_components(case: Case, extra: Edge | None = None) -> tuple[int, int]:
    token_of, _capacity, _used = analyze(case)
    adjacency: dict[int, list[int]] = {node: [] for node in token_of}
    graph_edges: list[Edge] = []
    for token in case.tokens:
        if token is not None and token[0] != token[1]:
            graph_edges.append(edge(*token))
    graph_edges.extend(case.edges)
    if extra is not None:
        graph_edges.append(extra)
    for left, right in graph_edges:
        adjacency[left].append(right)
        adjacency[right].append(left)

    seen: set[int] = set()
    components = cycles = 0
    for start in sorted(adjacency):
        if start in seen:
            continue
        components += 1
        pending = [start]
        nodes: set[int] = set()
        while pending:
            node = pending.pop()
            if node in seen:
                continue
            seen.add(node)
            nodes.add(node)
            pending.extend(neighbor for neighbor in adjacency[node] if neighbor not in seen)
        component_edges = sum(len(adjacency[node]) for node in nodes) // 2
        cycles += component_edges - len(nodes) + 1
    return components, cycles


def canonical(case: Case) -> Case:
    mapping: dict[int, int] = {}
    following = 0
    tokens: list[Token] = []
    for token in case.tokens:
        if token is None:
            if not tokens or tokens[-1] is not None:
                tokens.append(None)
            continue
        left, right = token
        if left not in mapping:
            mapping[left] = following
            following += 1
        if right not in mapping:
            mapping[right] = following
            following += 1
        tokens.append((mapping[left], mapping[right]))
    if case.cycle:
        tokens = [token for token in tokens if token is not None]
    result = Case(
        tuple(tokens),
        frozenset(edge(mapping[left], mapping[right]) for left, right in case.edges),
        case.cycle,
    )
    analyze(result)
    components, cycles = graph_components(result)
    if result.cycle:
        if components != 1 or cycles != 1:
            raise ValueError("cycle observation did not span the tracked graph")
    elif cycles:
        raise InfeasibleCase("nonterminal case contains a proper target cycle")
    return result


def state_to_case(state: State) -> Case:
    """Translate a normalized archive state without inventing named ends."""
    named_ids: dict[str, int] = {}
    next_id = 0

    def named_id(name: str) -> int:
        nonlocal next_id
        if name not in named_ids:
            named_ids[name] = next_id
            next_id += 1
        return named_ids[name]

    raw: list[tuple[str | None, str | None, bool] | None] = []
    for item in state:
        if item == "_":
            raw.append(None)
            continue
        block = "~" in item
        left_name = item[0] if item and item[0].isupper() else None
        right_name = item[-1] if item and item[-1].isupper() else None
        raw.append((left_name, right_name, block))

    tokens: list[Token] = []
    endpoint_names: dict[str, int] = {}
    token_name_pairs: list[tuple[str | None, str | None] | None] = []
    for item in raw:
        if item is None:
            tokens.append(None)
            token_name_pairs.append(None)
            continue
        left_name, right_name, block = item
        if not block:
            if left_name is None or left_name != right_name:
                raise ValueError("malformed singleton object")
            identifier = named_id(left_name)
            tokens.append((identifier, identifier))
            endpoint_names[left_name] = identifier
            token_name_pairs.append((left_name, right_name))
            continue
        left = named_id(left_name) if left_name is not None else next_id
        if left_name is None:
            next_id += 1
        right = named_id(right_name) if right_name is not None else next_id
        if right_name is None:
            next_id += 1
        if right == left:
            right = next_id
            next_id += 1
        tokens.append((left, right))
        if left_name is not None:
            endpoint_names[left_name] = left
        if right_name is not None:
            endpoint_names[right_name] = right
        token_name_pairs.append((left_name, right_name))

    declared: set[Edge] = set()
    names = sorted(endpoint_names)
    token_of_name: dict[str, int] = {}
    for index, pair in enumerate(token_name_pairs):
        if pair is None:
            continue
        for name in pair:
            if name is not None:
                token_of_name[name] = index
    for left_name in names:
        right_name = chr(ord(left_name) + 1)
        if right_name not in endpoint_names:
            continue
        if token_of_name[left_name] == token_of_name[right_name]:
            continue
        declared.add(edge(endpoint_names[left_name], endpoint_names[right_name]))
    return canonical(Case(tuple(tokens), frozenset(declared)))


def free_endpoints(case: Case) -> tuple[int, ...]:
    token_of, capacity, used = analyze(case)
    return tuple(node for node in sorted(token_of) if used[node] < capacity[node])


def expand_at(case: Case, endpoint: int) -> tuple[Case, ...]:
    token_of, capacity, used = analyze(case)
    if endpoint not in token_of or used[endpoint] >= capacity[endpoint]:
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
            if cycles != 1 or components != 1:
                continue
            tokens = tuple(token for token in case.tokens if token is not None)
            children.add(canonical(Case(tokens, case.edges | {new_edge}, True)))
        else:
            children.add(canonical(Case(case.tokens, case.edges | {new_edge})))

    ids = token_ids(case.tokens)
    fresh = max(ids, default=-1) + 1
    other = fresh + 1
    for gap_index, token in enumerate(case.tokens):
        if token is not None:
            continue
        for shape in ((fresh, fresh), (fresh, other), (other, fresh)):
            tokens = (
                case.tokens[:gap_index]
                + (None, shape, None)
                + case.tokens[gap_index + 1 :]
            )
            children.add(canonical(Case(tokens, case.edges | {edge(endpoint, fresh)})))
    return tuple(sorted(children, key=case_key))


def object_state(tokens: Sequence[Token]) -> tuple[Object, ...]:
    result: list[Object] = []
    for token in tokens:
        if token is None:
            # This search uses no end credit, so gap identity and orientation
            # cannot affect a contraction or the accounting.  Quotienting all
            # gaps to one inert symbol removes a large, exact symmetry.  A
            # retained cut word is still replayed positionally from the full
            # Case, where every gap may contain an arbitrary segment.
            result.append(("g", 0, 0))
        else:
            result.append(("t", token[0], token[1]))
    return tuple(result)


def reverse_object(item: Object) -> Object:
    if item[0] == "g":
        return item
    return ("t", item[2], item[1])


def commit_adjacent(state: Sequence[Object], edges: frozenset[Edge]) -> Problem:
    result: list[Object] = []
    remaining_edges = set(edges)
    for item in state:
        if item[0] == "t" and result and result[-1][0] == "t":
            previous = result[-1]
            joining = edge(previous[2], item[1])
            if joining in remaining_edges:
                result[-1] = ("t", previous[1], item[2])
                remaining_edges.remove(joining)
                continue
        result.append(item)
    return tuple(result), frozenset(remaining_edges)


def canonical_problem(state: Sequence[Object], edges: frozenset[Edge]) -> Problem:
    """Forget endpoint names and target edges already internal to a run."""
    exposed = {
        endpoint
        for item in state
        if item[0] == "t"
        for endpoint in {item[1], item[2]}
    }
    active: set[Edge] = set()
    for left, right in edges:
        left_exposed = left in exposed
        right_exposed = right in exposed
        if left_exposed != right_exposed:
            raise AssertionError("a contraction hid only one end of a target edge")
        if left_exposed:
            active.add(edge(left, right))

    mapping: dict[int, int] = {}
    following = 0
    normalized: list[Object] = []
    for item in state:
        if item[0] == "g":
            normalized.append(("g", 0, 0))
            continue
        _kind, left, right = item
        if left not in mapping:
            mapping[left] = following
            following += 1
        if right not in mapping:
            mapping[right] = following
            following += 1
        normalized.append(("t", mapping[left], mapping[right]))
    normalized_edges = frozenset(
        edge(mapping[left], mapping[right]) for left, right in active
    )
    return tuple(normalized), normalized_edges


def advance_problem(problem: Problem, cut: int) -> Problem:
    state, edges = problem
    following = [reverse_object(item) for item in reversed(state[:cut])]
    following.extend(state[cut:])
    collapsed, remaining_edges = commit_adjacent(following, edges)
    return canonical_problem(collapsed, remaining_edges)


def potential(state: Sequence[Object]) -> int:
    return sum(A if item[1] == item[2] else B for item in state if item[0] == "t")


def token_count(state: Sequence[Object]) -> int:
    return sum(item[0] == "t" for item in state)


def reconstruct(
    parent: dict[Problem, tuple[Problem | None, int]],
    problem: Problem,
) -> tuple[int, ...]:
    cuts: list[int] = []
    while parent[problem][0] is not None:
        previous, cut = parent[problem]
        assert previous is not None
        cuts.append(cut)
        problem = previous
    return tuple(reversed(cuts))


def search_case(
    case: Case,
    debt: int,
    *,
    state_cap: int,
    seconds_cap: float,
) -> dict[str, Any]:
    collapsed, remaining_edges = commit_adjacent(object_state(case.tokens), case.edges)
    start = canonical_problem(collapsed, remaining_edges)
    start_state, _start_edges = start
    initial_potential = potential(start_state)
    initial_tokens = token_count(start_state)
    maximum_setup = max(
        0,
        ((initial_tokens - 1) * (B - C) - debt) // C,
    )
    best_setup: dict[Problem, int] = {start: 0}
    parent = {start: (None, 0)}
    queue: list[tuple[int, int, int, Problem]] = [(0, 0, 0, start)]
    serial = expanded = 0
    best_gain = -(10**30)
    started = time.monotonic()

    while queue:
        setup, _negative_gain, _serial, problem = heapq.heappop(queue)
        if best_setup.get(problem) != setup:
            continue
        state, _edges = problem
        contractions = initial_tokens - token_count(state)
        flips = setup + contractions
        gain = initial_potential - potential(state) - C * flips
        if flips and gain > best_gain:
            best_gain = gain
        if flips and gain >= debt:
            return {
                "status": "paying",
                "cuts": list(reconstruct(parent, problem)),
                "gain": gain,
                "states": len(best_setup),
                "expanded": expanded,
                "maximum_setup": maximum_setup,
            }
        remaining = token_count(state) - 1
        if gain + remaining * (B - C) < debt:
            continue
        expanded += 1
        if expanded % 10_000 == 0 and time.monotonic() - started > seconds_cap:
            break
        for cut in range(1, len(state) + 1):
            following = advance_problem(problem, cut)
            if following == problem:
                continue
            following_state, _following_edges = following
            contracted = token_count(state) - token_count(following_state)
            if contracted not in (0, 1):
                raise AssertionError("one prefix reversal contracted multiple bonds")
            following_setup = setup + (0 if contracted else 1)
            if following_setup > maximum_setup:
                continue
            if best_setup.get(following, 10**30) <= following_setup:
                continue
            best_setup[following] = following_setup
            parent[following] = (problem, cut)
            following_contractions = initial_tokens - token_count(following_state)
            following_flips = following_setup + following_contractions
            following_gain = (
                initial_potential - potential(following_state) - C * following_flips
            )
            serial += 1
            heapq.heappush(queue, (following_setup, -following_gain, serial, following))
            if len(best_setup) >= state_cap:
                queue.clear()
                break

    exhausted = not queue and len(best_setup) < state_cap
    return {
        "status": "refuted" if exhausted else "resource_limit",
        "best_gain": best_gain,
        "states": len(best_setup),
        "expanded": expanded,
        "maximum_setup": maximum_setup,
    }


def search_observation(
    case: Case,
    debt: int,
    *,
    state_cap: int,
    seconds_cap: float,
    endpoint: int | None = None,
) -> dict[str, Any]:
    endpoints = (endpoint,) if endpoint is not None else free_endpoints(case)
    policies: list[dict[str, Any]] = []
    # One eighth of a unit is charged for observation rank.  Requiring one
    # whole extra integer unit is conservative and keeps all arithmetic exact.
    required = debt + 1
    for observed in endpoints:
        children = expand_at(case, observed)
        rows = []
        for child_index, child in enumerate(children):
            rows.append(
                {
                    "child_index": child_index,
                    "case": case_row(child),
                    **search_case(
                        child,
                        required,
                        state_cap=state_cap,
                        seconds_cap=seconds_cap,
                    ),
                }
            )
        policy = {
            "endpoint": observed,
            "children": len(children),
            "paying_children": sum(row["status"] == "paying" for row in rows),
            "refuted_children": sum(row["status"] == "refuted" for row in rows),
            "resource_limited_children": sum(
                row["status"] == "resource_limit" for row in rows
            ),
            "complete": all(row["status"] == "paying" for row in rows),
            "minimum_gain": min(
                (int(row["gain"]) for row in rows if row["status"] == "paying"),
                default=None,
            ),
            "rows": rows,
        }
        policies.append(policy)
        if policy["complete"]:
            break
    return {
        "debt": debt,
        "required_continuation_gain": required,
        "free_endpoints": list(free_endpoints(case)),
        "complete": any(policy["complete"] for policy in policies),
        "policies": policies,
    }


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--leaf", required=True)
    parser.add_argument(
        "--certificate",
        type=Path,
        default=Path("data/published_18_11_certificate.txt.gz"),
    )
    parser.add_argument("--endpoint", type=int)
    parser.add_argument("--state-cap", type=int, default=50_000)
    parser.add_argument("--seconds-cap", type=float, default=2.0)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()

    selected = None
    for state, debt, names in build_groups(args.certificate):
        if args.leaf in names:
            selected = (state, debt, names)
            break
    if selected is None:
        raise ValueError(f"unknown deficient leaf {args.leaf}")
    state, debt, names = selected
    case = state_to_case(state)
    report = {
        "schema": "post-p2-one-observation-search-v1",
        "leaf": args.leaf,
        "group_leaves": list(names),
        "initial_objects": list(state),
        "case": case_row(case),
        **search_observation(
            case,
            debt,
            state_cap=args.state_cap,
            seconds_cap=args.seconds_cap,
            endpoint=args.endpoint,
        ),
    }
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(json.dumps({key: value for key, value in report.items() if key != "policies"}, indent=2, sort_keys=True))
    return 0 if report["complete"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
