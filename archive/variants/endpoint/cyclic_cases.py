#!/usr/bin/env python3
"""Canonical symbolic cases for cyclic-adjacency pancake proofs.

A token is either:
  * None, an arbitrary possibly-empty positional gap;
  * (u, u), a singleton cyclic run, where u is a named endpoint;
  * (u, v), a cyclic run of length at least two, with named or anonymous ends.

``ANON`` denotes one forgotten endpoint occurrence. Repeated ``ANON`` values do
not assert equality: every occurrence is an independent, unlabelled endpoint.
Anonymous endpoints carry no declared target edges until an observation
re-materializes their particular occurrence. They preserve the run object while
quotienting away endpoint names that no longer matter to the strategy.

Declared edges say that two tracked endpoint values are adjacent on the target
cycle C_n. Block interiors are paths on C_n. A nonterminal case therefore has
an abstract forest whose named vertices have maximum target degree two. Adding
an edge that closes a cycle is legal only when that component contains every
tracked endpoint and no endpoint has been anonymized. In that event the tracked
paths cover C_n, all positional gaps are empty, and the case is marked
``cycle``.
"""

from __future__ import annotations

from dataclasses import dataclass
from pathlib import Path
from typing import Iterable, Optional, Sequence

ANON = -1
Token = Optional[tuple[int, int]]
Edge = tuple[int, int]

MAX_NODE = 32
MAX_TOKENS = 32


@dataclass(frozen=True)
class Case:
    tokens: tuple[Token, ...]
    edges: frozenset[Edge]
    cycle: bool = False


def is_named(endpoint: int) -> bool:
    return endpoint != ANON


def is_singleton_token(token: Token) -> bool:
    return token is not None and is_named(token[0]) and token[0] == token[1]


def case_key(case: Case) -> tuple:
    token_key = tuple(
        (0,) if token is None else (1, token[0], token[1])
        for token in case.tokens
    )
    return (token_key, tuple(sorted(case.edges)), case.cycle)


def edge(a: int, b: int) -> Edge:
    if not is_named(a) or not is_named(b):
        raise ValueError("declared target-cycle edges need named endpoints")
    if a == b:
        raise ValueError("target-cycle edges cannot be loops")
    return (a, b) if a < b else (b, a)


def canonical(case: Case) -> Case:
    """Rename named ids by first token occurrence and normalize gaps/edges.

    ``ANON`` is never renamed. Its repeated occurrences remain independent by
    definition; no graph operation treats them as the same vertex.
    """
    mapping: dict[int, int] = {}
    next_id = 0
    tokens: list[Token] = []
    for token in case.tokens:
        if token is None:
            if not tokens or tokens[-1] is None:
                continue
            tokens.append(None)
            continue
        a, b = token
        renamed: list[int] = []
        for endpoint in (a, b):
            if endpoint == ANON:
                renamed.append(ANON)
                continue
            if endpoint not in mapping:
                mapping[endpoint] = next_id
                next_id += 1
            renamed.append(mapping[endpoint])
        tokens.append((renamed[0], renamed[1]))
    if case.cycle:
        tokens = [token for token in tokens if token is not None]
    normalized_edges = frozenset(edge(mapping[a], mapping[b]) for a, b in case.edges)
    out = Case(tuple(tokens), normalized_edges, case.cycle)
    validate(out)
    return out


def token_ids(tokens: Sequence[Token]) -> list[int]:
    ids: list[int] = []
    for token in tokens:
        if token is None:
            continue
        a, b = token
        if is_named(a):
            ids.append(a)
        if is_named(b) and b != a:
            ids.append(b)
    return ids


def analyze(case: Case) -> tuple[dict[int, int], dict[int, int], dict[int, int], list[Edge]]:
    """Return token index, free-edge capacity, used capacity, block internals.

    Anonymous endpoints are omitted from the named endpoint graph. A block with
    one anonymous end is a dangling path from its named end; a fully anonymous
    block has no named graph vertex at all.
    """
    token_of: dict[int, int] = {}
    capacity: dict[int, int] = {}
    internals: list[Edge] = []
    for index, token in enumerate(case.tokens):
        if token is None:
            continue
        a, b = token
        if is_singleton_token(token):
            if a in token_of:
                raise ValueError(f"id {a} occurs in multiple tokens")
            token_of[a] = index
            capacity[a] = 2
        else:
            for endpoint in (a, b):
                if not is_named(endpoint):
                    continue
                if endpoint in token_of:
                    raise ValueError(f"id {endpoint} occurs in multiple tokens")
                token_of[endpoint] = index
                capacity[endpoint] = 1
            if is_named(a) and is_named(b):
                internals.append(edge(a, b))
    used = {node: 0 for node in token_of}
    for a, b in case.edges:
        if a not in used or b not in used:
            raise ValueError("edge references an unknown endpoint")
        used[a] += 1
        used[b] += 1
    return token_of, capacity, used, internals


def validate(case: Case) -> None:
    if not case.tokens:
        raise ValueError("case has no tokens")
    if case.tokens[0] is None:
        raise ValueError("a case must be anchored at the top")
    if len(case.tokens) > MAX_TOKENS:
        raise ValueError(f"more than {MAX_TOKENS} symbolic objects")
    for left, right in zip(case.tokens, case.tokens[1:]):
        if left is None and right is None:
            raise ValueError("adjacent gaps are redundant")
    ids = token_ids(case.tokens)
    if len(ids) != len(set(ids)):
        raise ValueError("an endpoint id occurs in multiple tokens")
    if any(node < 0 or node >= MAX_NODE for node in ids):
        raise ValueError(f"endpoint id outside [0,{MAX_NODE})")
    token_of, capacity, used, _ = analyze(case)
    if any(used[node] > capacity[node] for node in token_of):
        raise ValueError("endpoint target-degree capacity exceeded")
    if case.cycle:
        if any(token is None for token in case.tokens):
            raise ValueError("a closed target-cycle case cannot contain gaps")
        if any(
            token is not None and ANON in token
            for token in case.tokens
        ):
            raise ValueError("a closed target-cycle case cannot hide endpoints")
        components, cycles = graph_components(case)
        if len(components) != 1 or cycles != 1:
            raise ValueError("cycle marker requires one spanning abstract cycle")
    else:
        _, cycles = graph_components(case)
        if cycles:
            raise ValueError("nonterminal cases must have an abstract forest")


def graph_components(case: Case, extra: Edge | None = None) -> tuple[list[set[int]], int]:
    """Connected components and cyclomatic count of the named multigraph.

    Block interiors and declared edges are independent graph edges. Anonymous
    ends are dangling untracked continuations and therefore do not identify or
    connect graph vertices.
    """
    token_of, _, _, internals = analyze(case)
    nodes = set(token_of)
    adjacency: dict[int, list[tuple[int, int]]] = {node: [] for node in nodes}
    graph_edges = list(internals) + list(case.edges)
    if extra is not None:
        graph_edges.append(extra)
    for edge_id, (a, b) in enumerate(graph_edges):
        if a not in adjacency or b not in adjacency:
            raise ValueError("graph edge references an unknown named endpoint")
        adjacency[a].append((b, edge_id))
        adjacency[b].append((a, edge_id))

    components: list[set[int]] = []
    cycle_count = 0
    seen: set[int] = set()
    for start in sorted(nodes):
        if start in seen:
            continue
        stack = [start]
        component: set[int] = set()
        while stack:
            node = stack.pop()
            if node in seen:
                continue
            seen.add(node)
            component.add(node)
            for neighbor, _ in adjacency[node]:
                if neighbor not in seen:
                    stack.append(neighbor)
        component_edges = sum(len(adjacency[node]) for node in component) // 2
        cycle_count += component_edges - len(component) + 1
        components.append(component)
    return components, cycle_count


def free_endpoints(case: Case) -> list[int]:
    token_of, capacity, used, _ = analyze(case)
    return [node for node in sorted(token_of) if used[node] < capacity[node]]


def anonymize_endpoint(case: Case, token_index: int, side: int) -> Case:
    """Forget one labelled end of a block while retaining the run object.

    Incident declared edges are discarded as part of the coarsening. This may
    give their other named endpoint additional abstract possibilities, which is
    conservative for an adversarial proof game. Singletons cannot be partially
    anonymized because that would forget whether the object has length one.
    """
    validate(case)
    if case.cycle:
        raise ValueError("cannot anonymize a closed cycle")
    if side not in (0, 1):
        raise ValueError("side must be 0 or 1")
    if token_index < 0 or token_index >= len(case.tokens):
        raise ValueError("token index outside the object list")
    token = case.tokens[token_index]
    if token is None:
        raise ValueError("cannot anonymize a gap")
    if is_singleton_token(token):
        raise ValueError("cannot partially anonymize a singleton")
    forgotten = token[side]
    if forgotten == ANON:
        raise ValueError("endpoint is already anonymous")
    replacement = list(token)
    replacement[side] = ANON
    tokens = list(case.tokens)
    tokens[token_index] = (replacement[0], replacement[1])
    edges = frozenset(
        pair for pair in case.edges if forgotten not in pair
    )
    return canonical(Case(tuple(tokens), edges, False))


def _expand_at(case: Case, endpoint: int) -> list[Case]:
    token_of, capacity, used, _ = analyze(case)
    if case.cycle or endpoint not in token_of or used[endpoint] >= capacity[endpoint]:
        raise ValueError("endpoint is not expandable")

    children: set[Case] = set()
    ids = token_ids(case.tokens)
    first_fresh = max(ids, default=-1) + 1

    def add_neighbor(tokens: Sequence[Token], new_edge: Edge) -> None:
        """Register one possible identity of the observed target neighbor."""
        probe = Case(tuple(tokens), case.edges, False)
        validate(probe)
        components, cycles = graph_components(probe, new_edge)
        if cycles:
            # A proper cycle cannot embed injectively in C_n. It is legal only
            # when every token endpoint is now named and the single component
            # spans the full tracked target graph; positional gaps are then
            # forced empty.
            if (
                cycles != 1
                or len(components) != 1
                or any(
                    token is not None and ANON in token
                    for token in tokens
                )
            ):
                return
            compact = tuple(token for token in tokens if token is not None)
            children.add(
                canonical(Case(compact, case.edges | {new_edge}, True))
            )
            return
        children.add(
            canonical(Case(tuple(tokens), case.edges | {new_edge}, False))
        )

    # The missing target neighbor is a named tracked endpoint with a free slot.
    for other in sorted(token_of):
        if other == endpoint or used[other] >= capacity[other]:
            continue
        new_edge = edge(endpoint, other)
        if new_edge in case.edges:
            continue
        add_neighbor(case.tokens, new_edge)

    # It may instead be an endpoint whose name was deliberately forgotten.
    # Re-materialize that particular occurrence before adding the observed
    # edge. Anonymous occurrences are positional and independent, so each is a
    # separate adversarial branch even though all serialize as ``x``.
    anonymous_occurrences = [
        (index, side)
        for index, token in enumerate(case.tokens)
        if token is not None
        for side, value in enumerate(token)
        if value == ANON
    ]
    if anonymous_occurrences:
        if first_fresh >= MAX_NODE:
            raise ValueError("endpoint id limit exceeded")
        for token_index, side in anonymous_occurrences:
            tokens = list(case.tokens)
            token = tokens[token_index]
            assert token is not None
            materialized = list(token)
            materialized[side] = first_fresh
            tokens[token_index] = (materialized[0], materialized[1])
            add_neighbor(tokens, edge(endpoint, first_fresh))

    # Otherwise the neighbor belongs to an untracked maximal run in one gap.
    if any(token is None for token in case.tokens):
        w, x = first_fresh, first_fresh + 1
        if x >= MAX_NODE:
            raise ValueError("endpoint id limit exceeded")
        for gap_index, token in enumerate(case.tokens):
            if token is not None:
                continue
            for shape in ((w, w), (w, x), (x, w)):
                tokens = (
                    case.tokens[:gap_index]
                    + (None, shape, None)
                    + case.tokens[gap_index + 1 :]
                )
                if len(tokens) > MAX_TOKENS:
                    raise ValueError("token limit exceeded")
                children.add(
                    canonical(
                        Case(
                            tokens,
                            case.edges | {edge(endpoint, w)},
                            False,
                        )
                    )
                )

    return sorted(children, key=case_key)


def expand(case: Case) -> tuple[list[Case], int | None]:
    """Expand one free named endpoint, choosing minimum-fanout sound branch."""
    validate(case)
    if case.cycle:
        return [], None
    candidates = free_endpoints(case)
    if not candidates:
        return [], None
    options = [
        (len(children := _expand_at(case, endpoint)), endpoint, children)
        for endpoint in candidates
    ]
    _, endpoint, children = min(options, key=lambda item: (item[0], item[1]))
    return children, endpoint


def is_terminal(case: Case) -> bool:
    return case.cycle and sum(token is not None for token in case.tokens) == 1


def format_endpoint(endpoint: int) -> str:
    return "x" if endpoint == ANON else str(endpoint)


def parse_endpoint(text: str) -> int:
    return ANON if text == "x" else int(text)


def format_tokens(tokens: Sequence[Token]) -> str:
    return ";".join(
        "g" if token is None else f"{format_endpoint(token[0])},{format_endpoint(token[1])}"
        for token in tokens
    )


def parse_tokens(text: str) -> tuple[Token, ...]:
    parsed: list[Token] = []
    for token in text.split(";"):
        if token == "g":
            parsed.append(None)
            continue
        left, right = token.split(",")
        parsed.append((parse_endpoint(left), parse_endpoint(right)))
    return tuple(parsed)


def format_edges(edges: Iterable[Edge]) -> str:
    return ",".join(f"{a}-{b}" for a, b in sorted(edges))


def parse_edges(text: str) -> frozenset[Edge]:
    if not text:
        return frozenset()
    return frozenset(edge(*map(int, item.split("-"))) for item in text.split(","))


def parse_case_columns(columns: Sequence[str]) -> Case:
    marker = columns[4].strip() if len(columns) > 4 else ""
    return canonical(Case(parse_tokens(columns[2]), parse_edges(columns[3]), marker == "cycle"))


def load_cases(path: str | Path) -> list[tuple[str, str, Case]]:
    rows: list[tuple[str, str, Case]] = []
    with Path(path).open() as handle:
        for line_number, line in enumerate(handle, 1):
            if not line.strip() or line.startswith("id\t"):
                continue
            columns = line.rstrip("\n").split("\t")
            if len(columns) < 4:
                raise ValueError(f"{path}:{line_number}: expected at least four columns")
            rows.append((columns[0], columns[1], parse_case_columns(columns)))
    return rows


def write_cases(path: str | Path, rows: Iterable[tuple[str, str, Case]]) -> None:
    with Path(path).open("w") as handle:
        handle.write("id\tparents\ttokens\tedges\tmarker\n")
        for case_id, parents, case in rows:
            validate(case)
            marker = "\tcycle" if case.cycle else ""
            handle.write(
                f"{case_id}\t{parents}\t{format_tokens(case.tokens)}\t"
                f"{format_edges(case.edges)}{marker}\n"
            )


def roots() -> tuple[Case, Case]:
    """Every stack starts with either a singleton or a nonsingleton run."""
    return (
        canonical(Case(((0, 0), None), frozenset())),
        canonical(Case(((0, 1), None), frozenset())),
    )
