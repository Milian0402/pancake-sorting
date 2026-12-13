#!/usr/bin/env python3
"""Bounded candidate search for whole-symbol compound transitions.

This is a discovery tool, not a verifier. It searches prefix reversals of the
currently tracked tokens and gaps, preserving gap identity and orientation. It
records one shortest path to every exact symbolic state whose active partition
has the same canonical type as a target case. A longer path to an already seen
exact state has the same structural drop and strictly greater flip cost, so it
cannot improve the resulting transition weight.

This file deliberately has its own case parser, transition model, and canonical
matcher. It shares no replay code with ``verify_compound_transitions.py``. Every
emitted row must still be replayed by that authoritative verifier.

The search is intentionally bounded by ``--max-depth`` and does not cut inside
a block.  Failure therefore means only that this restricted macro language did
not find a transition.
"""

from __future__ import annotations

import argparse
import csv
import itertools
import json
from collections import defaultdict, deque
from dataclasses import dataclass
from pathlib import Path
from typing import Optional, Sequence

Token = Optional[tuple[int, int]]
Edge = tuple[int, int]


@dataclass(frozen=True)
class CaseRow:
    case_id: str
    tokens: tuple[Token, ...]
    edges: frozenset[Edge]


@dataclass(frozen=True)
class NormalizedCase:
    tokens: tuple[Token, ...]
    edges: frozenset[Edge]


def normalized_edge(a: int, b: int) -> Edge:
    return (a, b) if a < b else (b, a)


def parse_tokens(text: str) -> tuple[Token, ...]:
    tokens: list[Token] = []
    for item in text.split(";"):
        if item == "g":
            tokens.append(None)
        else:
            left, right = map(int, item.split(","))
            tokens.append((left, right))
    return tuple(tokens)


def parse_edges(text: str) -> frozenset[Edge]:
    if not text:
        return frozenset()
    return frozenset(
        normalized_edge(*map(int, item.split("-"))) for item in text.split(",")
    )


def load_cases(path: str | Path) -> dict[str, CaseRow]:
    cases: dict[str, CaseRow] = {}
    with Path(path).open(newline="") as handle:
        for row in csv.DictReader(handle, delimiter="\t"):
            case_id = row["id"]
            if case_id in cases:
                raise ValueError(f"duplicate case id: {case_id}")
            cases[case_id] = CaseRow(
                case_id,
                parse_tokens(row["tokens"]),
                parse_edges(row.get("edges", "")),
            )
    return cases


def objects_with_gap_ids(tokens: Sequence[Token]) -> tuple[tuple, ...]:
    objects: list[tuple] = []
    gap_id = 0
    for token in tokens:
        if token is None:
            objects.append(("g", gap_id, 0))
            gap_id += 1
        else:
            objects.append(("t", token[0], token[1]))
    return tuple(objects)


def reverse_object(obj: tuple) -> tuple:
    if obj[0] == "g":
        return ("g", obj[1], 1 - obj[2])
    return ("t", obj[2], obj[1])


def advance(
    state: Sequence[tuple], cut: int, edges: frozenset[Edge]
) -> tuple[tuple, ...]:
    if cut < 1 or cut > len(state):
        raise ValueError(f"cut {cut} is outside a state of size {len(state)}")
    sequence = [reverse_object(obj) for obj in reversed(state[:cut])]
    sequence.extend(state[cut:])
    collapsed: list[tuple] = []
    for obj in sequence:
        if obj[0] == "t" and collapsed and collapsed[-1][0] == "t":
            previous = collapsed[-1]
            if normalized_edge(previous[2], obj[1]) in edges:
                collapsed[-1] = ("t", previous[1], obj[2])
                continue
        collapsed.append(obj)
    return tuple(collapsed)


def normalize_gaps(tokens: Sequence[Token]) -> tuple[Token, ...]:
    normalized: list[Token] = []
    for token in tokens:
        if token is None and normalized and normalized[-1] is None:
            continue
        normalized.append(token)
    return tuple(normalized)


def active_case_from_final(
    final_objects: Sequence[tuple], source_edges: frozenset[Edge]
) -> NormalizedCase:
    tokens: list[Token] = []
    active: set[int] = set()
    for obj in final_objects:
        if obj[0] == "g":
            tokens.append(None)
        else:
            left, right = int(obj[1]), int(obj[2])
            tokens.append((left, right))
            active.update((left, right))
    tokens_tuple = normalize_gaps(tokens)
    if not tokens_tuple or tokens_tuple[0] is None:
        raise ValueError("final state is not top-anchored by a tracked run")
    same_token_pairs = {
        normalized_edge(token[0], token[1])
        for token in tokens_tuple
        if token is not None and token[0] != token[1]
    }
    edges = frozenset(
        (left, right)
        for left, right in source_edges
        if left in active
        and right in active
        and normalized_edge(left, right) not in same_token_pairs
    )
    return NormalizedCase(tokens_tuple, edges)


def static_case(case: CaseRow) -> NormalizedCase:
    return NormalizedCase(normalize_gaps(case.tokens), case.edges)


def canonical_serialization(case: NormalizedCase) -> str:
    endpoints: list[int] = []
    colors: dict[int, str] = {}
    internal_edges: set[Edge] = set()
    for token in case.tokens:
        if token is None:
            continue
        left, right = token
        if left == right:
            if left in colors:
                raise ValueError(f"endpoint {left} appears in multiple tokens")
            colors[left] = "S"
            endpoints.append(left)
        else:
            for endpoint in (left, right):
                if endpoint in colors:
                    raise ValueError(f"endpoint {endpoint} appears in multiple tokens")
                colors[endpoint] = "B"
                endpoints.append(endpoint)
            internal_edges.add(normalized_edge(left, right))
    if not endpoints:
        raise ValueError("case has no tracked endpoints")

    singleton = sorted(node for node in endpoints if colors[node] == "S")
    block = sorted(node for node in endpoints if colors[node] == "B")
    best: str | None = None
    for single_order in itertools.permutations(singleton):
        for block_order in itertools.permutations(block):
            order = single_order + block_order
            rename = {old: new for new, old in enumerate(order)}
            edge_parts = []
            for left in range(len(order)):
                for right in range(left + 1, len(order)):
                    old_edge = normalized_edge(order[left], order[right])
                    labels = ""
                    if old_edge in case.edges:
                        labels += "D"
                    if old_edge in internal_edges:
                        labels += "I"
                    edge_parts.append(labels or ".")
            token_parts = [
                "g" if token is None else f"{rename[token[0]]},{rename[token[1]]}"
                for token in case.tokens
            ]
            serialized = (
                f"S{len(singleton)}B{len(block)}|"
                + ",".join(edge_parts)
                + "|"
                + ";".join(token_parts)
            )
            best = serialized if best is None or serialized < best else best
    assert best is not None
    return best


def load_source_ids(path: str | Path) -> list[str]:
    with Path(path).open(newline="") as handle:
        return [row["id"] for row in csv.DictReader(handle, delimiter="\t")]


def search_source(
    source: CaseRow,
    targets_by_signature: dict[str, list[str]],
    *,
    min_depth: int,
    max_depth: int,
) -> tuple[list[tuple[str, tuple[int, ...]]], int]:
    initial = objects_with_gap_ids(source.tokens)
    queue = deque([(initial, ())])
    seen = {initial: 0}
    found: list[tuple[str, tuple[int, ...]]] = []
    signature_cache: dict[tuple[tuple, ...], str] = {}

    while queue:
        state, path = queue.popleft()
        depth = len(path)
        if depth >= min_depth:
            if state and state[0][0] != "g":
                signature = signature_cache.get(state)
                if signature is None:
                    try:
                        signature = canonical_serialization(
                            active_case_from_final(state, source.edges)
                        )
                    except ValueError:
                        signature = ""
                    signature_cache[state] = signature
                for target in targets_by_signature.get(signature, []):
                    found.append((target, path))

        if depth == max_depth:
            continue
        for cut in range(1, len(state) + 1):
            following = advance(state, cut, source.edges)
            if following == state:
                continue
            next_depth = depth + 1
            if seen.get(following, max_depth + 1) <= next_depth:
                continue
            seen[following] = next_depth
            queue.append((following, path + (cut,)))
    return found, len(seen)


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("cases")
    parser.add_argument("sources")
    parser.add_argument("candidates")
    parser.add_argument("--min-depth", type=int, default=1)
    parser.add_argument("--max-depth", type=int, default=3)
    parser.add_argument("--expect-sources", type=int)
    args = parser.parse_args()
    if args.max_depth < 1:
        raise SystemExit("--max-depth must be positive")
    if args.min_depth < 1 or args.min_depth > args.max_depth:
        raise SystemExit("--min-depth must be between 1 and --max-depth")

    cases = load_cases(args.cases)
    source_ids = load_source_ids(args.sources)
    if args.expect_sources is not None and len(source_ids) != args.expect_sources:
        raise SystemExit(
            f"expected {args.expect_sources} sources, found {len(source_ids)}"
        )
    unknown = sorted(set(source_ids) - set(cases))
    if unknown:
        raise SystemExit("unknown source ids: " + ", ".join(unknown))

    targets_by_signature: dict[str, list[str]] = defaultdict(list)
    for case_id, case in cases.items():
        targets_by_signature[canonical_serialization(static_case(case))].append(case_id)
    for targets in targets_by_signature.values():
        targets.sort()

    rows: list[dict[str, str]] = []
    state_counts: dict[str, int] = {}
    variant_counts: dict[tuple[str, str], int] = defaultdict(int)
    for source_id in source_ids:
        found, states = search_source(
            cases[source_id],
            targets_by_signature,
            min_depth=args.min_depth,
            max_depth=args.max_depth,
        )
        state_counts[source_id] = states
        for target_id, path in sorted(found):
            variant_key = (source_id, target_id)
            variant_counts[variant_key] += 1
            rows.append(
                {
                    "transition_id": (
                        f"d{args.max_depth}_{source_id}_{target_id}_"
                        f"v{variant_counts[variant_key]}"
                    ),
                    "source": source_id,
                    "target": target_id,
                    "path": ",".join(map(str, path)),
                }
            )

    with Path(args.candidates).open("w", newline="") as handle:
        writer = csv.DictWriter(
            handle,
            fieldnames=["transition_id", "source", "target", "path"],
            delimiter="\t",
            lineterminator="\n",
        )
        writer.writeheader()
        writer.writerows(rows)
    print(
        json.dumps(
            {
                "sources": len(source_ids),
                "sources_with_transitions": len({row["source"] for row in rows}),
                "transitions": len(rows),
                "min_depth": args.min_depth,
                "max_depth": args.max_depth,
                "generated_exact_states": sum(state_counts.values()),
            },
            sort_keys=True,
        )
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
