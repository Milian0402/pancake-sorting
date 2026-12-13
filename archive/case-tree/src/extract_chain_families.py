#!/usr/bin/env python3
"""Compress the sound 13/8 frontier into relabeling-invariant graph families.

The frontier cases are symbolic stacks.  A singleton contributes one target-
cycle endpoint, a block contributes two endpoints joined by an ``I`` (internal)
edge, and every declared target adjacency contributes a ``D`` edge.  Endpoint
numbers have no mathematical meaning, so this tool canonically relabels the
colored, edge-labeled multigraph.

Two identifiers are emitted:

``graph_family``
    Ignores stack placement and orientation.  This is the repeated target-path
    topology that a parameterized chain macro must cover.

``case_variant``
    Also records the ordered stack tokens after canonical relabeling.  It keeps
    the boundary/placement information needed by a compound macro verifier.

No theorem is inferred from clustering.  The manifest is a lossless inventory
of the fixed, independently verified 62-case obstruction corpus.
"""

from __future__ import annotations

import argparse
import csv
import hashlib
import itertools
import json
from dataclasses import dataclass
from pathlib import Path
from typing import Iterable, Iterator


@dataclass(frozen=True)
class Token:
    left: int
    right: int

    @property
    def kind(self) -> str:
        return "S" if self.left == self.right else "B"


@dataclass(frozen=True)
class Case:
    case_id: str
    parents: str
    tokens: tuple[Token | None, ...]
    declared_edges: tuple[tuple[int, int], ...]
    marker: str = ""


def parse_tokens(text: str) -> tuple[Token | None, ...]:
    result: list[Token | None] = []
    for item in text.split(";"):
        if item == "g":
            result.append(None)
        else:
            left, right = map(int, item.split(","))
            result.append(Token(left, right))
    return tuple(result)


def parse_edges(text: str) -> tuple[tuple[int, int], ...]:
    if not text:
        return ()
    edges = []
    for item in text.split(","):
        left, right = map(int, item.split("-"))
        edges.append((min(left, right), max(left, right)))
    return tuple(sorted(edges))


def load_cases(path: str | Path) -> list[Case]:
    cases: list[Case] = []
    seen: set[str] = set()
    with Path(path).open(newline="") as handle:
        for row_number, row in enumerate(csv.DictReader(handle, delimiter="\t"), 2):
            case_id = row["id"]
            if case_id in seen:
                raise ValueError(f"{path}:{row_number}: duplicate id {case_id}")
            seen.add(case_id)
            cases.append(
                Case(
                    case_id=case_id,
                    parents=row.get("parents", ""),
                    tokens=parse_tokens(row["tokens"]),
                    declared_edges=parse_edges(row.get("edges", "")),
                    marker=row.get("marker", ""),
                )
            )
    return cases


def endpoint_colors(case: Case) -> dict[int, str]:
    colors: dict[int, str] = {}
    for token in case.tokens:
        if token is None:
            continue
        if token.kind == "S":
            if token.left in colors:
                raise ValueError(f"{case.case_id}: endpoint {token.left} repeated")
            colors[token.left] = "S"
        else:
            for endpoint in (token.left, token.right):
                if endpoint in colors:
                    raise ValueError(f"{case.case_id}: endpoint {endpoint} repeated")
                colors[endpoint] = "B"
    return colors


def edge_labels(case: Case) -> dict[tuple[int, int], str]:
    labels: dict[tuple[int, int], list[str]] = {}

    def add(left: int, right: int, label: str) -> None:
        key = (min(left, right), max(left, right))
        labels.setdefault(key, []).append(label)

    for token in case.tokens:
        if token is not None and token.kind == "B":
            add(token.left, token.right, "I")
    for left, right in case.declared_edges:
        add(left, right, "D")
    return {key: "".join(sorted(value)) for key, value in labels.items()}


def _permutations_by_color(colors: dict[int, str]) -> Iterator[tuple[int, ...]]:
    singleton = sorted(node for node, color in colors.items() if color == "S")
    block = sorted(node for node, color in colors.items() if color == "B")
    for single_order in itertools.permutations(singleton):
        for block_order in itertools.permutations(block):
            yield single_order + block_order


def canonical_signatures(case: Case) -> tuple[str, str, str, str]:
    """Return graph serialization/hash and placement serialization/hash."""
    colors = endpoint_colors(case)
    labels = edge_labels(case)
    singleton_count = sum(color == "S" for color in colors.values())
    best_graph: str | None = None
    best_case: str | None = None

    for canonical_to_old in _permutations_by_color(colors):
        old_to_canonical = {
            old: canonical for canonical, old in enumerate(canonical_to_old)
        }
        pair_labels: list[str] = []
        for left in range(len(canonical_to_old)):
            for right in range(left + 1, len(canonical_to_old)):
                old_left = canonical_to_old[left]
                old_right = canonical_to_old[right]
                key = (min(old_left, old_right), max(old_left, old_right))
                pair_labels.append(labels.get(key, "."))
        graph = f"S{singleton_count}B{len(colors)-singleton_count}|" + ",".join(
            pair_labels
        )

        token_parts: list[str] = []
        for token in case.tokens:
            if token is None:
                token_parts.append("g")
            else:
                token_parts.append(
                    f"{old_to_canonical[token.left]},{old_to_canonical[token.right]}"
                )
        placement = graph + "|" + ";".join(token_parts)

        if best_graph is None or graph < best_graph:
            best_graph = graph
        if best_case is None or placement < best_case:
            best_case = placement

    if best_graph is None or best_case is None:
        raise ValueError(f"{case.case_id}: no tracked endpoints")
    graph_hash = hashlib.sha256(best_graph.encode()).hexdigest()[:16]
    case_hash = hashlib.sha256(best_case.encode()).hexdigest()[:16]
    return best_graph, graph_hash, best_case, case_hash


def token_pattern(case: Case) -> str:
    return "".join(token.kind for token in case.tokens if token is not None)


def endpoint_degree_signature(case: Case) -> str:
    labels = edge_labels(case)
    colors = endpoint_colors(case)
    degrees: dict[int, tuple[int, int]] = {}
    for node in colors:
        internal = declared = 0
        for (left, right), label in labels.items():
            if node not in (left, right):
                continue
            internal += label.count("I")
            declared += label.count("D")
        degrees[node] = (internal, declared)
    return ",".join(
        f"{colors[node]}:{degrees[node][0]}I{degrees[node][1]}D"
        for node in sorted(colors, key=lambda item: (colors[item], degrees[item], item))
    )


def build_manifest(cases: Iterable[Case]) -> tuple[list[dict[str, str]], dict[str, object]]:
    raw: list[dict[str, str]] = []
    graph_serializations: set[str] = set()
    for case in cases:
        graph, graph_hash, placement, placement_hash = canonical_signatures(case)
        graph_serializations.add(graph)
        raw.append(
            {
                "id": case.case_id,
                "parents": case.parents,
                "token_pattern": token_pattern(case),
                "endpoint_degrees": endpoint_degree_signature(case),
                "graph_hash": graph_hash,
                "graph_serialization": graph,
                "variant_hash": placement_hash,
                "variant_serialization": placement,
            }
        )

    family_by_graph = {
        graph: f"F{index + 1}"
        for index, graph in enumerate(sorted(graph_serializations))
    }
    rows: list[dict[str, str]] = []
    for row in raw:
        rows.append(
            {
                "id": row["id"],
                "parents": row["parents"],
                "graph_family": family_by_graph[row["graph_serialization"]],
                "graph_hash": row["graph_hash"],
                "case_variant": "V" + row["variant_hash"],
                "token_pattern": row["token_pattern"],
                "endpoint_degrees": row["endpoint_degrees"],
                "graph_serialization": row["graph_serialization"],
                "variant_serialization": row["variant_serialization"],
            }
        )
    rows.sort(key=lambda row: row["id"])

    family_counts: dict[str, int] = {}
    variant_counts: dict[str, int] = {}
    patterns: dict[str, int] = {}
    for row in rows:
        family_counts[row["graph_family"]] = family_counts.get(row["graph_family"], 0) + 1
        variant_counts[row["case_variant"]] = variant_counts.get(row["case_variant"], 0) + 1
        patterns[row["token_pattern"]] = patterns.get(row["token_pattern"], 0) + 1

    summary: dict[str, object] = {
        "cases": len(rows),
        "graph_families": len(family_counts),
        "case_variants": len(variant_counts),
        "family_counts": dict(sorted(family_counts.items())),
        "token_patterns": dict(sorted(patterns.items())),
    }
    return rows, summary


def write_manifest(path: str | Path, rows: list[dict[str, str]]) -> None:
    fields = [
        "id",
        "parents",
        "graph_family",
        "graph_hash",
        "case_variant",
        "token_pattern",
        "endpoint_degrees",
        "graph_serialization",
        "variant_serialization",
    ]
    with Path(path).open("w", newline="") as handle:
        writer = csv.DictWriter(
            handle, fieldnames=fields, delimiter="\t", lineterminator="\n"
        )
        writer.writeheader()
        writer.writerows(rows)


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("cases")
    parser.add_argument("manifest")
    parser.add_argument("--summary")
    parser.add_argument("--expect-cases", type=int)
    parser.add_argument("--expect-families", type=int)
    args = parser.parse_args()

    rows, summary = build_manifest(load_cases(args.cases))
    if args.expect_cases is not None and summary["cases"] != args.expect_cases:
        raise SystemExit(
            f"expected {args.expect_cases} cases, found {summary['cases']}"
        )
    if args.expect_families is not None and summary["graph_families"] != args.expect_families:
        raise SystemExit(
            f"expected {args.expect_families} families, found {summary['graph_families']}"
        )
    write_manifest(args.manifest, rows)
    if args.summary:
        Path(args.summary).write_text(json.dumps(summary, indent=2) + "\n")
    print(json.dumps(summary, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
