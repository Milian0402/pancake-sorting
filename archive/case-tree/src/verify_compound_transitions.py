#!/usr/bin/env python3
"""Replay and type-check compound transitions between symbolic case states.

A transition row contains a source case, a target case (or ``PAY``), and a
prefix-flip path.  The verifier:

1. preserves gap identity, orientation, emptiness and end types while computing
   the worst-case 13/8 slack;
2. independently replays the symbolic objects;
3. contracts consumed tracked endpoints and canonically relabels the final
   active state; and
4. requires it to equal the declared target case up to endpoint renaming and
   anonymous-gap identity.

``PAY`` is accepted only when the path itself has nonnegative worst-case slack.
For an ordinary case target, negative weight is allowed and is passed to the
bounded-credit graph.  The output is the authoritative transition-weight file
consumed by ``solve_credit_certificate.py``.

The matcher deliberately rejects leading gaps and adjacent gaps.  Adjacent
anonymous gaps are normalized to one because their concatenation is another
arbitrary gap; a leading gap cannot match the top-anchored case language.
"""

from __future__ import annotations

import argparse
import csv
import hashlib
import json
from dataclasses import dataclass
from pathlib import Path
from typing import Iterable, Sequence

from verify_gap_end_certificates import (
    CaseRow,
    load_cases,
    parse_path,
    verify_path,
)


PAY = "PAY"


@dataclass(frozen=True)
class NormalizedCase:
    tokens: tuple[tuple[int, int] | None, ...]
    edges: frozenset[tuple[int, int]]


def normalize_gaps(tokens: Sequence[tuple[int, int] | None]) -> tuple[tuple[int, int] | None, ...]:
    normalized: list[tuple[int, int] | None] = []
    for token in tokens:
        if token is None and normalized and normalized[-1] is None:
            continue
        normalized.append(token)
    return tuple(normalized)


def active_case_from_final(
    final_objects: Sequence[tuple], source_edges: frozenset[tuple[int, int]]
) -> NormalizedCase:
    tokens: list[tuple[int, int] | None] = []
    active: set[int] = set()
    for obj in final_objects:
        if obj[0] == "g":
            tokens.append(None)
        else:
            left, right = int(obj[1]), int(obj[2])
            tokens.append((left, right))
            active.add(left)
            active.add(right)
    tokens_tuple = normalize_gaps(tokens)
    if not tokens_tuple or tokens_tuple[0] is None:
        raise ValueError("final state is not top-anchored by a tracked run")
    same_token_pairs = {
        (min(token[0], token[1]), max(token[0], token[1]))
        for token in tokens_tuple
        if token is not None and token[0] != token[1]
    }
    edges = frozenset(
        (left, right)
        for left, right in source_edges
        if left in active
        and right in active
        and (min(left, right), max(left, right)) not in same_token_pairs
    )
    return NormalizedCase(tokens_tuple, edges)


def static_case(case: CaseRow) -> NormalizedCase:
    return NormalizedCase(normalize_gaps(case.tokens), case.edges)


def canonical_serialization(case: NormalizedCase) -> str:
    endpoints: list[int] = []
    colors: dict[int, str] = {}
    internal_edges: set[tuple[int, int]] = set()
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
            internal_edges.add((min(left, right), max(left, right)))

    singleton = sorted(node for node in endpoints if colors[node] == "S")
    block = sorted(node for node in endpoints if colors[node] == "B")
    if not endpoints:
        raise ValueError("case has no tracked endpoints")

    import itertools

    best: str | None = None
    for single_order in itertools.permutations(singleton):
        for block_order in itertools.permutations(block):
            order = single_order + block_order
            rename = {old: new for new, old in enumerate(order)}
            edge_parts = []
            for left in range(len(order)):
                for right in range(left + 1, len(order)):
                    old_edge = (min(order[left], order[right]), max(order[left], order[right]))
                    labels = ""
                    if old_edge in case.edges:
                        labels += "D"
                    if old_edge in internal_edges:
                        labels += "I"
                    edge_parts.append(labels or ".")
            token_parts = []
            for token in case.tokens:
                if token is None:
                    token_parts.append("g")
                else:
                    token_parts.append(f"{rename[token[0]]},{rename[token[1]]}")
            serialized = (
                f"S{len(singleton)}B{len(block)}|"
                + ",".join(edge_parts)
                + "|"
                + ";".join(token_parts)
            )
            best = serialized if best is None or serialized < best else best
    assert best is not None
    return best


def evidence_hash(
    source: str,
    target: str,
    path: Sequence[int],
    source_signature: str,
    final_signature: str,
    weight: int,
) -> str:
    payload = {
        "source": source,
        "target": target,
        "path": list(path),
        "source_signature": source_signature,
        "final_signature": final_signature,
        "weight": weight,
    }
    return hashlib.sha256(
        json.dumps(payload, sort_keys=True, separators=(",", ":")).encode()
    ).hexdigest()


def verify_transition_rows(
    cases: dict[str, CaseRow],
    rows: Iterable[dict[str, str]],
    *,
    singleton_weight: int,
    block_weight: int,
    end_credit: int,
    flip_cost: int,
) -> list[dict[str, object]]:
    output: list[dict[str, object]] = []
    seen: set[str] = set()
    for row_number, row in enumerate(rows, 2):
        transition_id = row.get("transition_id", "").strip() or f"e{row_number-1}"
        if transition_id in seen:
            raise ValueError(f"transition row {row_number}: duplicate id {transition_id}")
        seen.add(transition_id)
        source_id = row["source"].strip()
        target_id = row["target"].strip()
        if source_id not in cases:
            raise ValueError(f"transition {transition_id}: unknown source {source_id}")
        if target_id != PAY and target_id not in cases:
            raise ValueError(f"transition {transition_id}: unknown target {target_id}")
        path = parse_path(row.get("path", ""))
        if not path:
            raise ValueError(f"transition {transition_id}: empty macro")

        source = cases[source_id]
        verified = verify_path(
            source.tokens,
            source.edges,
            path,
            singleton_weight=singleton_weight,
            block_weight=block_weight,
            end_credit=end_credit,
            flip_cost=flip_cost,
        )
        source_signature = canonical_serialization(static_case(source))
        final_case = active_case_from_final(verified.final_objects, source.edges)
        final_signature = canonical_serialization(final_case)

        if target_id == PAY:
            if verified.slack < 0:
                raise ValueError(
                    f"transition {transition_id}: PAY macro has slack {verified.slack}"
                )
        else:
            target_signature = canonical_serialization(static_case(cases[target_id]))
            if final_signature != target_signature:
                raise ValueError(
                    f"transition {transition_id}: final state does not match {target_id}"
                )

        evidence = evidence_hash(
            source_id,
            target_id,
            path,
            source_signature,
            final_signature,
            verified.slack,
        )
        output.append(
            {
                "transition_id": transition_id,
                "source": source_id,
                "target": target_id,
                "weight": verified.slack,
                "macro": ",".join(map(str, path)),
                "evidence": evidence,
                "min_delta_ends": verified.min_delta_ends,
                "relevant_gaps": verified.relevant_gaps,
            }
        )
    return output


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("cases")
    parser.add_argument("candidate_transitions")
    parser.add_argument("verified_transitions")
    parser.add_argument("--singleton-weight", type=int, default=13)
    parser.add_argument("--block-weight", type=int, default=26)
    parser.add_argument("--end-credit", type=int, default=2)
    parser.add_argument("--flip-cost", type=int, default=8)
    args = parser.parse_args()

    cases = load_cases(args.cases)
    with Path(args.candidate_transitions).open(newline="") as handle:
        rows = list(csv.DictReader(handle, delimiter="\t"))
    verified = verify_transition_rows(
        cases,
        rows,
        singleton_weight=args.singleton_weight,
        block_weight=args.block_weight,
        end_credit=args.end_credit,
        flip_cost=args.flip_cost,
    )
    fields = [
        "transition_id",
        "source",
        "target",
        "weight",
        "macro",
        "evidence",
        "min_delta_ends",
        "relevant_gaps",
    ]
    with Path(args.verified_transitions).open("w", newline="") as handle:
        writer = csv.DictWriter(
            handle, fieldnames=fields, delimiter="\t", lineterminator="\n"
        )
        writer.writeheader()
        writer.writerows(verified)
    print(
        json.dumps(
            {
                "cases": len(cases),
                "transitions": len(verified),
                "minimum_weight": min(
                    (int(row["weight"]) for row in verified), default=None
                ),
            },
            sort_keys=True,
        )
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
