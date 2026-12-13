#!/usr/bin/env python3
"""Measure the state compression available from endpoint anonymization.

For every case row in one or more reveal-game TSV files, this tool forgets each
block endpoint that is not incident to a currently declared edge. That quotient
is not applied for free by the solver: it is the state reached after a finite
sequence of explicit ``anonymize`` actions. The report answers the engineering
question that should precede a compiled-core port: how many labels and distinct
states can the new action actually remove on the champion-derived frontier?
"""

from __future__ import annotations

import argparse
import json
from collections import Counter
from pathlib import Path

from cyclic_cases import (
    ANON,
    Case,
    canonical,
    case_key,
    is_singleton_token,
    parse_edges,
    parse_tokens,
    token_ids,
)


def edge_support_quotient(case: Case) -> Case:
    incident = {endpoint for pair in case.edges for endpoint in pair}
    tokens = []
    for token in case.tokens:
        if token is None or is_singleton_token(token):
            tokens.append(token)
            continue
        tokens.append(
            tuple(
                endpoint
                if endpoint == ANON or endpoint in incident
                else ANON
                for endpoint in token
            )
        )
    return canonical(Case(tuple(tokens), case.edges, case.cycle))


def load_tsv(path: Path) -> list[Case]:
    cases: list[Case] = []
    with path.open() as handle:
        header = handle.readline().rstrip("\n").split("\t")
        try:
            token_column = header.index("tokens")
            edge_column = header.index("edges")
        except ValueError as error:
            raise ValueError(
                f"{path}: expected tokens and edges columns"
            ) from error
        marker_column = header.index("marker") if "marker" in header else None
        for line_number, line in enumerate(handle, 2):
            if not line.strip():
                continue
            columns = line.rstrip("\n").split("\t")
            if len(columns) <= max(token_column, edge_column):
                raise ValueError(f"{path}:{line_number}: short row")
            marker = (
                marker_column is not None
                and marker_column < len(columns)
                and columns[marker_column] == "cycle"
            )
            cases.append(
                canonical(
                    Case(
                        parse_tokens(columns[token_column]),
                        parse_edges(columns[edge_column]),
                        marker,
                    )
                )
            )
    return cases


def summarize(paths: list[Path]) -> dict[str, object]:
    rows: list[Case] = []
    by_file: dict[str, int] = {}
    for path in paths:
        loaded = load_tsv(path)
        rows.extend(loaded)
        by_file[str(path)] = len(loaded)

    original = {case_key(case): case for case in rows}
    quotient_by_original = {
        key: edge_support_quotient(case) for key, case in original.items()
    }
    quotient = {
        case_key(case): case for case in quotient_by_original.values()
    }

    named_before = sum(
        len(token_ids(case.tokens)) for case in original.values()
    )
    named_after = sum(
        len(token_ids(case.tokens))
        for case in quotient_by_original.values()
    )
    changed = sum(
        case_key(original[key]) != case_key(child)
        for key, child in quotient_by_original.items()
    )
    anonymous_ends = sum(
        sum(
            endpoint == ANON
            for token in child.tokens
            if token is not None
            for endpoint in token
        )
        for child in quotient_by_original.values()
    )
    token_histogram = Counter(
        sum(token is not None for token in case.tokens)
        for case in original.values()
    )

    unique_before = len(original)
    unique_after = len(quotient)
    return {
        "files": by_file,
        "rows": len(rows),
        "unique_states_before": unique_before,
        "unique_states_after": unique_after,
        "unique_state_reduction": unique_before - unique_after,
        "unique_state_reduction_fraction": (
            0.0
            if unique_before == 0
            else 1.0 - unique_after / unique_before
        ),
        "states_changed": changed,
        "named_endpoints_before": named_before,
        "named_endpoints_after": named_after,
        "named_endpoints_removed": named_before - named_after,
        "anonymous_endpoint_occurrences_after": anonymous_ends,
        "token_count_histogram": {
            str(key): value
            for key, value in sorted(token_histogram.items())
        },
    }


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("paths", nargs="+", type=Path)
    parser.add_argument("--json-out", type=Path)
    args = parser.parse_args()
    report = summarize(args.paths)
    rendered = json.dumps(report, indent=2, sort_keys=True) + "\n"
    if args.json_out:
        args.json_out.write_text(rendered)
    print(rendered, end="")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
