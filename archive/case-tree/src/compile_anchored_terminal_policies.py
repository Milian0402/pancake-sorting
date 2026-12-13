#!/usr/bin/env python3
"""Compile raw anchored scans into executable anchor-closing policies.

The searcher's bounded symbolic window cannot see the forgotten target path.
When a tracked observation reaches the retained anchor, its raw table therefore
continues in a nonterminal state.  Physically that outcome closes the simple
target-component cycle.  This compiler redirects exactly those outcomes to the
ordinary terminal sink, removes the now-unreachable search states, deduplicates
equivalent outcomes, and emits deterministic gzip files.  The compiler is not
trusted: ``verify_anchored_terminal_repairs.py`` independently reconstructs
every action and the anchored-scan rank from the compiled tables.
"""

from __future__ import annotations

import csv
import gzip
import io
from collections import defaultdict, deque
from pathlib import Path

from verify_anchored_terminal_repairs import (
    archive_physical_case,
    capacities,
    canonical_marked,
    edge,
    marked_key,
    parse_edges,
    parse_marker,
    parse_tokens,
)
from verify_published_certificate import parse_certificate, read_certificate


HEADER = [
    "state",
    "tokens",
    "edges",
    "marker",
    "phase",
    "rank",
    "credit",
    "action",
    "outcome_index",
    "target",
    "drop",
    "cost",
    "tag",
]

SPECS = (
    (
        "8-8c-a",
        "anchored_terminal_8_8c_a.tsv.gz",
        "anchored_terminal_8_8c_a_closed.tsv.gz",
    ),
    (
        "8-8c-n",
        "anchored_terminal_8_8c_n.tsv.gz",
        "anchored_terminal_8_8c_n_closed.tsv.gz",
    ),
)


def read_rows(path: Path) -> list[dict[str, str]]:
    with gzip.open(path, "rt", encoding="ascii", newline="") as handle:
        reader = csv.DictReader(handle, delimiter="\t")
        if reader.fieldnames != HEADER:
            raise AssertionError(f"{path}: unexpected policy header")
        return list(reader)


def write_rows(path: Path, rows: list[dict[str, str]]) -> None:
    text = io.StringIO(newline="")
    writer = csv.DictWriter(text, fieldnames=HEADER, delimiter="\t", lineterminator="\n")
    writer.writeheader()
    writer.writerows(rows)
    payload = text.getvalue().encode("ascii")
    with path.open("wb") as raw:
        with gzip.GzipFile(filename="", mode="wb", fileobj=raw, mtime=0) as compressed:
            compressed.write(payload)


def compile_policy(
    rows: list[dict[str, str]], root_key: tuple
) -> tuple[list[dict[str, str]], dict[str, int]]:
    definitions = {}
    for row in rows:
        if not row["tokens"]:
            continue
        cycle, cursor, anchor = parse_marker(row["marker"])
        definitions[row["state"]] = canonical_marked(
            parse_tokens(row["tokens"]),
            parse_edges(row["edges"]),
            cycle,
            cursor,
            anchor,
            int(row["phase"]),
        )
    roots = [name for name, case in definitions.items() if marked_key(case) == root_key]
    if len(roots) != 1:
        raise AssertionError("raw policy does not have one archive root")
    terminals = [
        row["state"]
        for row in rows
        if row["action"] == "terminal" and row["marker"] == "cycle"
    ]
    if len(set(terminals)) != 1:
        raise AssertionError("raw policy does not have one unmarked terminal sink")
    terminal = terminals[0]

    rewritten: list[dict[str, str]] = []
    redirects = 0
    for original in rows:
        row = dict(original)
        if row["action"].startswith("observe:") and row["target"]:
            source = definitions[row["state"]]
            target = definitions[row["target"]]
            if (
                source.cursor >= 0
                and source.anchor >= 0
                and target.cursor >= 0
                and target.anchor == target.cursor
            ):
                row["target"] = terminal
                row["tag"] = "anchor-close"
                redirects += 1
        rewritten.append(row)

    # The raw bounded graph suppresses an anchor observation when the visible
    # suffix alone would form a partial cycle.  In the physical anchored scan,
    # the forgotten ghost prefix makes that outcome the full-cycle closure.
    # Add it explicitly whenever the retained anchor is a legal unused target
    # slot.  Existing closure rows are deduplicated below.
    synthetic_closures = 0
    first_row = {}
    for row in rewritten:
        first_row.setdefault(row["state"], row)
    for name, row in sorted(first_row.items()):
        if not row["action"].startswith("observe:"):
            continue
        source = definitions[name]
        endpoint = int(row["action"].split(":", 1)[1])
        if (
            source.cursor < 0
            or source.anchor < 0
            or source.cursor == source.anchor
            or endpoint == source.anchor
        ):
            continue
        room = capacities(source.base)
        joining = edge(endpoint, source.anchor)
        if (
            room.get(source.anchor, 0) <= 0
            or joining in source.base.edges
        ):
            continue
        closure = dict(row)
        closure["target"] = terminal
        closure["drop"] = "0"
        closure["cost"] = "0"
        closure["tag"] = "anchor-close"
        rewritten.append(closure)
        synthetic_closures += 1

    outgoing: dict[str, list[dict[str, str]]] = defaultdict(list)
    for row in rewritten:
        if row["action"] != "terminal":
            outgoing[row["state"]].append(row)
    reachable = {roots[0]}
    pending = deque([roots[0]])
    while pending:
        for row in outgoing.get(pending.popleft(), ()):
            target = row["target"]
            if target not in reachable:
                reachable.add(target)
                pending.append(target)

    kept = [row for row in rewritten if row["state"] in reachable]
    grouped: dict[str, list[dict[str, str]]] = defaultdict(list)
    for row in kept:
        grouped[row["state"]].append(row)
    compiled: list[dict[str, str]] = []
    deduplicated = 0
    for state in sorted(grouped, key=lambda value: int(value[1:])):
        state_rows = grouped[state]
        if state_rows[0]["action"] == "terminal":
            compiled.append(state_rows[0])
            continue
        unique: dict[tuple[str, str, str], dict[str, str]] = {}
        for row in state_rows:
            key = (row["target"], row["drop"], row["cost"])
            if key in unique:
                deduplicated += 1
                continue
            unique[key] = row
        for index, row in enumerate(unique.values()):
            row = dict(row)
            row["outcome_index"] = str(index)
            compiled.append(row)
    if any(
        row["action"] != "terminal" and row["target"] not in reachable
        for row in compiled
    ):
        raise AssertionError("compiled policy targets an unreachable state")
    return compiled, {
        "raw_states": len(definitions),
        "compiled_states": len(reachable),
        "anchor_closure_redirects": redirects,
        "synthetic_anchor_closures": synthetic_closures,
        "deduplicated_closures": deduplicated,
    }


def main() -> int:
    root = Path(__file__).resolve().parents[1]
    data = root / "data"
    archive = {
        case.name: case
        for case in parse_certificate(
            read_certificate(data / "published_18_11_certificate.txt.gz").decode("ascii")
        )
    }
    for leaf, raw_name, compiled_name in SPECS:
        physical_root = archive_physical_case(archive[leaf].states[0])
        compiled, summary = compile_policy(
            read_rows(data / raw_name), marked_key(physical_root)
        )
        write_rows(data / compiled_name, compiled)
        print(leaf, summary)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
