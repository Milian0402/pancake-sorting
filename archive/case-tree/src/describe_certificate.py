#!/usr/bin/env python3
"""Render a reveal-game certificate as a readable strategy table.

Groups the certified policy by state shape, prints each state's tokens,
declared edges, credit, chosen action, and outcome summary. The point is to
make machine-found strategies inspectable: the 1.8 certificate, for example,
shows the two-pending-target juggle in a dozen lines.
"""

from __future__ import annotations

import argparse
from collections import defaultdict
from pathlib import Path


def shape_of(tokens: str) -> str:
    parts = []
    for item in tokens.split(";"):
        if item == "g":
            parts.append("_")
        else:
            left, right = item.split(",")
            parts.append("S" if left == right else "B")
    return "".join(parts)


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("certificate")
    parser.add_argument("--max-states", type=int, default=200)
    args = parser.parse_args()

    rows_by_state: dict[str, list[dict]] = defaultdict(list)
    order: list[str] = []
    with Path(args.certificate).open() as handle:
        header = handle.readline().rstrip("\n").split("\t")
        for line in handle:
            row = dict(zip(header, line.rstrip("\n").split("\t")))
            if row["state"] not in rows_by_state:
                order.append(row["state"])
            rows_by_state[row["state"]].append(row)

    shown = 0
    for name in order:
        if shown >= args.max_states:
            print(f"... {len(order) - shown} more states")
            break
        rows = rows_by_state[name]
        first = rows[0]
        shape = shape_of(first["tokens"])
        edges = first["edges"] or "-"
        credit = first["credit"]
        action = first["action"]
        if action == "terminal":
            print(f"{name:>6} {shape:<12} edges {edges:<12} credit {credit:>6}  TERMINAL")
            shown += 1
            continue
        outcomes = ", ".join(
            f"{row['target']}({row['tag']},{'+' if int(row['drop']) > 0 else ''}{int(row['drop'])})"
            for row in rows
        )
        print(
            f"{name:>6} {shape:<12} edges {edges:<12} credit {credit:>6}  "
            f"{action:<12} -> {outcomes}"
        )
        shown += 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
