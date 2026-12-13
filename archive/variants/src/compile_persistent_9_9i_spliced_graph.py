#!/usr/bin/env python3
"""Splice the persistent 9-9i state machine into the full repaired graph.

The splice is fail-closed.  It retains a non-fine complement edge and an
unclassified-double-return fallback, so no hidden successor is removed merely
because the 286-mode realization theorem is not yet global.  The resulting
graph is expected to remain obstructed; its witness identifies the next exact
semantic theorem rather than re-reporting an undifferentiated hidden edge.
"""

from __future__ import annotations

import argparse
import csv
from fractions import Fraction
import json
from pathlib import Path
import subprocess
import sys
from typing import Iterable

from compile_persistent_9_9i_controller_fragment import (
    OBSERVATION_COST_MICRO,
    SCALE,
    load_cases,
    load_paths,
    path_vector,
)


SOURCE_CANDIDATES = ("source", "src", "from", "from_state", "tail")
TARGET_CANDIDATES = ("target", "dst", "to", "to_state", "head")
BASELINE_CANDIDATES = (
    "baseline_credit",
    "baseline",
    "published_surplus",
    "surplus",
    "L",
    "l",
)
EXPOSURE_CANDIDATES = (
    "exposure",
    "near_record_exposure",
    "R",
    "r",
)
CASE_CANDIDATES = ("case", "case_name", "leaf", "macro", "name")


def resolve_column(
    fields: list[str],
    candidates: Iterable[str],
    semantic: str,
) -> str:
    for candidate in candidates:
        if candidate in fields:
            return candidate
    lowered = {field.lower(): field for field in fields}
    for candidate in candidates:
        if candidate.lower() in lowered:
            return lowered[candidate.lower()]
    contains = [field for field in fields if semantic in field.lower()]
    if len(contains) == 1:
        return contains[0]
    raise ValueError(f"cannot identify {semantic} column in {fields}")


def fraction_text(value: Fraction) -> str:
    if value.denominator == 1:
        return str(value.numerator)
    return f"{value.numerator}/{value.denominator}"


def scaled(value: str) -> str:
    return fraction_text(SCALE * Fraction(value))


def macro_columns(rows: list[dict[str, str]], fields: list[str]) -> tuple[str, ...]:
    preferred = [field for field in CASE_CANDIDATES if field in fields]
    matching = [
        field
        for field in fields
        if any("9-9i" in row.get(field, "") for row in rows)
    ]
    ordered = preferred + [field for field in matching if field not in preferred]
    if not ordered:
        raise ValueError("no graph column identifies the 9-9i macro")
    return tuple(ordered)


def is_9_9i(row: dict[str, str], columns: tuple[str, ...]) -> bool:
    return any("9-9i" in row.get(column, "") for column in columns)


def clone_row(
    template: dict[str, str],
    *,
    source_column: str,
    target_column: str,
    baseline_column: str,
    exposure_column: str,
    source: str,
    target: str,
    baseline_micro: int,
    exposure_micro: int,
    tag: str,
    zero_rank_before: str = "",
    zero_rank_after: str = "",
) -> dict[str, str]:
    row = dict(template)
    row[source_column] = source
    row[target_column] = target
    row[baseline_column] = str(baseline_micro)
    row[exposure_column] = str(exposure_micro)
    row["splice_tag"] = tag
    row["zero_rank_before"] = zero_rank_before
    row["zero_rank_after"] = zero_rank_after
    return row


def compile_splice(
    base_graph: Path,
    output: Path,
    summary_path: Path,
    data_dir: Path,
) -> dict[str, object]:
    with base_graph.open(newline="") as handle:
        reader = csv.DictReader(handle, delimiter="\t")
        if reader.fieldnames is None:
            raise ValueError("ratio graph has no header")
        original_fields = list(reader.fieldnames)
        rows = [dict(row) for row in reader]

    source_column = resolve_column(original_fields, SOURCE_CANDIDATES, "source")
    target_column = resolve_column(original_fields, TARGET_CANDIDATES, "target")
    baseline_column = resolve_column(
        original_fields, BASELINE_CANDIDATES, "baseline"
    )
    exposure_column = resolve_column(
        original_fields, EXPOSURE_CANDIDATES, "exposure"
    )
    identifying_columns = macro_columns(rows, original_fields)

    self_returns = [
        row
        for row in rows
        if is_9_9i(row, identifying_columns)
        and row[source_column] == row[target_column]
    ]
    if not self_returns:
        raise AssertionError("full repaired graph has no 9-9i self-return")
    source_states = {row[source_column] for row in self_returns}
    if len(source_states) != 1:
        raise AssertionError("9-9i self-returns have multiple source states")
    case_9 = next(iter(source_states))

    for row in rows:
        row[baseline_column] = scaled(row[baseline_column])
        row[exposure_column] = scaled(row[exposure_column])
        row["splice_tag"] = "base"
        row["zero_rank_before"] = ""
        row["zero_rank_after"] = ""
    for row in self_returns:
        if Fraction(row[baseline_column]) != 0:
            raise AssertionError("9-9i self-return has nonzero baseline credit")
        if Fraction(row[exposure_column]) != 11 * SCALE:
            raise AssertionError("9-9i self-return exposure changed")
        row["splice_tag"] = "9-9i-nonfine-complement"

    original_states = sorted(
        {row[source_column] for row in rows}
        | {row[target_column] for row in rows}
    )
    if len(original_states) != 9:
        raise AssertionError(
            f"repaired root graph no longer has nine states: {original_states}"
        )

    template = self_returns[0]
    marker = f"{case_9}@9-9i-return-1"
    added: list[dict[str, str]] = []
    added.append(
        clone_row(
            template,
            source_column=source_column,
            target_column=target_column,
            baseline_column=baseline_column,
            exposure_column=exposure_column,
            source=case_9,
            target=marker,
            baseline_micro=0,
            exposure_micro=11 * SCALE,
            tag="9-9i-first-fine-return",
        )
    )

    outgoing_case_9 = [row for row in rows if row[source_column] == case_9]
    for index, row in enumerate(outgoing_case_9):
        if row in self_returns:
            added.append(
                clone_row(
                    row,
                    source_column=source_column,
                    target_column=target_column,
                    baseline_column=baseline_column,
                    exposure_column=exposure_column,
                    source=marker,
                    target=case_9,
                    baseline_micro=0,
                    exposure_micro=11 * SCALE,
                    tag=f"9-9i-second-nonfine-complement-{index}",
                )
            )
            continue
        copied = dict(row)
        copied[source_column] = marker
        copied["splice_tag"] = f"clear-return-marker-{index}"
        added.append(copied)

    modes = load_cases(data_dir / "persistent_9_9i_two_return_modes.tsv")
    fixed = load_paths(data_dir / "persistent_9_9i_two_return_fixed_paths.tsv")
    observed_cases = load_cases(
        data_dir / "persistent_9_9i_two_return_observed_cases.tsv"
    )
    observed_paths = load_paths(
        data_dir / "persistent_9_9i_two_return_observed_paths.tsv"
    )
    if len(modes) != 286 or len(fixed) != 279 or len(observed_paths) != 191:
        raise AssertionError("persistent certificate counts changed")

    for mode_id in sorted(modes):
        added.append(
            clone_row(
                template,
                source_column=source_column,
                target_column=target_column,
                baseline_column=baseline_column,
                exposure_column=exposure_column,
                source=marker,
                target=mode_id,
                baseline_micro=0,
                exposure_micro=11 * SCALE,
                tag=f"9-9i-second-fine-return:{mode_id}",
            )
        )
    added.append(
        clone_row(
            template,
            source_column=source_column,
            target_column=target_column,
            baseline_column=baseline_column,
            exposure_column=exposure_column,
            source=marker,
            target=case_9,
            baseline_micro=0,
            exposure_micro=11 * SCALE,
            tag="9-9i-unclassified-double-return-open",
        )
    )

    for mode_id, (_depth, cuts) in sorted(fixed.items()):
        _parents, tokens, edges = modes[mode_id]
        vector = path_vector(tokens, edges, cuts)
        for target in original_states:
            added.append(
                clone_row(
                    template,
                    source_column=source_column,
                    target_column=target_column,
                    baseline_column=baseline_column,
                    exposure_column=exposure_column,
                    source=mode_id,
                    target=target,
                    baseline_micro=SCALE * int(vector["baseline_credit"]),
                    exposure_micro=SCALE * int(vector["exposure"]),
                    tag=f"9-9i-fixed-continuation:{mode_id}:{target}",
                )
            )

    observation_parents: dict[str, str] = {}
    for child_id, (parent, _tokens, _edges) in observed_cases.items():
        mode_id = parent.split("@e", 1)[0]
        observation_parents[child_id] = mode_id
        added.append(
            clone_row(
                template,
                source_column=source_column,
                target_column=target_column,
                baseline_column=baseline_column,
                exposure_column=exposure_column,
                source=mode_id,
                target=child_id,
                baseline_micro=0,
                exposure_micro=OBSERVATION_COST_MICRO,
                tag=f"9-9i-observation:{child_id}",
                zero_rank_before="1",
                zero_rank_after="0",
            )
        )
    for child_id, (_depth, cuts) in sorted(observed_paths.items()):
        _parent, tokens, edges = observed_cases[child_id]
        vector = path_vector(tokens, edges, cuts)
        for target in original_states:
            added.append(
                clone_row(
                    template,
                    source_column=source_column,
                    target_column=target_column,
                    baseline_column=baseline_column,
                    exposure_column=exposure_column,
                    source=child_id,
                    target=target,
                    baseline_micro=SCALE * int(vector["baseline_credit"]),
                    exposure_micro=SCALE * int(vector["exposure"]),
                    tag=f"9-9i-observed-continuation:{child_id}:{target}",
                )
            )

    fields = original_fields + [
        field
        for field in ("splice_tag", "zero_rank_before", "zero_rank_after")
        if field not in original_fields
    ]
    output.parent.mkdir(parents=True, exist_ok=True)
    with output.open("w", newline="") as handle:
        writer = csv.DictWriter(
            handle,
            fieldnames=fields,
            delimiter="\t",
            lineterminator="\n",
        )
        writer.writeheader()
        writer.writerows(rows + added)

    summary = {
        "schema": "persistent-9-9i-spliced-ratio-graph-v1",
        "scale": SCALE,
        "base_edges": len(rows),
        "added_edges": len(added),
        "total_edges": len(rows) + len(added),
        "base_states": original_states,
        "case_9_state": case_9,
        "marker_state": marker,
        "self_return_rows": len(self_returns),
        "marker_outgoing_copies": len(outgoing_case_9),
        "double_return_modes": len(modes),
        "fixed_modes": len(fixed),
        "observed_children": len(observed_paths),
        "fail_closed_open_edges": [
            "9-9i-nonfine-complement",
            "9-9i-unclassified-double-return-open",
        ],
        "column_map": {
            "source": source_column,
            "target": target_column,
            "baseline": baseline_column,
            "exposure": exposure_column,
            "macro_identifiers": list(identifying_columns),
        },
        "complete_controller": False,
        "record_claim": False,
    }
    summary_path.write_text(
        json.dumps(summary, indent=2, sort_keys=True) + "\n",
        encoding="utf-8",
    )
    return summary


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--base-graph", type=Path)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--summary-out", type=Path, required=True)
    parser.add_argument("--data-dir", type=Path, default=Path("data"))
    args = parser.parse_args()

    root = Path(__file__).resolve().parents[1]
    base_graph = args.base_graph
    if base_graph is None:
        base_graph = args.output.with_name("repaired_root_case_graph.base.tsv")
        exact = args.output.with_name("repaired_exact_frontier.base.tsv")
        subprocess.run(
            [
                sys.executable,
                "src/compile_repaired_root_case_ratio_graph.py",
                "--graph-out",
                str(base_graph),
                "--exact-subgraph-out",
                str(exact),
            ],
            cwd=root,
            check=True,
        )
    summary = compile_splice(
        base_graph.resolve(),
        args.output.resolve(),
        args.summary_out.resolve(),
        (root / args.data_dir).resolve()
        if not args.data_dir.is_absolute()
        else args.data_dir.resolve(),
    )
    print(
        f"base_edges={summary['base_edges']} added_edges={summary['added_edges']} "
        f"total_edges={summary['total_edges']} "
        f"open_edges={len(summary['fail_closed_open_edges'])}"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
