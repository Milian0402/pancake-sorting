#!/usr/bin/env python3
"""Independently verify the persistent 9-9i splice into the repaired graph."""

from __future__ import annotations

import argparse
from collections import Counter, defaultdict
import csv
from fractions import Fraction
import json
from pathlib import Path

from verify_persistent_9_9i_universe import (
    OBSERVATION_COST_MICRO,
    SCALE,
    audit_path,
    load_case_rows,
    load_path_rows,
)


RETURN_EXPOSURE_MICRO = 11 * SCALE
EXPECTED_BASE_EDGES = 18_280
EXPECTED_MODES = 286
EXPECTED_FIXED = 279
EXPECTED_OBSERVED = 191


def read_graph(path: Path) -> tuple[list[str], list[dict[str, str]]]:
    with path.open(newline="") as handle:
        reader = csv.DictReader(handle, delimiter="\t")
        if reader.fieldnames is None:
            raise ValueError(f"graph {path} has no header")
        return list(reader.fieldnames), [dict(row) for row in reader]


def scaled_text(value: str) -> str:
    result = SCALE * Fraction(value)
    if result.denominator == 1:
        return str(result.numerator)
    return f"{result.numerator}/{result.denominator}"


def verify(
    base_graph: Path,
    spliced_graph: Path,
    summary_path: Path,
    data_dir: Path,
) -> dict[str, object]:
    base_fields, base_rows = read_graph(base_graph)
    splice_fields, splice_rows = read_graph(spliced_graph)
    summary = json.loads(summary_path.read_text(encoding="utf-8"))
    if summary.get("schema") != "persistent-9-9i-spliced-ratio-graph-v1":
        raise AssertionError("unknown splice summary schema")
    if summary.get("complete_controller") is not False:
        raise AssertionError("spliced graph is incorrectly marked complete")
    if summary.get("record_claim") is not False:
        raise AssertionError("spliced graph is incorrectly marked as a record claim")
    if len(base_rows) != EXPECTED_BASE_EDGES:
        raise AssertionError(f"base repaired graph changed: {len(base_rows)}")
    if len(splice_rows) != summary["total_edges"]:
        raise AssertionError("spliced graph edge count disagrees with summary")
    if summary["base_edges"] != len(base_rows):
        raise AssertionError("summary base edge count changed")
    if summary["added_edges"] != len(splice_rows) - len(base_rows):
        raise AssertionError("summary added edge count changed")

    columns = summary["column_map"]
    source = columns["source"]
    target = columns["target"]
    baseline = columns["baseline"]
    exposure = columns["exposure"]
    for column in (source, target, baseline, exposure):
        if column not in base_fields or column not in splice_fields:
            raise AssertionError(f"missing graph column {column}")
    for column in ("splice_tag", "zero_rank_before", "zero_rank_after"):
        if column not in splice_fields:
            raise AssertionError(f"missing splice column {column}")

    for index, base in enumerate(base_rows):
        spliced = splice_rows[index]
        for field in base_fields:
            expected = base[field]
            if field == baseline or field == exposure:
                expected = scaled_text(expected)
            if spliced[field] != expected:
                raise AssertionError(
                    f"base edge {index} changed {field}: "
                    f"{spliced[field]!r} != {expected!r}"
                )
        expected_tag = (
            "9-9i-nonfine-complement"
            if spliced["splice_tag"] == "9-9i-nonfine-complement"
            else "base"
        )
        if spliced["splice_tag"] != expected_tag:
            raise AssertionError(f"base edge {index} has unexpected splice tag")

    base_states = sorted(
        {row[source] for row in base_rows} | {row[target] for row in base_rows}
    )
    if base_states != summary["base_states"] or len(base_states) != 9:
        raise AssertionError("base state universe changed")
    case_9 = summary["case_9_state"]
    marker = summary["marker_state"]

    tagged: dict[str, list[dict[str, str]]] = defaultdict(list)
    for row in splice_rows:
        tagged[row["splice_tag"]].append(row)

    nonfine = tagged.get("9-9i-nonfine-complement", [])
    if len(nonfine) != summary["self_return_rows"] or not nonfine:
        raise AssertionError("non-fine complement count changed")
    for row in nonfine:
        if row[source] != case_9 or row[target] != case_9:
            raise AssertionError("non-fine complement is not a case-9 self-loop")
        if Fraction(row[baseline]) != 0:
            raise AssertionError("non-fine complement has baseline credit")
        if Fraction(row[exposure]) != RETURN_EXPOSURE_MICRO:
            raise AssertionError("non-fine complement exposure changed")

    first = tagged.get("9-9i-first-fine-return", [])
    if len(first) != 1:
        raise AssertionError("first fine return edge is not unique")
    if first[0][source] != case_9 or first[0][target] != marker:
        raise AssertionError("first fine return has wrong states")
    if Fraction(first[0][baseline]) != 0 or Fraction(first[0][exposure]) != RETURN_EXPOSURE_MICRO:
        raise AssertionError("first fine return vector changed")

    second_fine = [
        row
        for row in splice_rows
        if row["splice_tag"].startswith("9-9i-second-fine-return:")
    ]
    if len(second_fine) != EXPECTED_MODES:
        raise AssertionError("second fine return does not cover 286 modes")
    mode_targets = {row[target] for row in second_fine}
    expected_mode_ids = {f"exact-double-{index}" for index in range(EXPECTED_MODES)}
    if mode_targets != expected_mode_ids:
        raise AssertionError("second fine return mode targets changed")
    for row in second_fine:
        if row[source] != marker:
            raise AssertionError("second fine return has wrong source")
        if Fraction(row[baseline]) != 0 or Fraction(row[exposure]) != RETURN_EXPOSURE_MICRO:
            raise AssertionError("second fine return vector changed")

    fallback = tagged.get("9-9i-unclassified-double-return-open", [])
    if len(fallback) != 1:
        raise AssertionError("unclassified double-return fallback is not unique")
    if fallback[0][source] != marker or fallback[0][target] != case_9:
        raise AssertionError("unclassified fallback has wrong states")
    if Fraction(fallback[0][baseline]) != 0 or Fraction(fallback[0][exposure]) != RETURN_EXPOSURE_MICRO:
        raise AssertionError("unclassified fallback vector changed")

    marker_copies = [
        row
        for row in splice_rows
        if row["splice_tag"].startswith("clear-return-marker-")
        or row["splice_tag"].startswith("9-9i-second-nonfine-complement-")
    ]
    outgoing_case_9 = [row for row in base_rows if row[source] == case_9]
    if len(marker_copies) != len(outgoing_case_9):
        raise AssertionError("one-return state does not conservatively copy case-9 actions")
    if any(row[source] != marker for row in marker_copies):
        raise AssertionError("marker-copy edge has wrong source")

    modes = load_case_rows(data_dir / "persistent_9_9i_two_return_modes.tsv")
    fixed = load_path_rows(data_dir / "persistent_9_9i_two_return_fixed_paths.tsv")
    observed_cases = load_case_rows(
        data_dir / "persistent_9_9i_two_return_observed_cases.tsv"
    )
    observed_paths = load_path_rows(
        data_dir / "persistent_9_9i_two_return_observed_paths.tsv"
    )
    if len(modes) != EXPECTED_MODES or len(fixed) != EXPECTED_FIXED:
        raise AssertionError("certificate mode counts changed")
    if len(observed_cases) != EXPECTED_OBSERVED or set(observed_cases) != set(observed_paths):
        raise AssertionError("observation certificate count changed")

    fixed_rows = [
        row
        for row in splice_rows
        if row["splice_tag"].startswith("9-9i-fixed-continuation:")
    ]
    if len(fixed_rows) != EXPECTED_FIXED * len(base_states):
        raise AssertionError("fixed continuation target product changed")
    fixed_product: Counter[tuple[str, str]] = Counter()
    for row in fixed_rows:
        _prefix, mode_id, declared_target = row["splice_tag"].split(":", 2)
        if row[source] != mode_id or row[target] != declared_target:
            raise AssertionError("fixed continuation tag disagrees with states")
        if declared_target not in base_states:
            raise AssertionError("fixed continuation has a non-root target")
        audit = audit_path(modes[mode_id][1], fixed[mode_id][1])
        if Fraction(row[baseline]) != SCALE * audit.baseline_credit:
            raise AssertionError(f"fixed continuation {mode_id} has wrong baseline")
        if Fraction(row[exposure]) != SCALE * audit.exposure:
            raise AssertionError(f"fixed continuation {mode_id} has wrong exposure")
        fixed_product[(mode_id, declared_target)] += 1
    if any(count != 1 for count in fixed_product.values()):
        raise AssertionError("duplicate fixed continuation target")
    if len(fixed_product) != EXPECTED_FIXED * len(base_states):
        raise AssertionError("fixed continuation target product is incomplete")

    observations = [
        row
        for row in splice_rows
        if row["splice_tag"].startswith("9-9i-observation:")
    ]
    if len(observations) != EXPECTED_OBSERVED:
        raise AssertionError("observation edge count changed")
    for row in observations:
        child_id = row["splice_tag"].split(":", 1)[1]
        parent = observed_cases[child_id][0].split("@e", 1)[0]
        if row[source] != parent or row[target] != child_id:
            raise AssertionError("observation edge has wrong states")
        if Fraction(row[baseline]) != 0 or Fraction(row[exposure]) != OBSERVATION_COST_MICRO:
            raise AssertionError("observation charge changed")
        if not int(row["zero_rank_after"]) < int(row["zero_rank_before"]):
            raise AssertionError("observation edge does not lower zero rank")

    observed_rows = [
        row
        for row in splice_rows
        if row["splice_tag"].startswith("9-9i-observed-continuation:")
    ]
    if len(observed_rows) != EXPECTED_OBSERVED * len(base_states):
        raise AssertionError("observed continuation target product changed")
    observed_product: Counter[tuple[str, str]] = Counter()
    for row in observed_rows:
        _prefix, child_id, declared_target = row["splice_tag"].split(":", 2)
        if row[source] != child_id or row[target] != declared_target:
            raise AssertionError("observed continuation tag disagrees with states")
        audit = audit_path(observed_cases[child_id][1], observed_paths[child_id][1])
        if Fraction(row[baseline]) != SCALE * audit.baseline_credit:
            raise AssertionError(f"observed continuation {child_id} has wrong baseline")
        if Fraction(row[exposure]) != SCALE * audit.exposure:
            raise AssertionError(f"observed continuation {child_id} has wrong exposure")
        observed_product[(child_id, declared_target)] += 1
    if any(count != 1 for count in observed_product.values()):
        raise AssertionError("duplicate observed continuation target")
    if len(observed_product) != EXPECTED_OBSERVED * len(base_states):
        raise AssertionError("observed continuation target product is incomplete")

    open_tags = set(summary["fail_closed_open_edges"])
    if open_tags != {
        "9-9i-nonfine-complement",
        "9-9i-unclassified-double-return-open",
    }:
        raise AssertionError("fail-closed edge set changed")

    blocker = min(
        nonfine,
        key=lambda row: (
            Fraction(row[baseline]),
            -Fraction(row[exposure]),
        ),
    )
    return {
        "schema": "persistent-9-9i-spliced-ratio-graph-verification-v1",
        "base_edges": len(base_rows),
        "added_edges": len(splice_rows) - len(base_rows),
        "total_edges": len(splice_rows),
        "base_states": len(base_states),
        "modes": len(modes),
        "fixed_target_edges": len(fixed_rows),
        "observation_edges": len(observations),
        "observed_target_edges": len(observed_rows),
        "zero_flip_rank_verified": True,
        "explicit_blocker": {
            "tag": blocker["splice_tag"],
            "source": blocker[source],
            "target": blocker[target],
            "baseline_credit_micro": int(Fraction(blocker[baseline])),
            "exposure_micro": int(Fraction(blocker[exposure])),
            "baseline_credit": 0,
            "exposure": 11,
            "cycle_length": 1,
        },
        "complete_controller": False,
        "record_claim": False,
    }


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("base_graph", type=Path)
    parser.add_argument("spliced_graph", type=Path)
    parser.add_argument("summary", type=Path)
    parser.add_argument("--data-dir", type=Path, default=Path("data"))
    parser.add_argument("--json-out", type=Path)
    args = parser.parse_args()
    report = verify(
        args.base_graph,
        args.spliced_graph,
        args.summary,
        args.data_dir,
    )
    if args.json_out is not None:
        args.json_out.write_text(
            json.dumps(report, indent=2, sort_keys=True) + "\n",
            encoding="utf-8",
        )
    blocker = report["explicit_blocker"]
    print(
        f"base_edges={report['base_edges']} added_edges={report['added_edges']} "
        f"total_edges={report['total_edges']} "
        f"blocker={blocker['tag']} "
        f"L={blocker['baseline_credit']} R={blocker['exposure']}"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
