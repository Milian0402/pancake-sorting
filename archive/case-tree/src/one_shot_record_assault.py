#!/usr/bin/env python3
"""Run a fail-closed, whole-control assault on the published 18/11 tree.

The published tree is the intended control. A target counts only when:

1. the archived 2,296 macros replay;
2. the independent coverage and forward gates both close;
3. every leaf that fails the target weights receives a replacement macro;
4. every replacement is independently replayed from the exact symbolic state.

The native search is exact inside the fixed object-boundary, no-splitting leaf
calculus. `holds` therefore refutes a pure leaf swap at the supplied weights,
not every possible expansion or block-splitting proof. Resource limits are
reported as unresolved and never converted into impossibility claims.

The coverage gate now closes a constructed maximal-run-endpoint observation
language, including every reconstructed coordinate, parent-derived marginal,
known-role support and fresh bond matching. An ordinary run may therefore
start native leaf search. A complete leaf-replacement result remains a
candidate until concrete cut lifting, spectator stability, successor
congruence, induction and termination are independently checked. Skipping the
control checks is for bounded leaf experiments only.
"""

from __future__ import annotations

import argparse
import csv
import json
import os
import subprocess
import sys
import tempfile
from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path
from typing import Iterable, Sequence

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))

from verify_published_certificate import (  # noqa: E402
    Case,
    adjacent_labels,
    parse_certificate,
    read_certificate,
)


@dataclass(frozen=True)
class SearchRow:
    name: str
    status: str
    depth: int
    cuts: tuple[int, ...]
    nodes: int
    states: int
    ceiling: int
    seconds: float


def is_gap(obj: str) -> bool:
    return obj == "_"


def is_singleton(obj: str) -> bool:
    return len(obj) == 1 and obj.isupper()


def reverse_object(obj: str) -> str:
    return obj if is_gap(obj) else obj[::-1]


def exposed_left(obj: str) -> str:
    return obj[0] if obj and obj[0].isupper() else ""


def exposed_right(obj: str) -> str:
    return obj[-1] if obj and obj[-1].isupper() else ""


def state_objects(state: str) -> list[str]:
    return state.replace("|", " ").split()


def object_counts(objects: Iterable[str]) -> tuple[int, int]:
    singletons = blocks = 0
    for obj in objects:
        if is_gap(obj):
            continue
        if is_singleton(obj):
            singletons += 1
        else:
            blocks += 1
    return singletons, blocks


def contract(objects: list[str]) -> list[str]:
    """Greedily perform the certificate's exposed-end contractions."""
    while True:
        for index in range(len(objects) - 1):
            left, right = objects[index], objects[index + 1]
            if is_gap(left) or is_gap(right):
                continue
            if not adjacent_labels(exposed_right(left), exposed_left(right)):
                continue
            objects = (
                objects[:index]
                + [left + "~" + right]
                + objects[index + 2 :]
            )
            break
        else:
            return objects


def replay_cuts(initial: str, cuts: Sequence[int]) -> tuple[int, int, list[str]]:
    objects = state_objects(initial)
    initial_singletons, initial_blocks = object_counts(objects)
    for step, cut in enumerate(cuts, 1):
        if cut < 1 or cut > len(objects):
            raise ValueError(
                f"flip {step}: cut {cut} outside 1..{len(objects)}"
            )
        objects = [reverse_object(obj) for obj in reversed(objects[:cut])] + objects[cut:]
        objects = contract(objects)
    final_singletons, final_blocks = object_counts(objects)
    return (
        final_singletons - initial_singletons,
        final_blocks - initial_blocks,
        objects,
    )


def drop_for(
    delta_singletons: int,
    delta_blocks: int,
    *,
    singleton: int,
    block: int,
) -> int:
    return -singleton * delta_singletons - block * delta_blocks


def case_pays(case: Case, *, singleton: int, block: int, flip_cost: int) -> bool:
    return drop_for(
        case.delta_singletons,
        case.delta_blocks,
        singleton=singleton,
        block=block,
    ) >= flip_cost * case.flips


def coefficient(singleton: int, block: int, flip_cost: int) -> Fraction:
    return max(
        Fraction(singleton, flip_cost),
        Fraction(block, 2 * flip_cost),
    )


def classify_target_verdict(
    *,
    invalid: int,
    holds: int,
    resource_limits: int,
    cracked: int,
    failing: int,
    target: Fraction,
) -> str:
    """Keep local search completion separate from a theorem claim."""
    if invalid:
        return "invalid"
    if holds:
        return "fixed_leaf_calculus_refuted"
    if resource_limits:
        return "unresolved"
    if cracked != failing:
        return "invalid"
    if target < Fraction(18, 11):
        return "candidate_replacements_complete"
    return "closed_target"


def run_control_checks() -> None:
    environment = dict(os.environ, PYTHONHASHSEED="0")
    commands = [
        [
            sys.executable,
            "src/verify_published_certificate.py",
            "data/published_18_11_certificate.txt.gz",
        ],
        [sys.executable, "src/audit_full_coverage.py"],
        [sys.executable, "src/audit_forward_pass.py"],
    ]
    for command in commands:
        subprocess.run(command, cwd=ROOT, env=environment, check=True)


def parse_search_output(text: str) -> dict[str, SearchRow]:
    rows: dict[str, SearchRow] = {}
    for line_number, line in enumerate(text.splitlines(), 1):
        if not line.strip():
            continue
        fields = line.split("\t")
        if len(fields) != 8:
            raise ValueError(
                f"search output line {line_number}: expected 8 fields, "
                f"got {len(fields)}"
            )
        name, status, depth_text, cuts_text, nodes, states, ceiling, seconds = fields
        if name in rows:
            raise ValueError(f"duplicate search result for {name}")
        cuts = () if cuts_text == "-" else tuple(map(int, cuts_text.split(",")))
        depth = int(depth_text)
        if status == "cracked" and depth != len(cuts):
            raise ValueError(f"{name}: depth {depth} disagrees with cuts {cuts}")
        rows[name] = SearchRow(
            name=name,
            status=status,
            depth=depth,
            cuts=cuts,
            nodes=int(nodes),
            states=int(states),
            ceiling=int(ceiling),
            seconds=float(seconds),
        )
    return rows


def verify_replacement(
    case: Case,
    row: SearchRow,
    *,
    singleton: int,
    block: int,
    flip_cost: int,
) -> dict[str, object]:
    if row.status != "cracked":
        raise ValueError(f"{case.name}: cannot verify status {row.status}")
    delta_singletons, delta_blocks, final = replay_cuts(case.states[0], row.cuts)
    drop = drop_for(
        delta_singletons,
        delta_blocks,
        singleton=singleton,
        block=block,
    )
    if drop < flip_cost * len(row.cuts):
        raise ValueError(
            f"{case.name}: replacement drop {drop} does not pay "
            f"{flip_cost * len(row.cuts)}"
        )
    initial_count = sum(not is_gap(obj) for obj in state_objects(case.states[0]))
    final_count = sum(not is_gap(obj) for obj in final)
    if final_count >= initial_count:
        raise ValueError(f"{case.name}: replacement makes no component progress")
    return {
        "delta_singletons": delta_singletons,
        "delta_blocks": delta_blocks,
        "flips": len(row.cuts),
        "drop": drop,
        "final": " ".join(final),
    }


def write_results(path: Path, rows: Sequence[dict[str, object]]) -> None:
    fields = [
        "name",
        "status",
        "depth",
        "cuts",
        "nodes",
        "states",
        "ceiling",
        "seconds",
        "delta_singletons",
        "delta_blocks",
        "drop",
        "final",
    ]
    with path.open("w", newline="", encoding="utf-8") as handle:
        writer = csv.DictWriter(
            handle, fieldnames=fields, delimiter="\t", lineterminator="\n"
        )
        writer.writeheader()
        writer.writerows(rows)


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--searcher", type=Path, required=True)
    parser.add_argument("--singleton", type=int, default=13)
    parser.add_argument("--block", type=int, default=18)
    parser.add_argument("--flip-cost", type=int, default=8)
    parser.add_argument("--table-mb", type=int, default=1024)
    parser.add_argument("--seconds-per-case", type=int, default=600)
    parser.add_argument(
        "--results",
        type=Path,
        default=ROOT / "data" / "one_shot_leaf_control.tsv",
    )
    parser.add_argument("--report", type=Path)
    parser.add_argument("--skip-control-checks", action="store_true")
    args = parser.parse_args()

    for value in (args.singleton, args.block, args.flip_cost):
        if value <= 0:
            parser.error("weights must be positive")
    if not args.skip_control_checks:
        run_control_checks()

    certificate = ROOT / "data" / "published_18_11_certificate.txt.gz"
    cases = parse_certificate(read_certificate(certificate).decode("ascii"))
    failing = [
        case
        for case in cases
        if not case_pays(
            case,
            singleton=args.singleton,
            block=args.block,
            flip_cost=args.flip_cost,
        )
    ]

    with tempfile.TemporaryDirectory() as temporary:
        input_path = Path(temporary) / "failing.tsv"
        with input_path.open("w", encoding="utf-8") as handle:
            for case in failing:
                handle.write(f"{case.name}\t{case.states[0]}\n")
        command = [
            str(args.searcher),
            str(input_path),
            str(args.singleton),
            str(args.block),
            str(args.flip_cost),
            str(args.table_mb),
            str(args.seconds_per_case),
        ]
        completed = subprocess.run(
            command, check=True, capture_output=True, text=True
        )
    searched = parse_search_output(completed.stdout)
    expected = {case.name for case in failing}
    missing = expected - searched.keys()
    extra = searched.keys() - expected
    if missing or extra:
        raise ValueError(
            f"search result mismatch: missing={sorted(missing)}, "
            f"extra={sorted(extra)}"
        )

    output_rows: list[dict[str, object]] = []
    cracked = holds = resource_limits = invalid = 0
    for case in failing:
        row = searched[case.name]
        record: dict[str, object] = {
            "name": row.name,
            "status": row.status,
            "depth": row.depth,
            "cuts": ",".join(map(str, row.cuts)) if row.cuts else "-",
            "nodes": row.nodes,
            "states": row.states,
            "ceiling": row.ceiling,
            "seconds": row.seconds,
            "delta_singletons": "",
            "delta_blocks": "",
            "drop": "",
            "final": "",
        }
        if row.status == "cracked":
            record.update(
                verify_replacement(
                    case,
                    row,
                    singleton=args.singleton,
                    block=args.block,
                    flip_cost=args.flip_cost,
                )
            )
            cracked += 1
        elif row.status == "holds":
            holds += 1
        elif row.status == "resource_limit":
            resource_limits += 1
        else:
            invalid += 1
        output_rows.append(record)
    write_results(args.results, output_rows)

    target = coefficient(args.singleton, args.block, args.flip_cost)
    verdict = classify_target_verdict(
        invalid=invalid,
        holds=holds,
        resource_limits=resource_limits,
        cracked=cracked,
        failing=len(failing),
        target=target,
    )

    report = {
        "control": {
            "published_leaves": len(cases),
            "control_ratio": "18/11",
            "control_checks_run": not args.skip_control_checks,
            "observation_schema_closed": not args.skip_control_checks,
            "concrete_lifting_complete": False,
        },
        "target": {
            "weights": [args.singleton, args.block, args.flip_cost],
            "coefficient": f"{target.numerator}/{target.denominator}",
            "coefficient_decimal": float(target),
            "beats_18_11": target < Fraction(18, 11),
        },
        "leaves": {
            "already_paying": len(cases) - len(failing),
            "searched": len(failing),
            "cracked_and_replayed": cracked,
            "exact_holds": holds,
            "resource_limits": resource_limits,
            "invalid": invalid,
        },
        "verdict": verdict,
        "theorem_claimed": False,
        "remaining_theorem_gates": [
            "concrete prefix-cut lifting",
            "spectator-stable outcomes",
            "successor congruence",
            "typed induction",
            "zero-flip termination",
            "exact recurrent ratio verification",
        ],
        "results": str(args.results),
    }
    rendered = json.dumps(report, indent=2, sort_keys=True)
    print(rendered)
    if args.report:
        args.report.write_text(rendered + "\n", encoding="utf-8")
    return 0 if verdict in {
        "candidate_replacements_complete",
        "closed_target",
        "fixed_leaf_calculus_refuted",
    } else 1


if __name__ == "__main__":
    raise SystemExit(main())
