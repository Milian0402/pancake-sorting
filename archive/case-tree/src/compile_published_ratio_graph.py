#!/usr/bin/env python3
"""Compile the published controller into its sound one-mode ratio graph.

After every archived physical macro, the published algorithm returns to the
universal nine-case dispatch. Treating that dispatch as one recurrent mode and
every physical leaf as one adversarial outcome is therefore complete and
sound. It is deliberately coarse: a failed near-record ratio gate proves that
this quotient loses necessary state, not that every finer controller fails.
"""
from __future__ import annotations

import argparse
import csv
import json
from collections import Counter
from dataclasses import asdict, dataclass
from pathlib import Path
from typing import Any

from audit_surplus_successor import classify_successor_case
from compile_published_controller import compile_controller

ROOT_MODE = "published-root"
EXPECTED_PHYSICAL_LEAVES = 2_295
EXPECTED_TIGHT_LEAVES = 558
EXPECTED_POSITIVE_EXPOSURE_TIGHT_LEAVES = 308
EXPECTED_TIGHT_EXIT_TOP_CENSUS = {"anonymous_gap": 491, "singleton": 67}
EXPECTED_TIGHT_ROOT_CASE_EVIDENCE = {"none": 491, "1": 64, "2": 1, "3": 2}


@dataclass(frozen=True, slots=True)
class RatioGraphRow:
    source: str
    target: str
    action: str
    outcome_id: str
    leaf_name: str
    initial_state: str
    final_state: str
    visible_root_case_evidence: str
    delta_blocks: int
    delta_singletons: int
    flips: int
    published_surplus: int
    exposure: int


def published_surplus(leaf: dict[str, Any]) -> int:
    return -(
        24 * int(leaf["delta_blocks"])
        + 18 * int(leaf["delta_singletons"])
        + 11 * int(leaf["flips"])
    )


def exposure(leaf: dict[str, Any]) -> int:
    return -int(leaf["delta_singletons"]) - 5 * int(leaf["delta_blocks"])


def exit_top_visibility(state: str) -> str:
    top = state.replace("|", " ").split()[0]
    if top == "_":
        return "anonymous_gap"
    if "~" in top or "*" in top:
        return "block"
    return "singleton"


def visible_root_case_evidence(state: str) -> str:
    objects = tuple(state.replace("|", " ").split())
    cases = sorted(classify_successor_case(objects))
    if len(cases) > 1:
        raise ValueError(f"ambiguous visible root-case evidence: {cases}")
    return cases[0] if cases else ""


def compile_ratio_graph(bundle: dict[str, Any]) -> tuple[RatioGraphRow, ...]:
    rows = []
    induction = []
    for leaf in bundle["leaves"]:
        if leaf["kind"] == "induction":
            induction.append(leaf["node_id"])
            continue
        if leaf["kind"] != "physical":
            raise ValueError(f"unknown leaf kind at {leaf['node_id']}")
        rows.append(
            RatioGraphRow(
                source=ROOT_MODE,
                target=ROOT_MODE,
                action="published-controller",
                outcome_id=leaf["node_id"],
                leaf_name=leaf["name"],
                initial_state=leaf["initial_state"],
                final_state=leaf["final_state"],
                visible_root_case_evidence=visible_root_case_evidence(
                    leaf["final_state"]
                ),
                delta_blocks=int(leaf["delta_blocks"]),
                delta_singletons=int(leaf["delta_singletons"]),
                flips=int(leaf["flips"]),
                published_surplus=published_surplus(leaf),
                exposure=exposure(leaf),
            )
        )
    if induction != ["9-1-c-p"]:
        raise ValueError(f"typed induction census changed: {induction}")
    result = tuple(sorted(rows, key=lambda row: row.outcome_id))
    verify_rows(result)
    return result


def verify_rows(rows: tuple[RatioGraphRow, ...]) -> None:
    if len(rows) != EXPECTED_PHYSICAL_LEAVES:
        raise ValueError(f"physical outcome count changed: {len(rows)}")
    if len({row.outcome_id for row in rows}) != len(rows):
        raise ValueError("ratio graph has duplicate outcome IDs")
    if any(row.source != ROOT_MODE or row.target != ROOT_MODE for row in rows):
        raise ValueError("coarse published graph must return to its root mode")
    if any(row.published_surplus < 0 for row in rows):
        raise ValueError("published graph contains a negative-surplus outcome")
    tight = [row for row in rows if row.published_surplus == 0]
    if len(tight) != EXPECTED_TIGHT_LEAVES:
        raise ValueError(f"tight outcome count changed: {len(tight)}")
    deficient = [row for row in tight if row.exposure > 0]
    if len(deficient) != EXPECTED_POSITIVE_EXPOSURE_TIGHT_LEAVES:
        raise ValueError(
            f"positive-exposure tight outcome count changed: {len(deficient)}"
        )
    top_census = Counter(exit_top_visibility(row.final_state) for row in tight)
    if dict(top_census) != EXPECTED_TIGHT_EXIT_TOP_CENSUS:
        raise ValueError(f"tight exit visibility changed: {dict(top_census)}")
    case_census = Counter(
        row.visible_root_case_evidence or "none" for row in tight
    )
    if dict(case_census) != EXPECTED_TIGHT_ROOT_CASE_EVIDENCE:
        raise ValueError(f"tight root-case evidence changed: {dict(case_census)}")


def summarize(rows: tuple[RatioGraphRow, ...]) -> dict[str, Any]:
    tight = [row for row in rows if row.published_surplus == 0]
    deficient = [row for row in tight if row.exposure > 0]
    vectors = Counter(
        (row.delta_blocks, row.delta_singletons, row.flips) for row in tight
    )
    top_census = Counter(exit_top_visibility(row.final_state) for row in tight)
    case_census = Counter(
        row.visible_root_case_evidence or "none" for row in tight
    )
    return {
        "status": "complete conservative published-controller ratio graph",
        "semantic_scope": (
            "one universal recurrent root; every physical leaf is an "
            "adversarial outcome"
        ),
        "states": 1,
        "outcomes": len(rows),
        "typed_induction_rules_omitted_from_recurrence": 1,
        "tight_outcomes": len(tight),
        "zero_surplus_positive_exposure_outcomes": len(deficient),
        "tight_exit_top_visibility": dict(sorted(top_census.items())),
        "tight_visible_root_case_evidence": dict(sorted(case_census.items())),
        "exit_visibility_limit": (
            "case labels are positive visible evidence only; final archive "
            "lines do not prove attachment-aware controller edges"
        ),
        "tight_vector_census": [
            {
                "delta_blocks": vector[0],
                "delta_singletons": vector[1],
                "flips": vector[2],
                "count": count,
            }
            for vector, count in sorted(vectors.items())
        ],
        "expected_ratio_result": (
            "reject with an L=0<R self-loop; the one-mode quotient is too coarse"
        ),
        "proof_boundary": (
            "the obstruction rejects this quotient only; a verified "
            "attachment-aware split may remove the loop"
        ),
    }


def write_tsv(rows: tuple[RatioGraphRow, ...], path: Path) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    fieldnames = list(RatioGraphRow.__annotations__)
    with path.open("w", encoding="utf-8", newline="") as handle:
        writer = csv.DictWriter(
            handle,
            fieldnames=fieldnames,
            delimiter="\t",
            lineterminator="\n",
        )
        writer.writeheader()
        for row in rows:
            writer.writerow(asdict(row))


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument(
        "certificate",
        type=Path,
        nargs="?",
        default=Path("data/published_18_11_certificate.txt.gz"),
    )
    parser.add_argument("--graph-out", type=Path)
    parser.add_argument("--summary-out", type=Path)
    args = parser.parse_args()

    bundle = compile_controller(args.certificate)
    rows = compile_ratio_graph(bundle)
    report = summarize(rows)
    rendered = json.dumps(report, indent=2, sort_keys=True) + "\n"
    print(rendered, end="")
    if args.graph_out is not None:
        write_tsv(rows, args.graph_out)
    if args.summary_out is not None:
        args.summary_out.parent.mkdir(parents=True, exist_ok=True)
        args.summary_out.write_text(rendered, encoding="utf-8")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
