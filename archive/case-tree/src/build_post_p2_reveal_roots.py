#!/usr/bin/env python3
"""Build top-anchored reveal-game roots for every unresolved controller exit.

A deficient archived physical macro is executed once.  Its final symbolic
state may start with an opaque gap, while reveal-game states must expose a
maximal run at the top.  The gap is therefore resolved by the exhaustive
three-way disjunction: empty, nonempty with a singleton first run, or nonempty
with a block first run.  The remainder stays an opaque gap.

The starred 9-1c-p cell is deliberately absent.  It is a typed size-reducing
induction rule, not a physical continuation root.  Its contraction and
one-for-one flip lifting are checked by ``verify_star_induction.py``.

This builder is not a proof by itself.  A complete result also needs a total
local-policy certificate and independent transition replay.
"""
from __future__ import annotations

import argparse
import csv
import json
from collections import defaultdict
from dataclasses import dataclass
from pathlib import Path
from typing import Any, Iterable

from cyclic_cases import (
    Case as RevealCase,
    canonical as canonical_reveal,
    case_key as reveal_key,
    format_edges,
    format_tokens,
    token_ids,
    validate,
)
from search_post_p2_exact_closure import build_groups, parse_cases
from search_post_p2_observed_closure import (
    Case as ExitCase,
    InfeasibleCase,
    state_to_case,
)
from verify_published_certificate import EXPECTED_STAR_CASE, read_certificate

SCALE = 64
EXPECTED_GROUPS = 252
EXPECTED_DEFICIENT_LEAVES = 308
EXPECTED_INFEASIBLE = {
    "3-1c-j-i-h-m",
    "3-1c-j-i-c-r",
}


@dataclass(frozen=True, slots=True)
class RootUse:
    source_kind: str
    group_index: int | None
    variant: str
    leaves: tuple[str, ...]
    debt: int


def top_resolutions(case: ExitCase) -> tuple[tuple[str, RevealCase], ...]:
    """Resolve only the physical top of a possible leading gap."""
    if not case.tokens:
        raise ValueError("empty exit case")
    if case.cycle:
        raise ValueError("exit root is already a target cycle")
    if case.tokens[0] is not None:
        root = canonical_reveal(RevealCase(case.tokens, case.edges))
        return (("already_top_anchored", root),)

    rest = case.tokens[1:]
    if not rest or rest[0] is None:
        raise ValueError("leading gap has no following tracked run")
    first_fresh = max(token_ids(case.tokens), default=-1) + 1
    raw = (
        ("leading_gap_empty", RevealCase(rest, case.edges)),
        (
            "leading_gap_singleton",
            RevealCase(((first_fresh, first_fresh), None) + rest, case.edges),
        ),
        (
            "leading_gap_block",
            RevealCase(
                ((first_fresh, first_fresh + 1), None) + rest,
                case.edges,
            ),
        ),
    )
    results: dict[tuple[Any, ...], tuple[str, RevealCase]] = {}
    for variant, candidate in raw:
        normalized = canonical_reveal(candidate)
        results.setdefault(reveal_key(normalized), (variant, normalized))
    return tuple(results[key] for key in sorted(results))


def archive_component_descent(certificate: Path) -> dict[str, int]:
    cases = parse_cases(read_certificate(certificate).decode("ascii"))
    physical = [case for case in cases if case.name != EXPECTED_STAR_CASE]
    drops = [-(case.delta_blocks + case.delta_singletons) for case in physical]
    if len(physical) != 2_295 or any(drop <= 0 for drop in drops):
        raise AssertionError("a physical archive macro does not reduce run count")
    return {
        "physical_leaves": len(physical),
        "minimum_run_count_drop": min(drops),
        "maximum_run_count_drop": max(drops),
    }


def build(certificate: Path) -> tuple[list[dict[str, Any]], dict[str, Any]]:
    groups = build_groups(certificate)
    if len(groups) != EXPECTED_GROUPS:
        raise AssertionError(f"deficient group count changed: {len(groups)}")
    if sum(len(names) for _state, _debt, names in groups) != EXPECTED_DEFICIENT_LEAVES:
        raise AssertionError("deficient leaf count changed")

    uses: dict[tuple[Any, ...], list[RootUse]] = defaultdict(list)
    cases_by_key: dict[tuple[Any, ...], RevealCase] = {}
    infeasible: list[dict[str, Any]] = []
    covered_leaves: set[str] = set()
    for group_index, (state, debt, names) in enumerate(groups):
        try:
            exit_case = state_to_case(state)
        except InfeasibleCase as error:
            infeasible.append(
                {
                    "group_index": group_index,
                    "leaves": list(names),
                    "debt": debt,
                    "initial_objects": list(state),
                    "reason": str(error),
                }
            )
            covered_leaves.update(names)
            continue
        for variant, root in top_resolutions(exit_case):
            validate(root)
            key = reveal_key(root)
            cases_by_key[key] = root
            uses[key].append(
                RootUse("deficient_exit", group_index, variant, names, debt)
            )
        covered_leaves.update(names)

    if len(covered_leaves) != EXPECTED_DEFICIENT_LEAVES:
        raise AssertionError("not every deficient leaf was classified")
    impossible_names = {
        leaf for row in infeasible for leaf in row["leaves"]
    }
    if impossible_names != EXPECTED_INFEASIBLE:
        raise AssertionError(f"infeasible exit census changed: {impossible_names}")

    rows: list[dict[str, Any]] = []
    for ordinal, key in enumerate(sorted(cases_by_key)):
        case = cases_by_key[key]
        root_uses = uses[key]
        maximum_debt = max(use.debt for use in root_uses)
        rows.append(
            {
                "name": f"r{ordinal:04d}",
                "tokens": format_tokens(case.tokens),
                "edges": format_edges(case.edges),
                "marker": "cycle" if case.cycle else "",
                "need_micro": SCALE * maximum_debt,
                "maximum_debt": maximum_debt,
                "uses": [
                    {
                        "source_kind": use.source_kind,
                        "group_index": use.group_index,
                        "variant": use.variant,
                        "leaves": list(use.leaves),
                        "debt": use.debt,
                    }
                    for use in root_uses
                ],
            }
        )

    manifest = {
        "schema": "post-p2-reveal-roots-v1",
        "weights": {"singleton": 1799, "block": 2395, "flip": 1100},
        "scale": SCALE,
        "deficient_groups": len(groups),
        "deficient_leaves": EXPECTED_DEFICIENT_LEAVES,
        "infeasible_groups": len(infeasible),
        "infeasible_leaves": sum(len(row["leaves"]) for row in infeasible),
        "reveal_roots": len(rows),
        "root_uses": sum(len(row["uses"]) for row in rows),
        "typed_induction_roots": 0,
        "archive_component_descent": archive_component_descent(certificate),
        "infeasible": infeasible,
        "roots": rows,
    }
    return rows, manifest


def write_tsv(path: Path, rows: Iterable[dict[str, Any]]) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("w", newline="", encoding="utf-8") as handle:
        writer = csv.DictWriter(
            handle,
            fieldnames=("name", "tokens", "edges", "marker", "need_micro"),
            delimiter="\t",
            extrasaction="ignore",
        )
        writer.writeheader()
        writer.writerows(rows)


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument(
        "--certificate",
        type=Path,
        default=Path("data/published_18_11_certificate.txt.gz"),
    )
    parser.add_argument("--tsv", type=Path, required=True)
    parser.add_argument("--manifest", type=Path, required=True)
    args = parser.parse_args()
    rows, manifest = build(args.certificate)
    write_tsv(args.tsv, rows)
    args.manifest.parent.mkdir(parents=True, exist_ok=True)
    args.manifest.write_text(
        json.dumps(manifest, indent=2, sort_keys=True) + "\n",
        encoding="utf-8",
    )
    print(
        json.dumps(
            {key: value for key, value in manifest.items() if key not in {"roots", "infeasible"}},
            indent=2,
            sort_keys=True,
        )
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
