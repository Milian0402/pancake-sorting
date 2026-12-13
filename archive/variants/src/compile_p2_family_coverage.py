#!/usr/bin/env python3
"""Test the historical conjecture that nine templates cover 302 P2 leaves.

The literal gap matcher covers nine leaves and misses 293. Use
--allow-incomplete to inspect that result. The strict test reproduces
the failed August hypothesis. The final proof does not use this route.
"""
from __future__ import annotations

import argparse
import json
import sys
from collections import Counter
from functools import lru_cache
from pathlib import Path
from typing import Sequence

CASE_TREE = Path(__file__).resolve().parents[2] / "case-tree"
DEFAULT_CERTIFICATE = CASE_TREE / "data" / "published_18_11_certificate.txt.gz"
sys.path.insert(0, str(CASE_TREE / "src"))

from verify_published_certificate import parse_certificate, pinned_starts, read_certificate

P2_VECTOR = (-2, -1, 6)
EXPECTED_P2_LEAVES = 302
EXPECTED_SECTION_COUNTS = {"3": 76, "8": 105, "9": 121}

# Preserve the template order used in the historical family selection.
TEMPLATES = pinned_starts(
    "3-1a-p", "3-1b-p", "3-1a-q",
    "8-1b-q", "8-1c-q", "8-1b-p",
    "9-1b-o", "9-1b-r", "9-1b-p",
)
OBSERVED_TEMPLATES = frozenset({"8-1b-p"})
EXPECTED_FIXED_TEMPLATES = frozenset(TEMPLATES) - OBSERVED_TEMPLATES

BAR = "|"
GAP = "_"


def tokenize(state: str) -> tuple[str, ...]:
    """Split a certificate state into whole objects and one bar token."""
    tokens = tuple(state.replace("*", "").replace(BAR, f" {BAR} ").split())
    if tokens.count(BAR) != 1:
        raise ValueError(f"state needs exactly one cut marker: {state!r}")
    return tokens


def gap_refines(template: Sequence[str], source: Sequence[str]) -> bool:
    """Return whether source is obtained by expanding template gap objects.

    Literal objects, including their orientation and named endpoints, are
    preserved exactly. A template underscore consumes any number of source
    objects but never crosses the cut marker. This is precisely the safe
    substitution language of the committed-bond lifting theorem.
    """

    @lru_cache(maxsize=None)
    def match(template_index: int, source_index: int) -> bool:
        if template_index == len(template):
            return source_index == len(source)
        current = template[template_index]
        if current == GAP:
            if match(template_index + 1, source_index):
                return True
            return (
                source_index < len(source)
                and source[source_index] != BAR
                and match(template_index, source_index + 1)
            )
        return (
            source_index < len(source)
            and source[source_index] == current
            and match(template_index + 1, source_index + 1)
        )

    return match(0, 0)


def template_specificity(template: Sequence[str]) -> tuple[int, int]:
    literals = sum(token not in {GAP, BAR} for token in template)
    return literals, len(template)


def compile_report(
    certificate: Path = DEFAULT_CERTIFICATE,
    *,
    require_complete: bool = True,
) -> dict[str, object]:
    cases = parse_certificate(read_certificate(certificate).decode("ascii"))
    templates = {name: tokenize(state) for name, state in TEMPLATES.items()}

    rows: list[dict[str, object]] = []
    unmatched: list[dict[str, object]] = []
    ambiguous: list[dict[str, object]] = []
    chosen_counts: Counter[str] = Counter()
    section_counts: Counter[str] = Counter()

    p2_cases = [
        case
        for case in cases
        if (case.delta_blocks, case.delta_singletons, case.flips) == P2_VECTOR
    ]
    for case in p2_cases:
        section = case.name.split("-", 1)[0]
        section_counts[section] += 1
        source = tokenize(case.states[0])
        candidates = [
            name
            for name, template in templates.items()
            if name.startswith(f"{section}-") and gap_refines(template, source)
        ]
        candidates.sort(
            key=lambda name: (template_specificity(templates[name]), name),
            reverse=True,
        )
        if not candidates:
            unmatched.append(
                {"leaf": case.name, "section": section, "source": case.states[0]}
            )
            continue
        chosen = candidates[0]
        chosen_counts[chosen] += 1
        if len(candidates) > 1:
            ambiguous.append(
                {"leaf": case.name, "chosen": chosen, "candidates": candidates}
            )
        rows.append(
            {
                "leaf": case.name,
                "section": section,
                "template": chosen,
                "policy": "observe-one-endpoint"
                if chosen in OBSERVED_TEMPLATES
                else "fixed",
            }
        )

    complete = (
        len(p2_cases) == EXPECTED_P2_LEAVES
        and dict(section_counts) == EXPECTED_SECTION_COUNTS
        and not unmatched
        and set(chosen_counts) == set(TEMPLATES)
    )
    report: dict[str, object] = {
        "schema": "near-record-p2-family-coverage-v1",
        "status": "complete" if complete else "incomplete",
        "p2_vector": {
            "delta_blocks": P2_VECTOR[0],
            "delta_singletons": P2_VECTOR[1],
            "flips": P2_VECTOR[2],
            "deficit_at_1799_2395_1100": 11,
        },
        "p2_leaf_count": len(p2_cases),
        "covered_leaf_count": len(rows),
        "unmatched_leaf_count": len(unmatched),
        "ambiguous_leaf_count": len(ambiguous),
        "section_counts": dict(sorted(section_counts.items())),
        "template_counts": dict(sorted(chosen_counts.items())),
        "fixed_templates": sorted(EXPECTED_FIXED_TEMPLATES),
        "observed_templates": sorted(OBSERVED_TEMPLATES),
        "coverage": rows,
        "unmatched": unmatched,
        "ambiguous": ambiguous,
        "proof_dependencies": {
            "fixed_policy_verifier": "src/verify_near_record_p2.py",
            "observed_policy_verifier": "src/verify_observed_8_1b_p_replacement.py",
            "substitution_theorem": "notebook/committed-bond-potential-lifting.md",
        },
        "proof_boundary": (
            "This compiler tests the 302 ordinary P2 source templates under "
            "committed-bond gap substitution. It does not cover the five "
            "P1+P2 leaves or the unique 2P2 leaf, and it does not by itself "
            "supply the full outer-controller cycle and termination proof."
        ),
    }
    if require_complete and not complete:
        examples = unmatched[:10]
        raise AssertionError(
            "ordinary P2 family coverage is incomplete: "
            f"p2={len(p2_cases)} sections={dict(section_counts)} "
            f"unmatched={len(unmatched)} examples={examples} "
            f"used_templates={sorted(chosen_counts)}"
        )
    return report


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument(
        "--certificate",
        type=Path,
        default=DEFAULT_CERTIFICATE,
    )
    parser.add_argument("--json-out", type=Path)
    parser.add_argument("--allow-incomplete", action="store_true")
    args = parser.parse_args()
    report = compile_report(
        args.certificate, require_complete=not args.allow_incomplete
    )
    rendered = json.dumps(report, indent=2, sort_keys=True) + "\n"
    print(rendered, end="")
    if args.json_out is not None:
        args.json_out.parent.mkdir(parents=True, exist_ok=True)
        args.json_out.write_text(rendered, encoding="utf-8")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
