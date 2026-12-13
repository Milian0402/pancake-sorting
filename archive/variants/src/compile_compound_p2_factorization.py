#!/usr/bin/env python3
"""Test a proposed factorization of six compound near-record deficits.

There are five (-1,-6,12) leaves and one (-4,-2,12) leaf. This checker looks for a
six-flip half with ordinary P2 vector (-2,-1,6), verifies that any preceding
half is the tight P1 vector (+1,-5,6), and maps the exposed P2 source into the
same nine replacement templates used for the 302 ordinary P2 leaves. None of the six splits succeeds.
"""
from __future__ import annotations

import argparse
import json
import sys
from collections import Counter
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

from compile_p2_family_coverage import DEFAULT_CERTIFICATE, TEMPLATES, gap_refines, tokenize
from verify_published_certificate import object_counts, parse_certificate, read_certificate

A, B, C = 1799, 2395, 1100
P2 = (-2, -1, 6)
P1 = (1, -5, 6)
P1_P2 = (-1, -6, 12)
TWO_P2 = (-4, -2, 12)
EXPECTED_VECTOR_COUNTS = {P1_P2: 5, TWO_P2: 1}


def transition_vector(before: str, after: str, flips: int) -> tuple[int, int, int]:
    before_s, before_b, before_stars = object_counts(before)
    after_s, after_b, after_stars = object_counts(after)
    if before_stars != after_stars:
        raise AssertionError("compound physical leaf changes induction markers")
    return after_b - before_b, after_s - before_s, flips


def score(vector: tuple[int, int, int]) -> int:
    delta_b, delta_s, flips = vector
    return B * delta_b + A * delta_s + C * flips


def compile_report(
    certificate: Path = DEFAULT_CERTIFICATE,
    *,
    require_complete: bool = True,
) -> dict[str, object]:
    cases = parse_certificate(read_certificate(certificate).decode("ascii"))
    templates = {name: tokenize(state) for name, state in TEMPLATES.items()}
    compounds = [
        case
        for case in cases
        if (case.delta_blocks, case.delta_singletons, case.flips)
        in EXPECTED_VECTOR_COUNTS
    ]
    vector_counts = Counter(
        (case.delta_blocks, case.delta_singletons, case.flips) for case in compounds
    )

    rows: list[dict[str, object]] = []
    failures: list[dict[str, object]] = []
    for case in compounds:
        if len(case.states) != 13:
            failures.append({"leaf": case.name, "reason": "not a 12-flip trace"})
            continue
        halves = (
            transition_vector(case.states[0], case.states[6], 6),
            transition_vector(case.states[6], case.states[12], 6),
        )
        p2_indices = [index for index, vector in enumerate(halves) if vector == P2]
        if not p2_indices:
            failures.append(
                {"leaf": case.name, "reason": "no ordinary P2 half", "halves": halves}
            )
            continue

        # Prefer the first P2 half. If P2 is second, the first half must be the
        # exact tight P1 action and can be retained before substitution.
        p2_index = p2_indices[0]
        preceding = halves[0] if p2_index == 1 else None
        if preceding is not None and (preceding != P1 or score(preceding) != 0):
            failures.append(
                {
                    "leaf": case.name,
                    "reason": "prefix before P2 is not tight P1",
                    "prefix_vector": preceding,
                    "prefix_score": score(preceding),
                }
            )
            continue

        p2_source = case.states[6 * p2_index]
        section = case.name.split("-", 1)[0]
        candidates = sorted(
            name
            for name, template in templates.items()
            if name.startswith(f"{section}-")
            and gap_refines(template, tokenize(p2_source))
        )
        if not candidates:
            failures.append(
                {
                    "leaf": case.name,
                    "reason": "P2 half misses the replacement registry",
                    "p2_half": p2_index + 1,
                    "p2_source": p2_source,
                    "halves": halves,
                }
            )
            continue
        rows.append(
            {
                "leaf": case.name,
                "compound_vector": list(
                    (case.delta_blocks, case.delta_singletons, case.flips)
                ),
                "half_vectors": [list(vector) for vector in halves],
                "p2_half": p2_index + 1,
                "preceding_p1": preceding is not None,
                "preceding_score": score(preceding) if preceding is not None else 0,
                "template": candidates[0],
                "all_matching_templates": candidates,
            }
        )

    complete = (
        dict(vector_counts) == EXPECTED_VECTOR_COUNTS
        and len(rows) == 6
        and not failures
    )
    report: dict[str, object] = {
        "schema": "near-record-compound-p2-factorization-v1",
        "status": "complete" if complete else "incomplete",
        "compound_leaf_count": len(compounds),
        "factored_leaf_count": len(rows),
        "failure_count": len(failures),
        "vector_counts": {
            f"{db},{ds},{flips}": count
            for (db, ds, flips), count in sorted(vector_counts.items())
        },
        "p1_vector": list(P1),
        "p1_score": score(P1),
        "p2_vector": list(P2),
        "p2_score": score(P2),
        "factorizations": rows,
        "failures": failures,
        "consequence": (
            "All six compound deficits pass the proposed factorization."
            if complete else "The proposed factorization leaves unresolved compound deficits."
        ),
        "proof_boundary": (
            "This test covers the specified six-flip split and nine families. "
            "Other replacements and the global lifting argument are separate questions."
        ),
    }
    if require_complete and not complete:
        raise AssertionError(
            "compound P2 factorization incomplete: "
            f"vectors={dict(vector_counts)} rows={len(rows)} failures={failures}"
        )
    return report


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--json-out", type=Path)
    parser.add_argument("--allow-incomplete", action="store_true")
    args = parser.parse_args()
    report = compile_report(require_complete=not args.allow_incomplete)
    rendered = json.dumps(report, indent=2, sort_keys=True) + "\n"
    print(rendered, end="")
    if args.json_out is not None:
        args.json_out.parent.mkdir(parents=True, exist_ok=True)
        args.json_out.write_text(rendered, encoding="utf-8")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
