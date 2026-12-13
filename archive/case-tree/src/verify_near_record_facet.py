#!/usr/bin/env python3
"""Verify the near-record weight facet and its exact P2-density reduction.

For m >= 1 define

    A = 18m - 1,  B = 24m - 5,  C = 11m.

The corresponding coefficient is A/C = 18/11 - 1/(11m). The current
near-record target is m=100, or (A,B,C)=(1799,2395,1100). This checker
replays the SHA-pinned published certificate through the existing independent
parser, proves the stable m>=60 regime, classifies the tight leaves, and emits
the exact deficient-leaf manifest.

It does not prove that the deficient recurrence graph has enough improved P2
options. That remaining cycle-ratio theorem is stated in NEAR_RECORD_FACET.md.
"""
from __future__ import annotations

import argparse
import csv
import json
import math
from collections import Counter
from dataclasses import asdict, dataclass
from fractions import Fraction
from pathlib import Path
from typing import Any, Iterable, Sequence

from record_cycle_model import (
    CycleWitness,
    PolicyEdge,
    fraction_text,
    reduced_weight,
    shortest_potential,
)
from record_cycle_cycles import find_directed_cycle
from record_cycle_optimize import zero_flip_ranking

DEFAULT_M = 100
PUBLISHED_MAX_MACRO_FLIPS = 12
MAX_TRANSITION_EXPOSURE = 5
STABLE_REGIME_M = PUBLISHED_MAX_MACRO_FLIPS * MAX_TRANSITION_EXPOSURE

P1 = (1, -5, 6)
P2 = (-2, -1, 6)
P1_PLUS_P2 = (-1, -6, 12)
TWO_P2 = (-4, -2, 12)
Q7 = (-1, -3, 7)
FAST_P2 = (-2, -1, 5)

TIGHT_LABELS = {
    P1: "P1",
    P2: "P2",
    P1_PLUS_P2: "P1+P2",
    TWO_P2: "2P2",
}
EXPECTED_TIGHT_COUNTS = {
    "P1": 250,
    "P2": 302,
    "P1+P2": 5,
    "2P2": 1,
}
P2_MULTIPLICITY = {
    "P1": 0,
    "P2": 1,
    "P1+P2": 1,
    "2P2": 2,
}

TRANSITION_EXPOSURE = {
    "flip_only": 0,
    "singleton_singleton": -3,
    "singleton_block": 1,
    "block_block": 5,
}


@dataclass(frozen=True, slots=True)
class FailingLeaf:
    name: str
    section: str
    family: str
    delta_blocks: int
    delta_singletons: int
    flips: int
    target_score: int
    p2_defect_units: int


def edge_published_surplus(edge: PolicyEdge) -> int:
    """Return L=-N_18 for an edge whose fields store signed deltas."""
    return -(
        24 * edge.d_blocks
        + 18 * edge.d_singletons
        + 11 * edge.flips
    )


def edge_exposure(edge: PolicyEdge) -> int:
    """Return R=-DeltaS-5*DeltaB for one quotient edge."""
    return -edge.d_singletons - 5 * edge.d_blocks


def cycle_lr(cycle: CycleWitness) -> tuple[int, int]:
    return (
        sum(edge_published_surplus(edge) for edge in cycle.edges),
        sum(edge_exposure(edge) for edge in cycle.edges),
    )


def _cycle_report(cycle: CycleWitness | None) -> dict[str, Any] | None:
    if cycle is None:
        return None
    published_surplus, exposure_value = cycle_lr(cycle)
    return {
        "states": cycle.states(),
        "edges": [edge.index for edge in cycle.edges],
        "published_surplus": published_surplus,
        "exposure": exposure_value,
        "ratio": (
            fraction_text(Fraction(exposure_value, published_surplus))
            if published_surplus > 0
            else None
        ),
    }


def _shifted_fraction_text(
    potential: dict[str, Fraction],
) -> dict[str, str]:
    minimum = min(potential.values(), default=Fraction(0))
    shifted = {
        state: value - minimum for state, value in potential.items()
    }
    return {
        state: fraction_text(shifted[state]) for state in sorted(shifted)
    }


def analyze_facet_ratio_graph(
    vertices: set[str],
    edges: Sequence[PolicyEdge],
    *,
    stable_from: int = STABLE_REGIME_M,
    max_cuts: int = 100_000,
) -> dict[str, Any]:
    """Compute the exact positive cycle ratio after two soundness gates.

    Gate 1 rejects any cycle with L<0, which would already violate the
    published 18/11 accounting. Gate 2 rejects a cycle with L=0<R. Only after
    both gates pass is the one-sided maximum R/L theorem valid.
    """
    vertex_set = set(vertices)
    for edge in edges:
        vertex_set.update((edge.source, edge.target))
    if not vertex_set:
        raise ValueError("ratio graph has no states")

    l_weight = edge_published_surplus
    baseline_potential, negative_l_cycle = shortest_potential(
        vertex_set, edges, l_weight
    )
    if negative_l_cycle is not None:
        return {
            "status": "rejected: negative published-surplus cycle",
            "states": len(vertex_set),
            "edges": len(edges),
            "baseline_feasible": False,
            "negative_published_surplus_cycle": _cycle_report(
                negative_l_cycle
            ),
            "proof_ready": False,
        }

    tight_edges = [
        edge for edge in edges
        if reduced_weight(edge, baseline_potential, l_weight) == 0
    ]
    zero_potential, zero_l_positive_r = shortest_potential(
        vertex_set, tight_edges, lambda edge: -edge_exposure(edge)
    )
    if zero_l_positive_r is not None:
        published_surplus, exposure_value = cycle_lr(zero_l_positive_r)
        if published_surplus != 0 or exposure_value <= 0:
            raise AssertionError("zero-slack obstruction extraction failed")
        return {
            "status": "rejected: zero-surplus positive-exposure cycle",
            "states": len(vertex_set),
            "edges": len(edges),
            "baseline_feasible": True,
            "zero_surplus_gate": False,
            "zero_surplus_positive_exposure_cycle": _cycle_report(
                zero_l_positive_r
            ),
            "proof_ready": False,
        }

    ratio = Fraction(0)
    separating_cycles: list[CycleWitness] = []
    ratio_potential: dict[str, Fraction] = {}
    for _ in range(max_cuts):
        ratio_potential, witness = shortest_potential(
            vertex_set,
            edges,
            lambda edge: ratio * edge_published_surplus(edge)
            - edge_exposure(edge),
        )
        if witness is None:
            break
        published_surplus, exposure_value = cycle_lr(witness)
        if published_surplus <= 0 or exposure_value <= 0:
            raise AssertionError(
                "ratio separator escaped the baseline and zero-surplus gates"
            )
        candidate = Fraction(exposure_value, published_surplus)
        if candidate <= ratio:
            raise AssertionError("ratio separator did not improve the lower bound")
        ratio = candidate
        separating_cycles.append(witness)
    else:
        raise RuntimeError(f"cycle-ratio analyzer exceeded {max_cuts} cuts")

    stable_integer_m = max(stable_from, math.ceil(ratio))
    rank = zero_flip_ranking(vertex_set, edges)
    zero_flip_cycle = (
        None
        if rank is not None
        else find_directed_cycle(
            vertex_set, [edge for edge in edges if edge.flips == 0]
        )
    )
    return {
        "status": "exact facet cycle ratio computed",
        "states": len(vertex_set),
        "edges": len(edges),
        "baseline_feasible": True,
        "zero_surplus_gate": True,
        "maximum_positive_cycle_ratio": fraction_text(ratio),
        "stable_regime_from": stable_from,
        "minimum_stable_integer_m": stable_integer_m,
        "coefficient_at_minimum_stable_m": str(coefficient(stable_integer_m)),
        "separating_cycles": [
            _cycle_report(cycle) for cycle in separating_cycles
        ],
        "termination": {
            "zero_flip_acyclic": rank is not None,
            "cycle": _cycle_report(zero_flip_cycle),
            "rank": (
                None
                if rank is None
                else {state: rank[state] for state in sorted(rank)}
            ),
        },
        "certificate": {
            "baseline_credit": _shifted_fraction_text(baseline_potential),
            "zero_surplus_exposure_credit": _shifted_fraction_text(
                zero_potential
            ),
            "zero_surplus_edge_ids": [edge.index for edge in tight_edges],
            "ratio_credit": _shifted_fraction_text(ratio_potential),
        },
        "proof_ready": rank is not None,
    }


def read_facet_ratio_graph(path: Path) -> tuple[set[str], list[PolicyEdge]]:
    """Read a complete quotient graph from a small signed-delta TSV."""
    vertices: set[str] = set()
    edges: list[PolicyEdge] = []
    with path.open(newline="") as handle:
        reader = csv.DictReader(handle, delimiter="\t")
        required = {
            "source",
            "target",
            "delta_blocks",
            "delta_singletons",
            "flips",
        }
        if reader.fieldnames is None or not required.issubset(reader.fieldnames):
            raise ValueError(f"unexpected ratio graph header: {reader.fieldnames}")
        for line_number, row in enumerate(reader, 2):
            source = row["source"]
            target = row["target"]
            if not source or not target:
                raise ValueError(f"line {line_number}: missing source or target")
            flips = int(row["flips"])
            if flips < 0:
                raise ValueError(f"line {line_number}: negative flip count")
            vertices.update((source, target))
            edges.append(
                PolicyEdge(
                    index=len(edges),
                    source=source,
                    target=target,
                    action=row.get("action") or f"edge:{len(edges)}",
                    d_singletons=int(row["delta_singletons"]),
                    d_blocks=int(row["delta_blocks"]),
                    flips=flips,
                )
            )
    if not edges:
        raise ValueError("ratio graph has no edges")
    return vertices, edges


def weights(m: int) -> tuple[int, int, int]:
    if m < 1:
        raise ValueError("m must be positive")
    return 18 * m - 1, 24 * m - 5, 11 * m


def reduced_weights(m: int) -> tuple[int, int, int]:
    A, B, C = weights(m)
    divisor = math.gcd(math.gcd(A, B), C)
    return A // divisor, B // divisor, C // divisor


def coefficient(m: int) -> Fraction:
    A, _, C = weights(m)
    return Fraction(A, C)


def score(vector: tuple[int, int, int], m: int) -> int:
    """Return B*DeltaB + A*DeltaS + C*flips; paying means <= 0."""
    delta_blocks, delta_singletons, flips = vector
    A, B, C = weights(m)
    return B * delta_blocks + A * delta_singletons + C * flips


def published_score(vector: tuple[int, int, int]) -> int:
    delta_blocks, delta_singletons, flips = vector
    return 24 * delta_blocks + 18 * delta_singletons + 11 * flips


def exposure(vector: tuple[int, int, int]) -> int:
    """Return x+5y for x=-DeltaS and y=-DeltaB."""
    delta_blocks, delta_singletons, _ = vector
    return -delta_singletons - 5 * delta_blocks


def target_slack(vector: tuple[int, int, int], m: int) -> int:
    return -score(vector, m)


def transformed_slack(vector: tuple[int, int, int], m: int) -> int:
    """Exact identity: target slack = m*published surplus - exposure."""
    return m * (-published_score(vector)) - exposure(vector)


def supercell(m: int) -> dict[str, int]:
    """2m P1 cells plus m P2 cells with one saved flip."""
    delta_blocks = 2 * m * P1[0] + m * P2[0]
    delta_singletons = 2 * m * P1[1] + m * P2[1]
    flips = 2 * m * P1[2] + m * P2[2] - 1
    result = {
        "p1_cells": 2 * m,
        "p2_defect_units": m,
        "saved_flips": 1,
        "delta_blocks": delta_blocks,
        "delta_singletons": delta_singletons,
        "flips": flips,
    }
    if delta_blocks != 0 or delta_singletons != -11 * m or flips != 18 * m - 1:
        raise AssertionError(result)
    if score((delta_blocks, delta_singletons, flips), m) != 0:
        raise AssertionError("supercell is not target-tight")
    return result


def tight_edge_score(
    *,
    p2_defect_units: int,
    saved_flips: int = 0,
    q7_options: int = 0,
    m: int = DEFAULT_M,
) -> int:
    """Score for the tight-core bookkeeping used by the cycle theorem.

    A P2 defect unit contributes +11. Saving one flip contributes -11m.
    A Q7 option has score 8-m.
    """
    if min(p2_defect_units, saved_flips, q7_options) < 0:
        raise ValueError("edge counts must be nonnegative")
    return (
        11 * p2_defect_units
        - 11 * m * saved_flips
        + (8 - m) * q7_options
    )


def verify_credit_certificate(
    edges: Iterable[dict[str, Any]],
    credits: dict[str, int],
    *,
    m: int = DEFAULT_M,
) -> None:
    """Check score(e)+q(target)-q(source)<=0 on a finite mode graph."""
    for edge in edges:
        source = str(edge["source"])
        target = str(edge["target"])
        if source not in credits or target not in credits:
            raise ValueError(f"missing credit for edge {source}->{target}")
        edge_score = tight_edge_score(
            p2_defect_units=int(edge.get("p2_defect_units", 0)),
            saved_flips=int(edge.get("saved_flips", 0)),
            q7_options=int(edge.get("q7_options", 0)),
            m=m,
        ) + int(edge.get("extra_score", 0))
        reduced = edge_score + credits[target] - credits[source]
        if reduced > 0:
            raise ValueError(
                f"positive reduced score {reduced} on {source}->{target}"
            )


def _step_exposure(
    before_counts: tuple[int, int, int],
    after_counts: tuple[int, int, int],
) -> int:
    before_singletons, before_blocks, _ = before_counts
    after_singletons, after_blocks, _ = after_counts
    return (before_singletons - after_singletons) + 5 * (
        before_blocks - after_blocks
    )


def audit_archive(certificate_path: Path, *, m: int = DEFAULT_M) -> dict[str, Any]:
    if m < STABLE_REGIME_M:
        raise ValueError(
            f"archive classification requires stable-regime m>="
            f"{STABLE_REGIME_M}"
        )
    # Local import keeps the arithmetic API usable in isolation.
    from verify_published_certificate import (  # type: ignore
        EXPECTED_CASES,
        EXPECTED_STAR_CASE,
        classify_transition,
        object_counts,
        parse_certificate,
        read_certificate,
        verify_case,
        verify_file,
    )

    archive_report = verify_file(certificate_path)
    cases = parse_certificate(read_certificate(certificate_path).decode("ascii"))
    if len(cases) != EXPECTED_CASES:
        raise AssertionError("certificate case count changed")

    tight_counts: Counter[str] = Counter()
    failing: list[FailingLeaf] = []
    strict_physical = 0
    induction = 0
    minimum_strict_physical_slack: int | None = None
    maximum_strict_break_even_m = 0
    transition_checks = 0
    maximum_seen_step_exposure = -10**9

    for case in cases:
        verify_case(case)
        vector = (case.delta_blocks, case.delta_singletons, case.flips)
        if target_slack(vector, m) != transformed_slack(vector, m):
            raise AssertionError(f"slack transform failed for {case.name}")

        if case.name == EXPECTED_STAR_CASE:
            induction += 1
            if case.flips != 0 or score(vector, m) >= 0:
                raise AssertionError("typed induction leaf does not pay")
        else:
            total_step_exposure = 0
            for current, following in zip(case.states, case.states[1:]):
                kind = classify_transition(current, following)
                step_value = _step_exposure(
                    object_counts(current), object_counts(following)
                )
                if step_value != TRANSITION_EXPOSURE[kind]:
                    raise AssertionError(
                        f"{case.name}: {kind} exposure {step_value}"
                    )
                if step_value > MAX_TRANSITION_EXPOSURE:
                    raise AssertionError(f"{case.name}: step exposure {step_value}")
                total_step_exposure += step_value
                maximum_seen_step_exposure = max(
                    maximum_seen_step_exposure, step_value
                )
                transition_checks += 1
            if total_step_exposure != exposure(vector):
                raise AssertionError(f"{case.name}: exposure does not telescope")
            if exposure(vector) > MAX_TRANSITION_EXPOSURE * case.flips:
                raise AssertionError(f"{case.name}: macro exposure bound failed")

        if case.score_numerator == 0:
            label = TIGHT_LABELS.get(vector)
            if label is None:
                raise AssertionError(f"unexpected tight vector {vector}")
            tight_counts[label] += 1
        else:
            if case.score_numerator >= 0:
                raise AssertionError(f"non-strict non-tight leaf {case.name}")
            if case.name != EXPECTED_STAR_CASE:
                strict_physical += 1
                slack = target_slack(vector, m)
                minimum_strict_physical_slack = (
                    slack
                    if minimum_strict_physical_slack is None
                    else min(minimum_strict_physical_slack, slack)
                )
                published_surplus = -case.score_numerator
                if exposure(vector) > 0:
                    maximum_strict_break_even_m = max(
                        maximum_strict_break_even_m,
                        math.ceil(exposure(vector) / published_surplus),
                    )
                if m >= STABLE_REGIME_M and slack < m - STABLE_REGIME_M:
                    raise AssertionError(
                        f"{case.name}: strict-leaf lower bound failed"
                    )

        target_value = score(vector, m)
        if target_value > 0:
            label = TIGHT_LABELS.get(vector)
            if label is None:
                raise AssertionError(
                    f"strict or unknown vector fails target: {case.name} {vector}"
                )
            failing.append(
                FailingLeaf(
                    name=case.name,
                    section=case.name.split("-", 1)[0],
                    family=label,
                    delta_blocks=case.delta_blocks,
                    delta_singletons=case.delta_singletons,
                    flips=case.flips,
                    target_score=target_value,
                    p2_defect_units=P2_MULTIPLICITY[label],
                )
            )

    if dict(tight_counts) != EXPECTED_TIGHT_COUNTS:
        raise AssertionError(
            f"tight census {dict(tight_counts)} != {EXPECTED_TIGHT_COUNTS}"
        )
    if strict_physical != 1_737 or induction != 1:
        raise AssertionError((strict_physical, induction))

    defect_units = sum(row.p2_defect_units for row in failing)
    if m >= STABLE_REGIME_M:
        if len(failing) != 308 or defect_units != 309:
            raise AssertionError((len(failing), defect_units))
        if Counter(row.family for row in failing) != Counter(
            {"P2": 302, "P1+P2": 5, "2P2": 1}
        ):
            raise AssertionError("stable-regime failing family census changed")

    A, B, C = weights(m)
    return {
        "status": (
            "near-record facet reduced to a finite P2-defect cycle-ratio theorem"
        ),
        "m": m,
        "weights": {"singleton": A, "block": B, "flip": C},
        "reduced_weights": list(reduced_weights(m)),
        "coefficient": str(coefficient(m)),
        "distance_below_18_over_11": str(Fraction(18, 11) - coefficient(m)),
        "slack_transform": (
            "target_slack = m*published_surplus - (-DeltaS-5DeltaB)"
        ),
        "stable_regime": {
            "proved_from_m": STABLE_REGIME_M,
            "maximum_macro_flips": PUBLISHED_MAX_MACRO_FLIPS,
            "maximum_transition_exposure": MAX_TRANSITION_EXPOSURE,
            "minimum_strict_physical_slack_lower_bound": max(
                0, m - STABLE_REGIME_M
            ),
            "minimum_strict_physical_slack_observed": (
                minimum_strict_physical_slack
            ),
            "maximum_strict_break_even_m_observed": (
                maximum_strict_break_even_m
            ),
        },
        "archive": archive_report,
        "transition_exposure_checks": transition_checks,
        "maximum_seen_transition_exposure": maximum_seen_step_exposure,
        "tight_vector_counts": dict(tight_counts),
        "target": {
            "failing_leaf_templates": len(failing),
            "p2_defect_units": defect_units,
            "nonfailing_tight_leaves": tight_counts["P1"],
            "strict_physical_leaves": strict_physical,
            "induction_leaves": induction,
        },
        "primitive_scores": {
            "P1": score(P1, m),
            "P2": score(P2, m),
            "P1+P2": score(P1_PLUS_P2, m),
            "2P2": score(TWO_P2, m),
            "fast_P2_5_flips": score(FAST_P2, m),
            "Q7": score(Q7, m),
        },
        "supercell": supercell(m),
        "cycle_certificate": {
            "required_gates": (
                "no cycle with L<0; no cycle with L=0<R; "
                "zero-flip graph ranked"
            ),
            "tight_only_edge_score": (
                "11*p2_defect_units - 11*m*saved_flips "
                "+ (8-m)*q7_options"
            ),
            "m100_condition_without_q7": (
                "every cycle has p2_defect_units <= 100*saved_flips"
            ),
            "m100_condition_with_q7": (
                "every cycle has 11*D <= 1100*F + 92*Q"
            ),
        },
        "failing": [asdict(row) for row in failing],
    }


def write_failing_tsv(report: dict[str, Any], path: Path) -> None:
    rows = report["failing"]
    path.parent.mkdir(parents=True, exist_ok=True)
    fieldnames = list(FailingLeaf.__annotations__)
    with path.open("w", encoding="utf-8", newline="") as handle:
        writer = csv.DictWriter(
            handle,
            fieldnames=fieldnames,
            delimiter="\t",
            lineterminator="\n",
        )
        writer.writeheader()
        writer.writerows(rows)


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument(
        "certificate",
        type=Path,
        nargs="?",
        default=Path("data/published_18_11_certificate.txt.gz"),
    )
    parser.add_argument("--m", type=int, default=DEFAULT_M)
    parser.add_argument("--json-out", type=Path)
    parser.add_argument("--failing-out", type=Path)
    parser.add_argument(
        "--ratio-graph",
        type=Path,
        help=(
            "complete quotient TSV with source, target, signed deltas and flips"
        ),
    )
    args = parser.parse_args()

    report = audit_archive(args.certificate, m=args.m)
    if args.ratio_graph is not None:
        vertices, edges = read_facet_ratio_graph(args.ratio_graph)
        report["ratio_graph"] = analyze_facet_ratio_graph(vertices, edges)
    rendered = json.dumps(report, indent=2, sort_keys=True) + "\n"
    print(rendered, end="")
    if args.json_out is not None:
        args.json_out.parent.mkdir(parents=True, exist_ok=True)
        args.json_out.write_text(rendered, encoding="utf-8")
    if args.failing_out is not None:
        write_failing_tsv(report, args.failing_out)
    if args.ratio_graph is not None and not report["ratio_graph"]["proof_ready"]:
        return 2
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
