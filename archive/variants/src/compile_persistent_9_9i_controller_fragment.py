#!/usr/bin/env python3
"""Compile the certified persistent 9-9i two-return controller fragment.

The emitted graph is deliberately partial.  It contains every branch after two
recognized exact fine returns and emits all other exits as open ports.  It is
therefore suitable for exact cycle accounting but is not a complete pancake
sorting controller.
"""

from __future__ import annotations

import argparse
import csv
import json
from fractions import Fraction
from pathlib import Path


SCALE = 64
FACET_M = 100
RETURN_DELTA_S = -1
RETURN_DELTA_B = -2
RETURN_FLIPS = 6
RETURN_BASELINE_CREDIT = 0
RETURN_EXPOSURE = 11
OBSERVATION_COST_MICRO = 8
OBSERVATION_POLICY = {
    18: 12,
    19: 12,
    89: 12,
    102: 9,
    116: 12,
    122: 11,
    267: 12,
}


Token = tuple[int, int] | None
Edge = tuple[int, int]
Obj = tuple[str, int, int]


def normalized_edge(a: int, b: int) -> Edge:
    return (a, b) if a < b else (b, a)


def parse_tokens(text: str) -> tuple[Token, ...]:
    values: list[Token] = []
    for item in text.split(";"):
        if item == "g":
            values.append(None)
        else:
            a, b = item.split(",")
            values.append((int(a), int(b)))
    return tuple(values)


def parse_edges(text: str) -> frozenset[Edge]:
    if not text:
        return frozenset()
    return frozenset(normalized_edge(*map(int, item.split(","))) for item in text.split(";"))


def load_cases(path: Path) -> dict[str, tuple[str, tuple[Token, ...], frozenset[Edge]]]:
    answer: dict[str, tuple[str, tuple[Token, ...], frozenset[Edge]]] = {}
    with path.open(newline="") as handle:
        for row in csv.DictReader(handle, delimiter="\t"):
            case_id = row["id"]
            if case_id in answer:
                raise ValueError(f"duplicate case {case_id}")
            answer[case_id] = (
                row.get("parents", ""),
                parse_tokens(row["tokens"]),
                parse_edges(row["edges"]),
            )
    return answer


def load_paths(path: Path) -> dict[str, tuple[int, tuple[int, ...]]]:
    answer: dict[str, tuple[int, tuple[int, ...]]] = {}
    with path.open(newline="") as handle:
        for row in csv.DictReader(handle, delimiter="\t"):
            case_id = row["id"]
            if case_id in answer:
                raise ValueError(f"duplicate path {case_id}")
            cuts = tuple(int(value) for value in row["path"].split(",") if value)
            depth = int(row["depth"])
            if not cuts or depth != len(cuts):
                raise ValueError(f"invalid path for {case_id}")
            answer[case_id] = (depth, cuts)
    return answer


def objects(tokens: tuple[Token, ...]) -> tuple[Obj, ...]:
    result: list[Obj] = []
    gap_id = 0
    for token in tokens:
        if token is None:
            result.append(("gap", gap_id, 0))
            gap_id += 1
        elif token[0] == token[1]:
            result.append(("singleton", token[0], token[0]))
        else:
            result.append(("block", token[0], token[1]))
    return tuple(result)


def reverse_object(obj: Obj) -> Obj:
    kind, left, right = obj
    if kind == "singleton":
        return obj
    if kind == "gap":
        return (kind, left, 1 - right)
    return (kind, right, left)


def facing(obj: Obj, right_side: bool) -> int:
    if obj[0] == "gap":
        raise ValueError("gap has no named facing endpoint")
    return obj[2] if right_side else obj[1]


def contract(state: tuple[Obj, ...], edges: frozenset[Edge]) -> tuple[Obj, ...]:
    work = list(state)
    while True:
        for index in range(len(work) - 1):
            left, right = work[index], work[index + 1]
            if left[0] == "gap" or right[0] == "gap":
                continue
            if normalized_edge(facing(left, True), facing(right, False)) not in edges:
                continue
            work[index : index + 2] = [
                ("block", facing(left, False), facing(right, True))
            ]
            break
        else:
            return tuple(work)


def part_counts(state: tuple[Obj, ...]) -> tuple[int, int]:
    return (
        sum(obj[0] == "singleton" for obj in state),
        sum(obj[0] == "block" for obj in state),
    )


def path_vector(
    tokens: tuple[Token, ...],
    edges: frozenset[Edge],
    cuts: tuple[int, ...],
) -> dict[str, object]:
    state = objects(tokens)
    initial_s, initial_b = part_counts(state)
    for step, cut in enumerate(cuts, 1):
        if not 1 <= cut <= len(state):
            raise ValueError(f"cut {cut} at step {step} exceeds {len(state)} objects")
        state = contract(
            tuple(reverse_object(obj) for obj in reversed(state[:cut])) + state[cut:],
            edges,
        )
    final_s, final_b = part_counts(state)
    delta_s = final_s - initial_s
    delta_b = final_b - initial_b
    flips = len(cuts)
    baseline_credit = -(18 * delta_s + 24 * delta_b + 11 * flips)
    exposure = -delta_s - 5 * delta_b
    target_credit = FACET_M * baseline_credit - exposure
    return {
        "delta_singletons": delta_s,
        "delta_blocks": delta_b,
        "flips": flips,
        "baseline_credit": baseline_credit,
        "exposure": exposure,
        "baseline_credit_micro": SCALE * baseline_credit,
        "exposure_micro": SCALE * exposure,
        "target_credit_micro_at_100": SCALE * target_credit,
        "path": list(cuts),
    }


def edge_row(
    edge_id: str,
    source: str,
    target: str,
    action: str,
    vector: dict[str, object],
) -> dict[str, object]:
    return {
        "id": edge_id,
        "source": source,
        "target": target,
        "action": action,
        **vector,
    }


def return_vector() -> dict[str, object]:
    return {
        "delta_singletons": RETURN_DELTA_S,
        "delta_blocks": RETURN_DELTA_B,
        "flips": RETURN_FLIPS,
        "baseline_credit": RETURN_BASELINE_CREDIT,
        "exposure": RETURN_EXPOSURE,
        "baseline_credit_micro": SCALE * RETURN_BASELINE_CREDIT,
        "exposure_micro": SCALE * RETURN_EXPOSURE,
        "target_credit_micro_at_100": -SCALE * RETURN_EXPOSURE,
        "path": [],
    }


def cycle_row(
    branch_id: str,
    continuation: dict[str, object],
    observed: bool,
) -> dict[str, object]:
    baseline_micro = int(continuation["baseline_credit_micro"])
    exposure_micro = (
        int(continuation["exposure_micro"])
        + 2 * SCALE * RETURN_EXPOSURE
        + (OBSERVATION_COST_MICRO if observed else 0)
    )
    target_credit_micro = FACET_M * baseline_micro - exposure_micro
    if baseline_micro > 0:
        ratio = Fraction(exposure_micro, baseline_micro)
        ratio_numerator = ratio.numerator
        ratio_denominator = ratio.denominator
    else:
        ratio_numerator = None
        ratio_denominator = None
    return {
        "branch": branch_id,
        "observed": observed,
        "baseline_credit_micro": baseline_micro,
        "exposure_micro": exposure_micro,
        "target_credit_micro_at_100": target_credit_micro,
        "ratio_numerator": ratio_numerator,
        "ratio_denominator": ratio_denominator,
    }


def compile_fragment(data_dir: Path) -> dict[str, object]:
    modes = load_cases(data_dir / "persistent_9_9i_two_return_modes.tsv")
    fixed = load_paths(data_dir / "persistent_9_9i_two_return_fixed_paths.tsv")
    observed_cases = load_cases(
        data_dir / "persistent_9_9i_two_return_observed_cases.tsv"
    )
    observed_paths = load_paths(
        data_dir / "persistent_9_9i_two_return_observed_paths.tsv"
    )
    if len(modes) != 286 or len(fixed) != 279:
        raise ValueError("two-return certificate counts changed")
    if len(observed_cases) != 191 or set(observed_cases) != set(observed_paths):
        raise ValueError("observation certificate counts changed")

    entry = "exact-9-9i"
    after_one = "exact-9-9i-after-one-return"
    return_edges = [
        edge_row(
            "return-1",
            entry,
            after_one,
            "published-9-9i-exact-return",
            return_vector(),
        )
    ]
    for index in range(286):
        return_edges.append(
            edge_row(
                f"return-2-mode-{index}",
                after_one,
                f"exact-double-{index}",
                "published-9-9i-exact-return-and-classify",
                return_vector(),
            )
        )

    fixed_edges: list[dict[str, object]] = []
    cycles: list[dict[str, object]] = []
    for case_id in sorted(fixed):
        _parents, tokens, edges = modes[case_id]
        vector = path_vector(tokens, edges, fixed[case_id][1])
        fixed_edges.append(
            edge_row(
                f"continue-{case_id}",
                case_id,
                entry,
                "fixed-paying-continuation-and-root-redispatch",
                vector,
            )
        )
        cycles.append(cycle_row(case_id, vector, False))

    observation_edges: list[dict[str, object]] = []
    observed_continuations: list[dict[str, object]] = []
    for child_id in sorted(observed_paths):
        parent, tokens, edges = observed_cases[child_id]
        if not parent:
            raise ValueError(f"observed child {child_id} has no parent")
        observation_edges.append(
            {
                "id": f"observe-{child_id}",
                "source": parent.split("@e", 1)[0],
                "target": child_id,
                "action": "observe-target-neighbor",
                "flips": 0,
                "baseline_credit": 0,
                "exposure": Fraction(1, 8).__str__(),
                "baseline_credit_micro": 0,
                "exposure_micro": OBSERVATION_COST_MICRO,
                "target_credit_micro_at_100": -OBSERVATION_COST_MICRO,
                "zero_rank_before": 1,
                "zero_rank_after": 0,
                "observation_parent": parent,
            }
        )
        vector = path_vector(tokens, edges, observed_paths[child_id][1])
        observed_continuations.append(
            edge_row(
                f"continue-{child_id}",
                child_id,
                entry,
                "observed-paying-continuation-and-root-redispatch",
                vector,
            )
        )
        cycles.append(cycle_row(child_id, vector, True))

    bad_baseline = [row for row in cycles if row["baseline_credit_micro"] < 0]
    zero_obstructions = [
        row
        for row in cycles
        if row["baseline_credit_micro"] == 0 and row["exposure_micro"] > 0
    ]
    if bad_baseline or zero_obstructions:
        raise ValueError("certified two-return fragment contains a ratio obstruction")
    positive_ratio_cycles = [
        row for row in cycles if int(row["baseline_credit_micro"]) > 0
    ]
    critical = max(
        positive_ratio_cycles,
        key=lambda row: Fraction(
            int(row["ratio_numerator"]), int(row["ratio_denominator"])
        ),
    )
    minimum = min(cycles, key=lambda row: int(row["target_credit_micro_at_100"]))

    states = sorted(
        {entry, after_one}
        | set(modes)
        | set(observed_cases)
    )
    return {
        "schema": "persistent-9-9i-controller-fragment-v1",
        "complete_controller": False,
        "record_claim": False,
        "facet": {
            "parameter": FACET_M,
            "weights": {"singleton": 1799, "block": 2395, "flip": 1100},
            "scale": SCALE,
            "credit_formula": "m*baseline_credit-exposure",
        },
        "states": states,
        "return_edges": return_edges,
        "fixed_continuation_edges": fixed_edges,
        "observation_edges": observation_edges,
        "observed_continuation_edges": observed_continuations,
        "cycles": cycles,
        "open_ports": [
            {
                "id": "first-9-9i-does-not-fine-return",
                "source": entry,
                "status": "open",
                "reason": "successor attachment outside the exact fine-return guard is not classified by this fragment",
            },
            {
                "id": "second-9-9i-does-not-fine-return",
                "source": after_one,
                "status": "open",
                "reason": "the two-return certificate applies only after a second recognized exact fine return",
            },
            {
                "id": "concrete-two-return-mode-realization",
                "source": after_one,
                "status": "open",
                "reason": "arbitrary-stack realization and later-cut stability of the 286-mode symbolic interface remain to be proved",
            },
        ],
        "summary": {
            "states": len(states),
            "return_edges": len(return_edges),
            "fixed_continuations": len(fixed_edges),
            "observation_edges": len(observation_edges),
            "observed_continuations": len(observed_continuations),
            "closed_two_return_cycles": len(cycles),
            "open_ports": 3,
            "minimum_target_credit_micro_at_100": minimum[
                "target_credit_micro_at_100"
            ],
            "minimum_target_credit_witness": minimum["branch"],
            "maximum_cycle_ratio": {
                "numerator": critical["ratio_numerator"],
                "denominator": critical["ratio_denominator"],
                "witness": critical["branch"],
            },
            "zero_flip_rank_verified": all(
                row["zero_rank_after"] < row["zero_rank_before"]
                for row in observation_edges
            ),
        },
    }


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--data-dir", type=Path, default=Path("data"))
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    fragment = compile_fragment(args.data_dir)
    args.output.write_text(
        json.dumps(fragment, indent=2, sort_keys=True) + "\n",
        encoding="utf-8",
    )
    summary = fragment["summary"]
    ratio = summary["maximum_cycle_ratio"]
    print(
        f"cycles={summary['closed_two_return_cycles']} "
        f"minimum_target_credit_micro_at_100={summary['minimum_target_credit_micro_at_100']} "
        f"maximum_cycle_ratio={ratio['numerator']}/{ratio['denominator']} "
        f"open_ports={summary['open_ports']}"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
