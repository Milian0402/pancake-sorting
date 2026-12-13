#!/usr/bin/env python3
"""Independently verify certificates for an end-aware cyclic-run potential.

The candidate search treats every symbolic gap as one opaque object. That is
not enough to justify end credits: a gap can be empty, or its exposed run can
be a singleton or a block, and the same gap is transported and reversed by a
prefix flip. This verifier preserves gap identity and orientation and checks
all relevant endpoint assignments.

For a concrete cyclic-run partition use

    Phi = A*S + B*B - E*T,

where T is the number of stack ends occupied by nonsingleton runs. Runs hidden
inside gaps contribute the same base potential before and after a symbolic
macro unless an additional adjacency is formed. Such additional merges can
only lower Phi, so it is sound to omit them. The only uncancelled hidden term
is T, which is checked exactly here.

A gap has five conservative endpoint states:

    empty, SS, SB, BS, BB.

Checking all five permits impossible combinations and is therefore
conservative. Only gaps in an end prefix or suffix of the initial or final
symbolic state can affect T, so unrelated gaps need not be enumerated.
"""

from __future__ import annotations

import argparse
import csv
import itertools
from dataclasses import dataclass
from pathlib import Path
from typing import Iterable, Optional, Sequence

Token = Optional[tuple[int, int]]
Edge = tuple[int, int]

# None means an empty gap. Otherwise the tuple gives the block bit at the
# gap's left and right endpoints, respectively.
GAP_STATES: tuple[Optional[tuple[int, int]], ...] = (
    None,
    (0, 0),
    (0, 1),
    (1, 0),
    (1, 1),
)


@dataclass(frozen=True)
class Verification:
    slack: int
    min_delta_ends: int
    relevant_gaps: int
    final_objects: tuple[tuple, ...]


@dataclass(frozen=True)
class CaseRow:
    case_id: str
    tokens: tuple[Token, ...]
    edges: frozenset[Edge]


def normalized_edge(a: int, b: int) -> Edge:
    return (a, b) if a < b else (b, a)


def parse_tokens(text: str) -> tuple[Token, ...]:
    tokens: list[Token] = []
    for item in text.split(";"):
        if item == "g":
            tokens.append(None)
        else:
            a, b = map(int, item.split(","))
            tokens.append((a, b))
    return tuple(tokens)


def parse_edges(text: str) -> frozenset[Edge]:
    if not text:
        return frozenset()
    return frozenset(
        normalized_edge(*map(int, item.split("-"))) for item in text.split(",")
    )


def load_cases(path: str | Path) -> dict[str, CaseRow]:
    cases: dict[str, CaseRow] = {}
    with Path(path).open(newline="") as handle:
        for row in csv.DictReader(handle, delimiter="\t"):
            case_id = row["id"]
            if case_id in cases:
                raise ValueError(f"duplicate case id: {case_id}")
            cases[case_id] = CaseRow(
                case_id=case_id,
                tokens=parse_tokens(row["tokens"]),
                edges=parse_edges(row.get("edges", "")),
            )
    return cases


def objects_with_gap_ids(tokens: Sequence[Token]) -> tuple[tuple[tuple, ...], int]:
    objects: list[tuple] = []
    gap_id = 0
    for token in tokens:
        if token is None:
            # (kind, identity, orientation), orientation 0 is initial.
            objects.append(("g", gap_id, 0))
            gap_id += 1
        else:
            objects.append(("t", token[0], token[1]))
    return tuple(objects), gap_id


def reverse_object(obj: tuple) -> tuple:
    if obj[0] == "g":
        return ("g", obj[1], 1 - obj[2])
    return ("t", obj[2], obj[1])


def advance(state: Sequence[tuple], cut: int, edges: frozenset[Edge]) -> tuple[tuple, ...]:
    if cut < 1 or cut > len(state):
        raise ValueError(f"cut {cut} is outside a state of size {len(state)}")

    reversed_prefix = [reverse_object(obj) for obj in reversed(state[:cut])]
    sequence = reversed_prefix + list(state[cut:])
    collapsed: list[tuple] = []
    for obj in sequence:
        if obj[0] == "t" and collapsed and collapsed[-1][0] == "t":
            previous = collapsed[-1]
            if normalized_edge(previous[2], obj[1]) in edges:
                collapsed[-1] = ("t", previous[1], obj[2])
                continue
        collapsed.append(obj)
    return tuple(collapsed)


def tracked_base_potential(
    state: Sequence[tuple], singleton_weight: int, block_weight: int
) -> int:
    value = 0
    for obj in state:
        if obj[0] != "t":
            continue
        value += singleton_weight if obj[1] == obj[2] else block_weight
    return value


def relevant_gap_ids(initial: Sequence[tuple], final: Sequence[tuple]) -> tuple[int, ...]:
    relevant: set[int] = set()
    for state in (initial, final):
        for sequence in (state, tuple(reversed(state))):
            for obj in sequence:
                if obj[0] == "t":
                    break
                relevant.add(obj[1])
    return tuple(sorted(relevant))


def end_block_bit(
    state: Sequence[tuple],
    side: int,
    assignment: Sequence[Optional[tuple[int, int]]],
) -> int:
    """Return the block bit at top (side=0) or bottom (side=1)."""
    sequence: Iterable[tuple] = state if side == 0 else reversed(state)
    for obj in sequence:
        if obj[0] == "t":
            return int(obj[1] != obj[2])

        gap_state = assignment[obj[1]]
        if gap_state is None:
            continue
        orientation = obj[2]
        endpoint = orientation if side == 0 else 1 - orientation
        return gap_state[endpoint]
    raise ValueError("a concrete stack cannot consist only of empty gaps")


def verify_path(
    tokens: Sequence[Token],
    edges: frozenset[Edge],
    path: Sequence[int],
    *,
    singleton_weight: int = 13,
    block_weight: int = 26,
    end_credit: int = 2,
    flip_cost: int = 8,
) -> Verification:
    initial, gap_count = objects_with_gap_ids(tokens)
    state = initial
    for step, cut in enumerate(path, 1):
        following = advance(state, cut, edges)
        if following == state:
            raise ValueError(f"step {step} is a symbolic no-op")
        state = following

    base_drop = tracked_base_potential(
        initial, singleton_weight, block_weight
    ) - tracked_base_potential(state, singleton_weight, block_weight)

    relevant = relevant_gap_ids(initial, state)
    assignment: list[Optional[tuple[int, int]]] = [None] * gap_count
    min_delta_ends = 3

    for values in itertools.product(GAP_STATES, repeat=len(relevant)):
        for gap_id, value in zip(relevant, values):
            assignment[gap_id] = value

        before_ends = end_block_bit(initial, 0, assignment) + end_block_bit(
            initial, 1, assignment
        )
        after_ends = end_block_bit(state, 0, assignment) + end_block_bit(
            state, 1, assignment
        )
        min_delta_ends = min(min_delta_ends, after_ends - before_ends)

    # Phi(before) - Phi(after) = base_drop + E*(T_after - T_before).
    slack = base_drop + end_credit * min_delta_ends - flip_cost * len(path)
    return Verification(slack, min_delta_ends, len(relevant), state)


def parse_path(text: str) -> tuple[int, ...]:
    return tuple(int(item) for item in text.split(",") if item)


def verify_files(
    cases_path: str | Path,
    results_path: str | Path,
    *,
    singleton_weight: int,
    block_weight: int,
    end_credit: int,
    flip_cost: int,
    details_out: str | Path | None = None,
) -> int:
    cases = load_cases(cases_path)
    seen: set[str] = set()
    details: list[dict[str, object]] = []
    verified = 0
    unchecked = 0
    errors = 0
    minimum_slack: int | None = None

    with Path(results_path).open(newline="") as handle:
        for row_number, row in enumerate(csv.DictReader(handle, delimiter="\t"), 2):
            case_id = row["id"]
            if case_id not in cases:
                print(f"results line {row_number}: unknown case {case_id}")
                errors += 1
                continue
            if case_id in seen:
                print(f"results line {row_number}: duplicate case {case_id}")
                errors += 1
                continue
            seen.add(case_id)

            if row["status"] != "pass":
                unchecked += 1
                continue

            try:
                path = parse_path(row.get("path", ""))
                declared_depth = int(row.get("depth", "0"))
                if not path or declared_depth != len(path):
                    raise ValueError("passing result needs a nonempty path of declared depth")
                case = cases[case_id]
                verification = verify_path(
                    case.tokens,
                    case.edges,
                    path,
                    singleton_weight=singleton_weight,
                    block_weight=block_weight,
                    end_credit=end_credit,
                    flip_cost=flip_cost,
                )
                details.append(
                    {
                        "id": case_id,
                        "slack": verification.slack,
                        "min_delta_ends": verification.min_delta_ends,
                        "relevant_gaps": verification.relevant_gaps,
                    }
                )
                if verification.slack < 0:
                    raise ValueError(
                        f"worst-case slack is {verification.slack} "
                        f"(delta ends {verification.min_delta_ends})"
                    )
                minimum_slack = (
                    verification.slack
                    if minimum_slack is None
                    else min(minimum_slack, verification.slack)
                )
                verified += 1
            except Exception as error:  # report all certificate failures together
                print(f"results line {row_number} ({case_id}): {error}")
                errors += 1

    if details_out is not None:
        with Path(details_out).open("w", newline="") as handle:
            writer = csv.DictWriter(
                handle,
                fieldnames=["id", "slack", "min_delta_ends", "relevant_gaps"],
                delimiter="\t",
            )
            writer.writeheader()
            writer.writerows(details)

    print(
        f"cases={len(cases)} results={len(seen)} verified={verified} "
        f"unchecked={unchecked} errors={errors} "
        f"minimum_slack={minimum_slack if minimum_slack is not None else 'n/a'}"
    )
    return 0 if errors == 0 else 1


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("cases")
    parser.add_argument("results")
    parser.add_argument("--singleton", type=int, default=13)
    parser.add_argument("--block", type=int, default=26)
    parser.add_argument("--end-credit", type=int, default=2)
    parser.add_argument("--flip-cost", type=int, default=8)
    parser.add_argument("--details-out")
    args = parser.parse_args()
    return verify_files(
        args.cases,
        args.results,
        singleton_weight=args.singleton,
        block_weight=args.block,
        end_credit=args.end_credit,
        flip_cost=args.flip_cost,
        details_out=args.details_out,
    )


if __name__ == "__main__":
    raise SystemExit(main())
