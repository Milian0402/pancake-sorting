#!/usr/bin/env python3
"""Independent exhaustive verifier for the concrete nine-case classifier."""

from __future__ import annotations

import argparse
from collections import Counter
from itertools import permutations


EXPECTED = {
    "minimum_size": 4,
    "maximum_size": 9,
    "permutations": 409_104,
    "terminal": 78,
    "nonterminal": 409_026,
    "case_1": 279_528,
    "case_2": 17_638,
    "case_3": 7_654,
    "case_4": 73_652,
    "case_5": 15_316,
    "case_6": 2_592,
    "case_7": 3_384,
    "case_8": 5_962,
    "case_9": 3_300,
}


def adjacent(left: int, right: int, size: int) -> bool:
    return (left - right) % size in (1, size - 1)


def decompose(state: tuple[int, ...]) -> tuple[tuple[int, ...], ...]:
    size = len(state)
    cuts = [0]
    cuts.extend(
        index
        for index in range(1, size)
        if not adjacent(state[index - 1], state[index], size)
    )
    cuts.append(size)
    return tuple(
        state[left:right] for left, right in zip(cuts, cuts[1:])
    )


def role(value: int, runs: tuple[tuple[int, ...], ...]) -> tuple[str, int]:
    index = next(index for index, run in enumerate(runs) if value in run)
    run = runs[index]
    if len(run) == 1:
        return "S", index
    if value == run[0]:
        return "L", index
    if value == run[-1]:
        return "R", index
    raise ValueError("outside target neighbor became internal")


def other_neighbor(endpoint: int, interior: int, size: int) -> int:
    before = (endpoint - 1) % size
    after = (endpoint + 1) % size
    if interior == before:
        return after
    if interior == after:
        return before
    raise ValueError("invalid run interior")


def decision_predicates(state: tuple[int, ...]) -> tuple[bool, ...] | None:
    runs = decompose(state)
    if len(runs) == 1:
        return None
    size = len(state)
    top = runs[0]
    if len(top) == 1:
        neighbors = ((top[0] - 1) % size, (top[0] + 1) % size)
        roles = [role(value, runs)[0] for value in neighbors]
        return (
            "S" in roles,
            "S" not in roles and "L" in roles,
            roles == ["R", "R"],
            False,
            False,
            False,
            False,
            False,
            False,
        )

    a = other_neighbor(top[0], top[1], size)
    d = other_neighbor(top[-1], top[-2], size)
    a_role, a_position = role(a, runs)
    d_role, d_position = role(d, runs)
    return (
        False,
        False,
        False,
        a_role == "S",
        a_role == "L",
        a_role == "R" and d_role == "L",
        a_role == "R" and d_role == "R",
        a_role == "R" and d_role == "S" and a_position < d_position,
        a_role == "R" and d_role == "S" and d_position < a_position,
    )


def verify(minimum_size: int = 4, maximum_size: int = 9) -> dict[str, object]:
    if (minimum_size, maximum_size) != (4, 9):
        raise ValueError("independent retained census requires sizes 4..9")
    counts: Counter[str] = Counter()
    for size in range(minimum_size, maximum_size + 1):
        for state in permutations(range(size)):
            counts["permutations"] += 1
            predicates = decision_predicates(state)
            if predicates is None:
                counts["terminal"] += 1
                continue
            selected = [index + 1 for index, applies in enumerate(predicates) if applies]
            if len(selected) != 1:
                raise ValueError(
                    f"root decision is not unique for {state}: {selected}"
                )
            counts["nonterminal"] += 1
            counts[f"case_{selected[0]}"] += 1
    counts["minimum_size"] = minimum_size
    counts["maximum_size"] = maximum_size
    if dict(counts) != EXPECTED:
        changed = {
            key: counts[key]
            for key, expected in EXPECTED.items()
            if counts[key] != expected
        }
        extra = sorted(set(counts) - set(EXPECTED))
        raise ValueError(f"root case census changed: {changed}, extra={extra}")
    return {
        "verified": True,
        **EXPECTED,
        "all_nine_cases_reached": True,
        "classification_total": True,
        "classification_unique": True,
        "root_coverage_independently_derived": True,
    }


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--minimum-size", type=int, default=4)
    parser.add_argument("--maximum-size", type=int, default=9)
    args = parser.parse_args()
    for key, value in verify(args.minimum_size, args.maximum_size).items():
        print(f"{key}: {value}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
