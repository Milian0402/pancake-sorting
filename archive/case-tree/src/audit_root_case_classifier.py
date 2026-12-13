#!/usr/bin/env python3
"""Independently derive and check the nine-case root classifier.

The Gates-Papadimitriou controller inspects the maximal cyclic run at the top
and the two target-cycle neighbors exposed outside that run.  The resulting
decision tree is exhaustive for every nonterminal concrete stack:

* singleton top: a singleton neighbor gives case 1, a left block endpoint
  gives case 2, otherwise both neighbors are right endpoints and give case 3;
* block top: the outside neighbor of the top endpoint gives case 4 when it is
  a singleton and case 5 when it is a left endpoint.  Otherwise the outside
  neighbor of the bottom endpoint gives case 6 or 7 when it is a left or right
  block endpoint.  If it is a singleton, its order relative to the first
  outside block distinguishes cases 8 and 9.

The proof is the endpoint-type partition itself.  Exhaustive concrete
permutations through the configured size are retained as a regression check.
"""

from __future__ import annotations

import argparse
from collections import Counter
from dataclasses import dataclass
from itertools import permutations


State = tuple[int, ...]
Run = tuple[int, ...]


@dataclass(frozen=True, slots=True)
class RootCaseAudit:
    minimum_size: int
    maximum_size: int
    permutation_count: int
    terminal_count: int
    nonterminal_count: int
    case_counts: tuple[tuple[int, int], ...]
    all_cases_reached: bool
    classification_total: bool
    classification_unique: bool
    source_decision_tree_encoded: bool
    failures: tuple[tuple, ...]

    @property
    def complete(self) -> bool:
        return (
            not self.failures
            and self.permutation_count == self.terminal_count + self.nonterminal_count
            and self.all_cases_reached
            and self.classification_total
            and self.classification_unique
            and self.source_decision_tree_encoded
        )


def target_neighbors(value: int, size: int) -> tuple[int, int]:
    return ((value - 1) % size, (value + 1) % size)


def target_adjacent(left: int, right: int, size: int) -> bool:
    return right in target_neighbors(left, size)


def maximal_runs(state: State) -> tuple[Run, ...]:
    size = len(state)
    runs: list[list[int]] = [[state[0]]]
    for left, right in zip(state, state[1:]):
        if target_adjacent(left, right, size):
            runs[-1].append(right)
        else:
            runs.append([right])
    return tuple(tuple(run) for run in runs)


def outside_neighbor(endpoint: int, inside: int, size: int) -> int:
    neighbors = target_neighbors(endpoint, size)
    if inside not in neighbors:
        raise ValueError("run interior is not target-adjacent")
    return neighbors[0] if neighbors[1] == inside else neighbors[1]


def endpoint_role(
    value: int,
    runs: tuple[Run, ...],
) -> tuple[str, int]:
    for index, run in enumerate(runs):
        if value not in run:
            continue
        if len(run) == 1:
            return "singleton", index
        if run[0] == value:
            return "left", index
        if run[-1] == value:
            return "right", index
        raise ValueError("target neighbor is internal to another maximal run")
    raise ValueError("target neighbor is absent")


def classify_root_case(state: State) -> int | None:
    """Return one of cases 1..9, or ``None`` for a one-run terminal stack."""
    if len(state) < 4 or set(state) != set(range(len(state))):
        raise ValueError("state must be a permutation of range(n), n>=4")
    runs = maximal_runs(state)
    if len(runs) == 1:
        return None
    size = len(state)
    top = runs[0]
    if len(top) == 1:
        roles = [endpoint_role(value, runs) for value in target_neighbors(top[0], size)]
        if any(role == "singleton" for role, _ in roles):
            return 1
        if any(role == "left" for role, _ in roles):
            return 2
        if all(role == "right" for role, _ in roles):
            return 3
        raise ValueError(f"unclassified singleton top roles {roles}")

    left_outside = outside_neighbor(top[0], top[1], size)
    right_outside = outside_neighbor(top[-1], top[-2], size)
    left_role, left_index = endpoint_role(left_outside, runs)
    if left_role == "singleton":
        return 4
    if left_role == "left":
        return 5
    if left_role != "right":
        raise ValueError(f"unclassified left outside role {left_role}")

    right_role, right_index = endpoint_role(right_outside, runs)
    if right_role == "left":
        return 6
    if right_role == "right":
        return 7
    if right_role != "singleton":
        raise ValueError(f"unclassified right outside role {right_role}")
    return 8 if left_index < right_index else 9


def validate_classification(state: State, case: int) -> bool:
    """Check the selected case directly from endpoint roles."""
    runs = maximal_runs(state)
    size = len(state)
    top = runs[0]
    if len(top) == 1:
        roles = [endpoint_role(value, runs)[0] for value in target_neighbors(top[0], size)]
        predicates = {
            1: "singleton" in roles,
            2: "singleton" not in roles and "left" in roles,
            3: roles.count("right") == 2,
        }
        return predicates.get(case, False)

    left_outside = outside_neighbor(top[0], top[1], size)
    right_outside = outside_neighbor(top[-1], top[-2], size)
    left_role, left_index = endpoint_role(left_outside, runs)
    right_role, right_index = endpoint_role(right_outside, runs)
    predicates = {
        4: left_role == "singleton",
        5: left_role == "left",
        6: left_role == "right" and right_role == "left",
        7: left_role == "right" and right_role == "right",
        8: (
            left_role == "right"
            and right_role == "singleton"
            and left_index < right_index
        ),
        9: (
            left_role == "right"
            and right_role == "singleton"
            and right_index < left_index
        ),
    }
    return predicates.get(case, False)


def validate_symbolic_decision_partition() -> tuple[bool, bool]:
    """Prove totality and uniqueness over the endpoint-role universe.

    A target neighbor of the top run cannot be internal to another maximal
    run: its two target-cycle edges would already be consumed inside that run.
    The only possible roles are therefore singleton, left endpoint and right
    endpoint.  The order bit in the final branch is strict because the two
    outside neighbors are distinct objects outside the top run.
    """
    selected: list[list[int]] = []
    roles = ("singleton", "left", "right")
    for first in roles:
        for second in roles:
            selected.append(
                [
                    case
                    for case, applies in {
                        1: "singleton" in (first, second),
                        2: (
                            "singleton" not in (first, second)
                            and "left" in (first, second)
                        ),
                        3: first == second == "right",
                    }.items()
                    if applies
                ]
            )

    for left_role in roles:
        for right_role in roles:
            order_options = ("left_before_right", "right_before_left")
            for order in order_options:
                selected.append(
                    [
                        case
                        for case, applies in {
                            4: left_role == "singleton",
                            5: left_role == "left",
                            6: left_role == "right" and right_role == "left",
                            7: left_role == "right" and right_role == "right",
                            8: (
                                left_role == "right"
                                and right_role == "singleton"
                                and order == "left_before_right"
                            ),
                            9: (
                                left_role == "right"
                                and right_role == "singleton"
                                and order == "right_before_left"
                            ),
                        }.items()
                        if applies
                    ]
                )
    return all(selected), all(len(cases) == 1 for cases in selected)


def collect_root_case_audit(
    minimum_size: int = 4,
    maximum_size: int = 9,
) -> RootCaseAudit:
    if minimum_size < 4 or maximum_size < minimum_size:
        raise ValueError("require 4 <= minimum_size <= maximum_size")
    symbolic_total, symbolic_unique = validate_symbolic_decision_partition()
    cases: Counter[int] = Counter()
    permutations_checked = terminal = nonterminal = 0
    failures: list[tuple] = []
    for size in range(minimum_size, maximum_size + 1):
        for state in permutations(range(size)):
            permutations_checked += 1
            try:
                case = classify_root_case(state)
            except ValueError as error:
                failures.append((size, state, "classification", str(error)))
                continue
            if case is None:
                terminal += 1
                continue
            nonterminal += 1
            cases[case] += 1
            if not validate_classification(state, case):
                failures.append((size, state, "predicate", case))

    all_cases = set(cases) == set(range(1, 10))
    return RootCaseAudit(
        minimum_size=minimum_size,
        maximum_size=maximum_size,
        permutation_count=permutations_checked,
        terminal_count=terminal,
        nonterminal_count=nonterminal,
        case_counts=tuple(sorted(cases.items())),
        all_cases_reached=all_cases,
        classification_total=not failures and symbolic_total,
        classification_unique=not failures and symbolic_unique,
        source_decision_tree_encoded=symbolic_total and symbolic_unique,
        failures=tuple(failures),
    )


def render(audit: RootCaseAudit, verbose: bool = False) -> None:
    print(f"concrete sizes: {audit.minimum_size}..{audit.maximum_size}")
    print(f"permutations checked: {audit.permutation_count}")
    print(f"terminal one-run stacks: {audit.terminal_count}")
    print(f"nonterminal stacks: {audit.nonterminal_count}")
    print(
        "root case counts: "
        + ", ".join(f"{case}={count}" for case, count in audit.case_counts)
    )
    print(f"all nine cases reached: {str(audit.all_cases_reached).lower()}")
    print(f"classification total: {str(audit.classification_total).lower()}")
    print(f"classification unique: {str(audit.classification_unique).lower()}")
    print(
        "source decision tree encoded: "
        f"{str(audit.source_decision_tree_encoded).lower()}"
    )
    print(f"unresolved root classifications: {len(audit.failures)}")
    if verbose:
        for failure in audit.failures:
            print(f"  FAILURE: {failure}")
    print(f"VERDICT: {'CLEAN' if audit.complete else 'INCOMPLETE'}")


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--minimum-size", type=int, default=4)
    parser.add_argument("--maximum-size", type=int, default=9)
    parser.add_argument("--verbose", action="store_true")
    args = parser.parse_args()
    audit = collect_root_case_audit(args.minimum_size, args.maximum_size)
    render(audit, args.verbose)
    return 0 if audit.complete else 1


if __name__ == "__main__":
    raise SystemExit(main())
