#!/usr/bin/env python3
"""Independent checks for the cyclic symbolic expansion and final reduction."""

from __future__ import annotations

import argparse
import itertools
from collections import defaultdict

from cyclic_cases import Case, canonical, case_key, expand, is_terminal, load_cases, roots, validate


def cyclic_adjacent(a: int, b: int, n: int) -> bool:
    return (a - b) % n in (1, n - 1)


def runs_of(permutation: tuple[int, ...]) -> list[tuple[int, int, int, int]]:
    n = len(permutation)
    runs = []
    start = 0
    while start < n:
        end = start
        while end + 1 < n and cyclic_adjacent(permutation[end], permutation[end + 1], n):
            end += 1
        runs.append((start, end, permutation[start], permutation[end]))
        start = end + 1
    return runs


def matches(case: Case, permutation: tuple[int, ...]) -> bool:
    """Reference matcher, intentionally independent of expansion internals."""
    n = len(permutation)
    runs = runs_of(permutation)
    tokens = [token for token in case.tokens if token is not None]
    gaps_before: list[bool] = []
    pending_gap = False
    seen_token = False
    for token in case.tokens:
        if token is None:
            pending_gap = True
        else:
            gaps_before.append(pending_gap if seen_token else False)
            pending_gap = False
            seen_token = True
    trailing_gap = pending_gap

    def constraints_ok(assignment: dict[int, int]) -> bool:
        if len(set(assignment.values())) != len(assignment):
            return False
        return all(cyclic_adjacent(assignment[a], assignment[b], n) for a, b in case.edges)

    def assign(token_index: int, run_index: int, values: dict[int, int]) -> bool:
        if token_index == len(tokens):
            return (trailing_gap or run_index == len(runs)) and constraints_ok(values)
        if token_index == 0:
            candidates = range(0, min(1, len(runs)))
        elif gaps_before[token_index]:
            candidates = range(run_index, len(runs))
        else:
            candidates = range(run_index, min(run_index + 1, len(runs)))
        for selected in candidates:
            start, end, top, bottom = runs[selected]
            a, b = tokens[token_index]
            length = end - start + 1
            if a == b:
                if length != 1:
                    continue
                additions = {a: top}
            else:
                if length < 2:
                    continue
                additions = {a: top, b: bottom}
            if any(node in values and values[node] != value for node, value in additions.items()):
                continue
            updated = dict(values)
            updated.update(additions)
            if len(set(updated.values())) != len(updated):
                continue
            if any(a in updated and b in updated and not cyclic_adjacent(updated[a], updated[b], n)
                   for a, b in case.edges):
                continue
            if assign(token_index + 1, selected + 1, updated):
                return True
        return False

    return assign(0, 0, {})


def flip(permutation: tuple[int, ...], length: int) -> tuple[int, ...]:
    return tuple(reversed(permutation[:length])) + permutation[length:]


def terminal_sort_sequence(permutation: tuple[int, ...]) -> tuple[int, ...]:
    """At most four flips for a permutation that is one cyclic run."""
    n = len(permutation)
    if permutation == tuple(range(1, n + 1)):
        return ()
    direction = 1 if (permutation[1] - permutation[0]) % n == 1 else -1
    if direction == 1:
        # permutation = A B, A=[k..n], B=[1..k-1]
        split = n - permutation[0] + 1
        return tuple(length for length in (split, n, n - split) if length > 1)
    # permutation = B^R A^R, B=[1..k], A=[k+1..n]
    k = permutation[0]
    return tuple(length for length in (n, n - k, n, k) if length > 1)


def check_terminal(nmax: int) -> None:
    identity_cache = {n: tuple(range(1, n + 1)) for n in range(3, nmax + 1)}
    checked = 0
    for n in range(3, nmax + 1):
        for permutation in itertools.permutations(range(1, n + 1)):
            if len(runs_of(permutation)) != 1:
                continue
            sequence = terminal_sort_sequence(permutation)
            if len(sequence) > 4:
                raise AssertionError((permutation, sequence))
            current = permutation
            for length in sequence:
                current = flip(current, length)
            if current != identity_cache[n]:
                raise AssertionError((permutation, sequence, current))
            checked += 1
    print(f"terminal: checked={checked} nmax={nmax} errors=0")


def reachable_cases(rounds: int) -> list[Case]:
    seen = set(roots())
    frontier = set(roots())
    for _ in range(rounds):
        following = set()
        for case in frontier:
            if case.cycle:
                continue
            children, endpoint = expand(case)
            if endpoint is not None:
                following.update(children)
        following -= seen
        seen.update(following)
        frontier = following
    return sorted(seen, key=case_key)


def check_expansion(rounds: int, nmax: int) -> None:
    cases = reachable_cases(rounds)
    checked_pairs = 0
    matching_parents = 0
    for case in cases:
        validate(case)
        if case.cycle:
            continue
        children, endpoint = expand(case)
        if endpoint is None:
            continue
        for n in range(3, nmax + 1):
            for permutation in itertools.permutations(range(1, n + 1)):
                parent_match = matches(case, permutation)
                child_matches = [matches(child, permutation) for child in children]
                if parent_match:
                    matching_parents += 1
                    if not any(child_matches):
                        raise AssertionError(("coverage", case, endpoint, permutation))
                if any(child_matches) and not parent_match:
                    raise AssertionError(("validity", case, endpoint, permutation))
                checked_pairs += 1
    print(
        f"expansion: cases={len(cases)} pairs={checked_pairs} "
        f"matching_parents={matching_parents} errors=0"
    )


def check_files(parents_path: str, children_path: str) -> None:
    parents = {case_id: case for case_id, _, case in load_cases(parents_path)}
    expected: dict[Case, set[str]] = defaultdict(set)
    for parent_id, case in parents.items():
        children, endpoint = expand(case)
        if endpoint is not None:
            for child in children:
                expected[child].add(parent_id)
    actual: dict[Case, set[str]] = defaultdict(set)
    for _, parent_text, case in load_cases(children_path):
        actual[case].update(filter(None, parent_text.split(",")))
    if expected != actual:
        missing = set(expected) - set(actual)
        extra = set(actual) - set(expected)
        wrong = {case for case in expected.keys() & actual.keys() if expected[case] != actual[case]}
        raise AssertionError(f"file mismatch: missing={len(missing)} extra={len(extra)} parents={len(wrong)}")
    print(f"files: parents={len(parents)} children={len(actual)} errors=0")


def main() -> int:
    parser = argparse.ArgumentParser()
    sub = parser.add_subparsers(dest="command", required=True)
    terminal = sub.add_parser("terminal")
    terminal.add_argument("--nmax", type=int, default=9)
    model = sub.add_parser("model")
    model.add_argument("--rounds", type=int, default=3)
    model.add_argument("--nmax", type=int, default=7)
    files = sub.add_parser("files")
    files.add_argument("parents")
    files.add_argument("children")
    args = parser.parse_args()
    if args.command == "terminal":
        check_terminal(args.nmax)
    elif args.command == "model":
        check_expansion(args.rounds, args.nmax)
    else:
        check_files(args.parents, args.children)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
