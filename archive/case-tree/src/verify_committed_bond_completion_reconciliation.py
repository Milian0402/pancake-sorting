#!/usr/bin/env python3
"""Independently reconcile the exact-double-0 completion witness.

The maximal-run counterexample is real, but it does not apply to the marked
committed-bond potential.  This verifier enumerates every Hamiltonian target
cycle completing the committed target forest, replays the fixed object word,
and checks both endpoint conventions without importing either certificate
builder or the maximal-run obstruction verifier.
"""
from __future__ import annotations

import argparse
import csv
import itertools
import json
from pathlib import Path

MODE_ID = "exact-double-0"
SINGLETON = 1799
BLOCK = 2395
FLIP = 1100
SCALE = 64
TWO_RETURN_DEBT = 22
OBSERVATION_CHARGE_MICRO = 8

TOKENS: tuple[tuple[int, int] | None, ...] = (
    (0, 1),
    None,
    (2, 2),
    None,
    (3, 3),
    None,
    (4, 4),
    (5, 6),
    None,
    (7, 7),
    None,
    (8, 9),
    None,
    (10, 11),
    None,
    (12, 13),
    None,
)
DECLARED = frozenset({(0, 6), (1, 4), (2, 9), (3, 11), (4, 7), (5, 13)})
OBJECT_CUTS = (12, 9, 11, 6, 14, 8, 11)
DISPLAYED_CYCLE = (12, 13, 5, 6, 0, 1, 4, 7, 8, 9, 2, 3, 11, 10)
EXPECTED_PHYSICAL_CUTS = (10, 7, 10, 6, 14, 6, 13)
EXPECTED_FINAL = (8, 9, 2, 1, 0, 6, 5, 13, 12, 11, 10, 3, 4, 7)


def edge(a: int, b: int) -> tuple[int, int]:
    return (a, b) if a < b else (b, a)


def parse_tokens(text: str) -> tuple[tuple[int, int] | None, ...]:
    result: list[tuple[int, int] | None] = []
    for item in text.split(";"):
        if item == "g":
            result.append(None)
        else:
            left, right = map(int, item.split(","))
            result.append((left, right))
    return tuple(result)


def parse_edges(text: str) -> frozenset[tuple[int, int]]:
    if not text:
        return frozenset()
    return frozenset(edge(*map(int, item.split("-"))) for item in text.split(","))


def check_committed_artifacts(data_dir: Path) -> None:
    with (data_dir / "persistent_9_9i_two_return_modes.tsv").open(
        newline="", encoding="utf-8"
    ) as handle:
        modes = {
            row["id"]: (parse_tokens(row["tokens"]), parse_edges(row["edges"]))
            for row in csv.DictReader(handle, delimiter="\t")
        }
    with (data_dir / "persistent_9_9i_two_return_fixed_paths.tsv").open(
        newline="", encoding="utf-8"
    ) as handle:
        paths = {
            row["id"]: (int(row["depth"]), tuple(map(int, row["path"].split(","))))
            for row in csv.DictReader(handle, delimiter="\t")
        }
    if modes.get(MODE_ID) != (TOKENS, DECLARED):
        raise AssertionError("committed mode no longer matches exact-double-0")
    if paths.get(MODE_ID) != (len(OBJECT_CUTS), OBJECT_CUTS):
        raise AssertionError("committed word no longer matches exact-double-0")


def token_edges() -> frozenset[tuple[int, int]]:
    return frozenset(
        edge(left, right)
        for token in TOKENS
        if token is not None
        for left, right in (token,)
        if left != right
    )


def adjacency(edges: frozenset[tuple[int, int]]) -> dict[int, set[int]]:
    result = {value: set() for value in range(14)}
    for left, right in edges:
        result[left].add(right)
        result[right].add(left)
    return result


def forest_paths(edges: frozenset[tuple[int, int]]) -> tuple[tuple[int, ...], ...]:
    graph = adjacency(edges)
    if any(len(neighbors) > 2 for neighbors in graph.values()):
        raise AssertionError("target forest has degree greater than two")
    seen: set[int] = set()
    paths: list[tuple[int, ...]] = []
    for start in range(14):
        if start in seen:
            continue
        component: set[int] = set()
        pending = [start]
        while pending:
            value = pending.pop()
            if value in component:
                continue
            component.add(value)
            pending.extend(graph[value] - component)
        endpoints = sorted(value for value in component if len(graph[value]) <= 1)
        if len(component) > 1 and len(endpoints) != 2:
            raise AssertionError("target forest component is not a path")
        current = endpoints[0] if endpoints else start
        previous: int | None = None
        word: list[int] = []
        while True:
            word.append(current)
            seen.add(current)
            choices = graph[current] - ({previous} if previous is not None else set())
            if not choices:
                break
            if len(choices) != 1:
                raise AssertionError("ambiguous path traversal")
            previous, current = current, next(iter(choices))
        paths.append(tuple(word))
    return tuple(sorted(paths))


def cycle_edges(cycle: tuple[int, ...]) -> frozenset[tuple[int, int]]:
    return frozenset(
        edge(cycle[index], cycle[(index + 1) % len(cycle)])
        for index in range(len(cycle))
    )


def canonical_cycle(edges: frozenset[tuple[int, int]]) -> tuple[int, ...]:
    graph = adjacency(edges)
    if any(len(neighbors) != 2 for neighbors in graph.values()):
        raise AssertionError("completion is not two-regular")
    start = 0
    candidates: list[tuple[int, ...]] = []
    for second in sorted(graph[start]):
        word = [start, second]
        previous, current = start, second
        while len(word) < 14:
            choices = graph[current] - {previous}
            if len(choices) != 1:
                raise AssertionError("completion is not one cycle")
            following = next(iter(choices))
            if following == start:
                break
            word.append(following)
            previous, current = current, following
        if len(word) != 14 or start not in graph[word[-1]]:
            raise AssertionError("completion is disconnected")
        candidates.append(tuple(word))
    return min(candidates)


def all_target_cycles(
    required: frozenset[tuple[int, int]],
) -> tuple[tuple[int, ...], ...]:
    components = forest_paths(required)
    if len(components) != 3:
        raise AssertionError(f"expected three target paths, found {len(components)}")
    completions: dict[frozenset[tuple[int, int]], tuple[int, ...]] = {}
    for order in itertools.permutations(range(len(components))):
        for directions in itertools.product((False, True), repeat=len(components)):
            words = [
                tuple(reversed(components[index])) if directions[index] else components[index]
                for index in order
            ]
            cycle = tuple(value for word in words for value in word)
            edges = cycle_edges(cycle)
            if required <= edges:
                completions.setdefault(edges, canonical_cycle(edges))
    if len(completions) != 8:
        raise AssertionError(f"expected eight Hamiltonian completions, found {len(completions)}")
    return tuple(sorted(completions.values()))


def initial_objects() -> tuple[tuple[str, tuple[int, ...]], ...]:
    objects: list[tuple[str, tuple[int, ...]]] = []
    for token in TOKENS:
        if token is None:
            objects.append(("gap", ()))
        elif token[0] == token[1]:
            objects.append(("token", (token[0],)))
        else:
            objects.append(("token", token))
    return tuple(objects)


def reverse_object(
    obj: tuple[str, tuple[int, ...]],
) -> tuple[str, tuple[int, ...]]:
    kind, word = obj
    return kind, tuple(reversed(word))


def object_step(
    state: tuple[tuple[str, tuple[int, ...]], ...], cut: int
) -> tuple[tuple[tuple[str, tuple[int, ...]], ...], int]:
    if not 0 < cut <= len(state):
        raise AssertionError(f"invalid object cut {cut} for {len(state)} objects")
    physical_cut = sum(len(word) for kind, word in state[:cut] if kind == "token")
    sequence = tuple(reverse_object(obj) for obj in reversed(state[:cut])) + state[cut:]
    collapsed: list[tuple[str, tuple[int, ...]]] = []
    for kind, word in sequence:
        if kind == "token" and collapsed and collapsed[-1][0] == "token":
            previous = collapsed[-1][1]
            if edge(previous[-1], word[0]) in DECLARED:
                collapsed[-1] = ("token", previous + word)
                continue
        collapsed.append((kind, word))
    return tuple(collapsed), physical_cut


def flatten(state: tuple[tuple[str, tuple[int, ...]], ...]) -> tuple[int, ...]:
    return tuple(value for kind, word in state if kind == "token" for value in word)


def flip(stack: tuple[int, ...], cut: int) -> tuple[int, ...]:
    return tuple(reversed(stack[:cut])) + stack[cut:]


def parts(state: tuple[tuple[str, tuple[int, ...]], ...]) -> tuple[tuple[int, ...], ...]:
    return tuple(word for kind, word in state if kind == "token")


def potential(runs: tuple[tuple[int, ...], ...]) -> int:
    return sum(SINGLETON if len(run) == 1 else BLOCK for run in runs)


def maximal_runs(
    stack: tuple[int, ...], target: frozenset[tuple[int, int]]
) -> tuple[tuple[int, ...], ...]:
    result: list[list[int]] = [[stack[0]]]
    for left, right in zip(stack, stack[1:]):
        if edge(left, right) in target:
            result[-1].append(right)
        else:
            result.append([right])
    return tuple(tuple(run) for run in result)


def present_edges(
    stack: tuple[int, ...], candidates: frozenset[tuple[int, int]]
) -> frozenset[tuple[int, int]]:
    return frozenset(
        edge(left, right)
        for left, right in zip(stack, stack[1:])
        if edge(left, right) in candidates
    )


def replay() -> tuple[
    tuple[int, ...],
    tuple[int, ...],
    tuple[int, ...],
    int,
    int,
]:
    objects = initial_objects()
    initial = flatten(objects)
    initial_marked = potential(parts(objects))
    stack = initial
    physical_cuts: list[int] = []
    for object_cut in OBJECT_CUTS:
        objects, physical_cut = object_step(objects, object_cut)
        if physical_cut < 2:
            raise AssertionError("word contains a zero- or one-pancake reversal")
        physical_cuts.append(physical_cut)
        stack = flip(stack, physical_cut)
        if stack != flatten(objects):
            raise AssertionError("object and physical replay diverged")
    if tuple(physical_cuts) != EXPECTED_PHYSICAL_CUTS:
        raise AssertionError("physical cut sequence changed")
    if stack != EXPECTED_FINAL:
        raise AssertionError("physical exit stack changed")
    final_marked = potential(parts(objects))
    return initial, stack, tuple(physical_cuts), initial_marked, final_marked


def verify(data_dir: Path = Path("data")) -> dict[str, object]:
    check_committed_artifacts(data_dir)
    required = token_edges() | DECLARED
    components = forest_paths(required)
    expected_components = {
        frozenset((7, 4, 1, 0, 6, 5, 13, 12)),
        frozenset((2, 9, 8)),
        frozenset((3, 11, 10)),
    }
    if {frozenset(component) for component in components} != expected_components:
        raise AssertionError("target forest components changed")

    initial, final, physical_cuts, initial_marked, final_marked = replay()
    marked_gain = initial_marked - final_marked - FLIP * len(OBJECT_CUTS)
    if (initial_marked, final_marked, marked_gain) != (19171, 11379, 92):
        raise AssertionError("committed-bond endpoint accounting changed")

    completion_rows: list[dict[str, object]] = []
    for cycle in all_target_cycles(required):
        target = cycle_edges(cycle)
        completion = target - required
        initial_runs = maximal_runs(initial, target)
        final_runs = maximal_runs(final, target)
        maximal_gain = potential(initial_runs) - potential(final_runs) - FLIP * len(OBJECT_CUTS)
        completion_rows.append(
            {
                "cycle": list(cycle),
                "completion_edges": [list(item) for item in sorted(completion)],
                "initial_uncommitted_present": [
                    list(item) for item in sorted(present_edges(initial, completion))
                ],
                "final_uncommitted_present": [
                    list(item) for item in sorted(present_edges(final, completion))
                ],
                "committed_gain": marked_gain,
                "maximal_run_gain": maximal_gain,
            }
        )

    maximal_gains = [int(row["maximal_run_gain"]) for row in completion_rows]
    if min(maximal_gains) != -2910 or max(maximal_gains) != 92:
        raise AssertionError("maximal-run completion range changed")
    if sum(value < 0 for value in maximal_gains) != 3:
        raise AssertionError("expected exactly three maximal-run blockers")
    if {int(row["committed_gain"]) for row in completion_rows} != {92}:
        raise AssertionError("committed gain is not completion-independent")

    displayed_edges = cycle_edges(DISPLAYED_CYCLE)
    displayed = next(
        row
        for row in completion_rows
        if cycle_edges(tuple(int(value) for value in row["cycle"])) == displayed_edges
    )
    if displayed["maximal_run_gain"] != -2910:
        raise AssertionError("displayed counterexample changed")
    if displayed["initial_uncommitted_present"] != [[2, 3], [7, 8]]:
        raise AssertionError("displayed latent completion bonds changed")
    if displayed["final_uncommitted_present"]:
        raise AssertionError("displayed completion bonds unexpectedly survive")

    batch_margin_micro = SCALE * marked_gain - SCALE * TWO_RETURN_DEBT - OBSERVATION_CHARGE_MICRO
    if batch_margin_micro != 4472:
        raise AssertionError("committed two-return batch margin changed")

    return {
        "status": "committed-bond completion reconciliation verified",
        "mode_id": MODE_ID,
        "target_forest_components": [list(component) for component in components],
        "target_completions": len(completion_rows),
        "object_cuts": list(OBJECT_CUTS),
        "physical_cuts": list(physical_cuts),
        "initial_stack": list(initial),
        "final_stack": list(final),
        "initial_committed_potential": initial_marked,
        "final_committed_potential": final_marked,
        "committed_gain_min": min(int(row["committed_gain"]) for row in completion_rows),
        "committed_gain_max": max(int(row["committed_gain"]) for row in completion_rows),
        "maximal_run_gain_min": min(maximal_gains),
        "maximal_run_gain_max": max(maximal_gains),
        "maximal_run_blockers": sum(value < 0 for value in maximal_gains),
        "two_return_debt": TWO_RETURN_DEBT,
        "observation_charge": "1/8",
        "batch_margin": "559/8",
        "batch_margin_micro": batch_margin_micro,
        "displayed_counterexample": displayed,
        "completions": completion_rows,
        "scope": (
            "The maximal-run positional interface is refuted, while the exact "
            "two-return word is completion-independent under persistent committed-bond "
            "semantics. This does not close the outer hard-episode recurrence."
        ),
    }


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--data-dir", type=Path, default=Path("data"))
    parser.add_argument("--json-out", type=Path)
    args = parser.parse_args()
    report = verify(args.data_dir)
    rendered = json.dumps(report, indent=2, sort_keys=True) + "\n"
    print(rendered, end="")
    if args.json_out is not None:
        args.json_out.parent.mkdir(parents=True, exist_ok=True)
        args.json_out.write_text(rendered, encoding="utf-8")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
