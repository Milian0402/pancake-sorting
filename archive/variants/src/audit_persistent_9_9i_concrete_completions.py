#!/usr/bin/env python3
"""Refute the coarse persistent-9-9i state by concrete completions.

The two-return certificate stores a positional token sequence and a forest of
known target adjacencies. It does not store how the forest's path components
are connected around the target cycle. This audit completes every committed
forest directly, fills every positional gap with the empty word, translates
object cuts to concrete pancake lengths, and recomputes maximal runs after
every physical prefix reversal.

A failing completion is not automatically a reachable two-return history. It
is an exact counterexample to treating the coarse forest as a controller mode:
the mode cannot exclude that completion without another history or target-arc
invariant.
"""

from __future__ import annotations

import argparse
import csv
import itertools
import json
from dataclasses import asdict, dataclass
from pathlib import Path
from typing import Sequence

SINGLETON_WEIGHT = 1799
BLOCK_WEIGHT = 2395
FLIP_COST = 1100
SCALE = 64
TWO_RETURN_DEBT_MICRO = 1408
OBSERVATION_COST_MICRO = 8


@dataclass(frozen=True, slots=True)
class Case:
    tokens: tuple[tuple[int, int] | None, ...]
    edges: frozenset[tuple[int, int]]
    cycle: bool = False


@dataclass(frozen=True, slots=True)
class ObjectWord:
    kind: str
    word: tuple[int, ...]
    gap_id: int = -1
    orientation: int = 0


@dataclass(frozen=True, slots=True)
class CompletionWitness:
    branch: str
    observed: bool
    target_cycle: tuple[int, ...]
    initial_stack: tuple[int, ...]
    object_cuts: tuple[int, ...]
    physical_cuts: tuple[int, ...]
    executed_flips: int
    initial_runs: tuple[tuple[int, ...], ...]
    final_stack: tuple[int, ...]
    final_runs: tuple[tuple[int, ...], ...]
    initial_potential: int
    final_potential: int
    escape_gain: int
    batch_margin_micro: int


def normalized_edge(left: int, right: int) -> tuple[int, int]:
    if left == right:
        raise ValueError("target edges cannot be loops")
    return (left, right) if left < right else (right, left)


def parse_tokens(text: str) -> tuple[tuple[int, int] | None, ...]:
    return tuple(
        None if item == "g" else tuple(map(int, item.split(",")))
        for item in text.split(";")
    )


def parse_edges(text: str) -> frozenset[tuple[int, int]]:
    if not text:
        return frozenset()
    return frozenset(
        normalized_edge(*map(int, item.split("-")))
        for item in text.split(",")
    )


def load_cases(path: Path) -> dict[str, Case]:
    result: dict[str, Case] = {}
    with path.open(newline="", encoding="utf-8") as handle:
        for row in csv.DictReader(handle, delimiter="\t"):
            case_id = row["id"]
            if case_id in result:
                raise AssertionError(f"duplicate case id {case_id}")
            case = Case(
                parse_tokens(row["tokens"]),
                parse_edges(row.get("edges", "")),
                row.get("marker", "") == "cycle",
            )
            validate_case(case)
            result[case_id] = case
    return result


def load_paths(path: Path) -> dict[str, tuple[int, tuple[int, ...]]]:
    result: dict[str, tuple[int, tuple[int, ...]]] = {}
    with path.open(newline="", encoding="utf-8") as handle:
        for row in csv.DictReader(handle, delimiter="\t"):
            case_id = row["id"]
            if case_id in result:
                raise AssertionError(f"duplicate path id {case_id}")
            cuts = tuple(int(item) for item in row["path"].split(",") if item)
            depth = int(row["depth"])
            if not cuts or len(cuts) != depth:
                raise AssertionError(f"invalid path length for {case_id}")
            result[case_id] = depth, cuts
    return result


def graph_data(
    case: Case,
) -> tuple[set[int], tuple[tuple[int, int], ...]]:
    nodes: set[int] = set()
    capacities: dict[int, int] = {}
    internal: list[tuple[int, int]] = []
    for token in case.tokens:
        if token is None:
            continue
        left, right = token
        if left == right:
            if left in nodes:
                raise AssertionError("endpoint occurs in multiple tokens")
            nodes.add(left)
            capacities[left] = 2
        else:
            for endpoint in (left, right):
                if endpoint in nodes:
                    raise AssertionError("endpoint occurs in multiple tokens")
                nodes.add(endpoint)
                capacities[endpoint] = 1
            internal.append(normalized_edge(left, right))
    used = {node: 0 for node in nodes}
    for left, right in case.edges:
        if left not in nodes or right not in nodes:
            raise AssertionError("edge references an unknown endpoint")
        used[left] += 1
        used[right] += 1
    if any(used[node] > capacities[node] for node in nodes):
        raise AssertionError("known target degree exceeds token capacity")
    return nodes, tuple(internal)


def validate_case(case: Case) -> None:
    if not case.tokens or case.tokens[0] is None:
        raise AssertionError("case is not top anchored")
    if case.cycle:
        raise AssertionError("completion audit expects an acyclic interface")
    if any(
        left is None and right is None
        for left, right in zip(case.tokens, case.tokens[1:])
    ):
        raise AssertionError("adjacent gaps are redundant")
    graph_data(case)


def path_components(case: Case) -> tuple[tuple[int, ...], ...]:
    """Return every known target-forest component as an oriented path."""
    nodes, internals = graph_data(case)
    adjacency: dict[int, list[int]] = {node: [] for node in nodes}
    for left, right in tuple(internals) + tuple(case.edges):
        adjacency[left].append(right)
        adjacency[right].append(left)
    if any(len(neighbors) > 2 for neighbors in adjacency.values()):
        raise AssertionError("known target graph is not a path forest")

    seen: set[int] = set()
    paths: list[tuple[int, ...]] = []
    for seed in sorted(adjacency):
        if seed in seen:
            continue
        component: set[int] = set()
        stack = [seed]
        while stack:
            node = stack.pop()
            if node in component:
                continue
            component.add(node)
            stack.extend(adjacency[node])
        endpoints = sorted(
            node for node in component if len(adjacency[node]) <= 1
        )
        if not endpoints:
            raise AssertionError("known target graph already contains a cycle")
        current = endpoints[0]
        previous: int | None = None
        ordered: list[int] = []
        while True:
            ordered.append(current)
            following = [
                node for node in adjacency[current] if node != previous
            ]
            if not following:
                break
            if len(following) != 1:
                raise AssertionError("known target component branches")
            previous, current = current, following[0]
        if set(ordered) != component:
            raise AssertionError("failed to traverse a target component")
        seen.update(component)
        paths.append(tuple(ordered))
    return tuple(sorted(paths, key=lambda path: (min(path), path)))


def target_completions(case: Case) -> tuple[tuple[int, ...], ...]:
    """Enumerate unique direct Hamiltonian completions of the known forest."""
    components = path_components(case)
    if not components:
        raise AssertionError("empty target forest")
    first, rest = components[0], components[1:]
    by_edges: dict[frozenset[tuple[int, int]], tuple[int, ...]] = {}
    for permutation in itertools.permutations(rest):
        ordered = (first,) + permutation
        for reversals in itertools.product((False, True), repeat=len(ordered)):
            cycle = tuple(
                node
                for path, reverse in zip(ordered, reversals)
                for node in (reversed(path) if reverse else path)
            )
            if len(cycle) != len(set(cycle)):
                raise AssertionError("completion repeats a target endpoint")
            edges = adjacency_set(cycle)
            by_edges.setdefault(edges, cycle)
    completions = tuple(
        by_edges[edges]
        for edges in sorted(by_edges, key=lambda value: tuple(sorted(value)))
    )

    _nodes, internals = graph_data(case)
    required = frozenset(internals) | case.edges
    for cycle in completions:
        if not required <= adjacency_set(cycle):
            raise AssertionError("completion lost a known target edge")
    return completions


def initial_objects(case: Case) -> tuple[ObjectWord, ...]:
    objects: list[ObjectWord] = []
    gap_id = 0
    for token in case.tokens:
        if token is None:
            objects.append(ObjectWord("gap", (), gap_id, 0))
            gap_id += 1
        elif token[0] == token[1]:
            objects.append(ObjectWord("token", (token[0],)))
        else:
            objects.append(ObjectWord("token", token))
    return tuple(objects)


def reverse_object(obj: ObjectWord) -> ObjectWord:
    return ObjectWord(
        obj.kind,
        tuple(reversed(obj.word)),
        obj.gap_id,
        1 - obj.orientation if obj.kind == "gap" else 0,
    )


def advance_objects(
    state: Sequence[ObjectWord],
    cut: int,
    declared_edges: frozenset[tuple[int, int]],
) -> tuple[tuple[ObjectWord, ...], int]:
    if cut < 1 or cut > len(state):
        raise AssertionError(f"object cut {cut} is outside {len(state)} objects")
    physical_cut = sum(len(obj.word) for obj in state[:cut])
    sequence = [
        reverse_object(obj) for obj in reversed(state[:cut])
    ] + list(state[cut:])
    collapsed: list[ObjectWord] = []
    for obj in sequence:
        if obj.kind == "token" and collapsed and collapsed[-1].kind == "token":
            previous = collapsed[-1]
            if normalized_edge(previous.word[-1], obj.word[0]) in declared_edges:
                collapsed[-1] = ObjectWord("token", previous.word + obj.word)
                continue
        collapsed.append(obj)
    supports = [node for obj in collapsed for node in obj.word]
    if len(supports) != len(set(supports)):
        raise AssertionError("object replay duplicated a pancake")
    return tuple(collapsed), physical_cut


def adjacency_set(cycle: Sequence[int]) -> frozenset[tuple[int, int]]:
    return frozenset(
        normalized_edge(cycle[index], cycle[(index + 1) % len(cycle)])
        for index in range(len(cycle))
    )


def maximal_runs(
    stack: Sequence[int], target_edges: frozenset[tuple[int, int]]
) -> tuple[tuple[int, ...], ...]:
    if not stack:
        return ()
    runs: list[tuple[int, ...]] = []
    current = [stack[0]]
    for left, right in zip(stack, stack[1:]):
        if normalized_edge(left, right) in target_edges:
            current.append(right)
        else:
            runs.append(tuple(current))
            current = [right]
    runs.append(tuple(current))
    return tuple(runs)


def potential(runs: Sequence[Sequence[int]]) -> int:
    return sum(
        SINGLETON_WEIGHT if len(run) == 1 else BLOCK_WEIGHT for run in runs
    )


def physical_cut_sequence(case: Case, cuts: Sequence[int]) -> tuple[int, ...]:
    state = initial_objects(case)
    result: list[int] = []
    for cut in cuts:
        state, physical_cut = advance_objects(state, cut, case.edges)
        result.append(physical_cut)
    return tuple(result)


def replay_completion(
    branch: str,
    case: Case,
    cuts: Sequence[int],
    target_cycle: Sequence[int],
    *,
    observed: bool,
) -> CompletionWitness:
    target_edges = adjacency_set(target_cycle)
    objects = initial_objects(case)
    stack = tuple(node for obj in objects for node in obj.word)
    if set(stack) != set(target_cycle) or len(stack) != len(target_cycle):
        raise AssertionError("empty-gap materialization is not a permutation")
    initial_stack = stack
    initial_runs = maximal_runs(stack, target_edges)
    initial_potential = potential(initial_runs)
    physical_cuts: list[int] = []
    executed_flips = 0

    for object_cut in cuts:
        following, physical_cut = advance_objects(objects, object_cut, case.edges)
        physical_cuts.append(physical_cut)
        if physical_cut >= 2:
            stack = tuple(reversed(stack[:physical_cut])) + stack[physical_cut:]
            executed_flips += 1
        objects = following
        projection = tuple(node for obj in objects for node in obj.word)
        if stack != projection:
            raise AssertionError("object transport does not project to the stack")

    final_runs = maximal_runs(stack, target_edges)
    final_potential = potential(final_runs)
    escape_gain = initial_potential - final_potential - FLIP_COST * executed_flips
    margin = (
        SCALE * escape_gain
        - TWO_RETURN_DEBT_MICRO
        - (OBSERVATION_COST_MICRO if observed else 0)
    )
    return CompletionWitness(
        branch=branch,
        observed=observed,
        target_cycle=tuple(target_cycle),
        initial_stack=initial_stack,
        object_cuts=tuple(cuts),
        physical_cuts=tuple(physical_cuts),
        executed_flips=executed_flips,
        initial_runs=initial_runs,
        final_stack=stack,
        final_runs=final_runs,
        initial_potential=initial_potential,
        final_potential=final_potential,
        escape_gain=escape_gain,
        batch_margin_micro=margin,
    )


def worst_completion(
    branch: str,
    case: Case,
    cuts: Sequence[int],
    *,
    observed: bool,
) -> tuple[CompletionWitness, int]:
    witnesses = tuple(
        replay_completion(branch, case, cuts, cycle, observed=observed)
        for cycle in target_completions(case)
    )
    if not witnesses:
        raise AssertionError("branch has no target completion")
    return (
        min(witnesses, key=lambda row: (row.batch_margin_micro, row.target_cycle)),
        len(witnesses),
    )


def audit_bundle(data_dir: Path) -> dict[str, object]:
    modes = load_cases(data_dir / "persistent_9_9i_two_return_modes.tsv")
    observed_cases = load_cases(
        data_dir / "persistent_9_9i_two_return_observed_cases.tsv"
    )
    fixed_paths = load_paths(
        data_dir / "persistent_9_9i_two_return_fixed_paths.tsv"
    )
    observed_paths = load_paths(
        data_dir / "persistent_9_9i_two_return_observed_paths.tsv"
    )
    if len(modes) != 286 or len(fixed_paths) != 279:
        raise AssertionError("committed fixed-mode universe changed")
    if len(observed_cases) != 191 or set(observed_cases) != set(observed_paths):
        raise AssertionError("committed observation universe changed")
    if set(fixed_paths) & set(observed_paths):
        raise AssertionError("fixed and observed branches overlap")
    if set(fixed_paths) | {
        branch.split("@e", 1)[0] for branch in observed_paths
    } != set(modes):
        raise AssertionError("certificate does not cover all 286 modes")

    blockers: list[CompletionWitness] = []
    completion_replays = 0
    fixed_bad = fixed_good = observed_bad = observed_good = 0
    fixed_trivial = observed_trivial = 0

    for branch, (_depth, cuts) in sorted(fixed_paths.items()):
        case = modes[branch]
        if min(physical_cut_sequence(case, cuts)) < 2:
            fixed_trivial += 1
        witness, count = worst_completion(branch, case, cuts, observed=False)
        completion_replays += count
        if witness.batch_margin_micro < 0:
            blockers.append(witness)
            fixed_bad += 1
        else:
            fixed_good += 1

    for branch, (_depth, cuts) in sorted(observed_paths.items()):
        case = observed_cases[branch]
        if min(physical_cut_sequence(case, cuts)) < 2:
            observed_trivial += 1
        witness, count = worst_completion(branch, case, cuts, observed=True)
        completion_replays += count
        if witness.batch_margin_micro < 0:
            blockers.append(witness)
            observed_bad += 1
        else:
            observed_good += 1

    blockers.sort(key=lambda row: (row.batch_margin_micro, row.branch))
    if not blockers:
        raise AssertionError("expected coarse-state completion blockers disappeared")
    first_by_branch = min(blockers, key=lambda row: row.branch)
    worst = blockers[0]
    report = {
        "scope": "gap-empty direct completions of the emitted target forest",
        "modes": len(modes),
        "certificate_branches": len(fixed_paths) + len(observed_paths),
        "completion_replays": completion_replays,
        "fixed_good": fixed_good,
        "fixed_blocked": fixed_bad,
        "observed_good": observed_good,
        "observed_blocked": observed_bad,
        "total_good": fixed_good + observed_good,
        "total_blocked": fixed_bad + observed_bad,
        "fixed_conditionally_trivial": fixed_trivial,
        "observed_conditionally_trivial": observed_trivial,
        "first_blocker": asdict(first_by_branch),
        "worst_blocker": asdict(worst),
        "blocked_branch_ids": sorted(row.branch for row in blockers),
        "controller_sound": False,
        "required_refinement": (
            "retain or prove the cyclic order, orientation, and positive-arc "
            "constraints of the target-forest components"
        ),
    }
    expected = {
        "modes": 286,
        "certificate_branches": 470,
        "completion_replays": 3026,
        "fixed_good": 89,
        "fixed_blocked": 190,
        "observed_good": 169,
        "observed_blocked": 22,
        "total_good": 258,
        "total_blocked": 212,
        "fixed_conditionally_trivial": 120,
        "observed_conditionally_trivial": 13,
    }
    for key, value in expected.items():
        if report[key] != value:
            raise AssertionError(f"{key} changed: {report[key]} != {value}")
    return report


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--data-dir", type=Path, default=Path("data"))
    parser.add_argument("--json-out", type=Path)
    parser.add_argument(
        "--accept-blockers",
        action="store_true",
        help="return zero after reproducing the expected refutation",
    )
    args = parser.parse_args()
    report = audit_bundle(args.data_dir)
    rendered = json.dumps(report, indent=2, sort_keys=True) + "\n"
    print(rendered, end="")
    if args.json_out is not None:
        args.json_out.parent.mkdir(parents=True, exist_ok=True)
        args.json_out.write_text(rendered, encoding="utf-8")
    return 0 if args.accept_blockers else 2


if __name__ == "__main__":
    raise SystemExit(main())
