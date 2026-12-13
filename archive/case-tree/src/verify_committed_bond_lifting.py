#!/usr/bin/env python3
"""Verify the committed-bond lifting behind the persistent 9-9i certificate.

The concrete-completion audit correctly refutes interpreting a symbolic token
forest as the *maximal* target-run decomposition.  This checker verifies a
different, history-dependent potential that is legal for an algorithm to use.

A committed bond is a target-cycle edge that is currently realized by two
adjacent pancakes and that the controller has elected to retain.  Committed
bonds form disjoint paths.  Their path components are committed runs; actual
target adjacencies not in the committed set are deliberately ignored.

Object-boundary prefix reversals preserve every committed bond.  When a
declared target edge lands, the controller may commit it and merge two
committed runs.  Hence a symbolic object replay is independent of all omitted
target-cycle completion edges.

This file has two independent checks:

1. exhaustive transport and merge checks for all small marked stacks; and
2. a complete replay of the exact-double-0 completion witness from PR #47,
   over all eight Hamiltonian completions of its declared target forest.

It imports no repository proof/search modules.
"""

from __future__ import annotations

import argparse
import itertools
import json
from dataclasses import asdict, dataclass
from pathlib import Path
from typing import Iterable, Sequence

SINGLETON_WEIGHT = 1799
BLOCK_WEIGHT = 2395
FLIP_COST = 1100
SCALE = 64
TWO_RETURN_DEBT_MICRO = 1408
OBSERVATION_COST_MICRO = 8

# exact-double-0 from data/persistent_9_9i_two_return_modes.tsv.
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
DECLARED_EDGES = frozenset(
    {
        (0, 6),
        (1, 4),
        (2, 9),
        (3, 11),
        (4, 7),
        (5, 13),
    }
)
OBJECT_CUTS = (12, 9, 11, 6, 14, 8, 11)
DISPLAYED_BLOCKING_CYCLE = (12, 13, 5, 6, 0, 1, 4, 7, 8, 9, 2, 3, 11, 10)
EXPECTED_PHYSICAL_CUTS = (10, 7, 10, 6, 14, 6, 13)


@dataclass(frozen=True, slots=True)
class ObjectWord:
    kind: str
    word: tuple[int, ...]
    gap_id: int = -1
    orientation: int = 0


@dataclass(frozen=True, slots=True)
class CompletionReplay:
    target_cycle: tuple[int, ...]
    physical_cuts: tuple[int, ...]
    executed_flips: int
    initial_marked_potential: int
    final_marked_potential: int
    marked_gain: int
    initial_maximal_potential: int
    final_maximal_potential: int
    maximal_run_gain: int
    final_stack: tuple[int, ...]


@dataclass(frozen=True, slots=True)
class ExhaustiveTransport:
    maximum_n: int
    marked_states: int
    legal_boundary_flips: int
    optional_merges: int
    maximum_latent_credit: int


@dataclass(frozen=True, slots=True)
class GapTransport:
    materializations: int
    replayed_steps: int
    empty_nonempty_patterns: int
    multi_run_patterns: int
    conditionally_trivial_steps: int


@dataclass(frozen=True, slots=True)
class TrivialCutTransport:
    object_states: int
    checked_prefixes: int
    free_commitments: int


def normalized_edge(left: int, right: int) -> tuple[int, int]:
    if left == right:
        raise ValueError("target edges cannot be loops")
    return (left, right) if left < right else (right, left)


def cycle_edges(cycle: Sequence[int]) -> frozenset[tuple[int, int]]:
    return frozenset(
        normalized_edge(cycle[index], cycle[(index + 1) % len(cycle)])
        for index in range(len(cycle))
    )


def physical_edges(stack: Sequence[int]) -> frozenset[tuple[int, int]]:
    return frozenset(
        normalized_edge(left, right) for left, right in zip(stack, stack[1:])
    )


def maximal_runs(
    stack: Sequence[int], target_edges: frozenset[tuple[int, int]]
) -> tuple[tuple[int, ...], ...]:
    if not stack:
        return ()
    result: list[list[int]] = [[stack[0]]]
    for left, right in zip(stack, stack[1:]):
        if normalized_edge(left, right) in target_edges:
            result[-1].append(right)
        else:
            result.append([right])
    return tuple(tuple(run) for run in result)


def run_potential(runs: Iterable[Sequence[int]]) -> int:
    return sum(
        SINGLETON_WEIGHT if len(run) == 1 else BLOCK_WEIGHT for run in runs
    )


def marked_components(
    stack: Sequence[int], marked_edges: frozenset[tuple[int, int]]
) -> tuple[tuple[int, ...], ...]:
    if not marked_edges <= physical_edges(stack):
        raise AssertionError("a committed bond is not physically realized")
    return maximal_runs(stack, marked_edges)


def marked_potential(
    stack: Sequence[int], marked_edges: frozenset[tuple[int, int]]
) -> int:
    return run_potential(marked_components(stack, marked_edges))


def initial_objects() -> tuple[ObjectWord, ...]:
    objects: list[ObjectWord] = []
    gap_id = 0
    for token in TOKENS:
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


def object_projection(objects: Sequence[ObjectWord]) -> tuple[int, ...]:
    return tuple(value for obj in objects for value in obj.word)


def token_internal_edges(
    objects: Sequence[ObjectWord],
) -> frozenset[tuple[int, int]]:
    return frozenset(
        normalized_edge(left, right)
        for obj in objects
        if obj.kind == "token"
        for left, right in zip(obj.word, obj.word[1:])
    )


def advance_objects(
    objects: Sequence[ObjectWord],
    cut: int,
    declared_edges: frozenset[tuple[int, int]] = DECLARED_EDGES,
) -> tuple[tuple[ObjectWord, ...], int, tuple[tuple[int, int], ...]]:
    if cut < 1 or cut > len(objects):
        raise AssertionError(f"object cut {cut} is outside {len(objects)} objects")
    physical_cut = sum(len(obj.word) for obj in objects[:cut])
    sequence = [
        reverse_object(obj) for obj in reversed(objects[:cut])
    ] + list(objects[cut:])

    collapsed: list[ObjectWord] = []
    newly_committed: list[tuple[int, int]] = []
    for obj in sequence:
        if obj.kind == "token" and collapsed and collapsed[-1].kind == "token":
            previous = collapsed[-1]
            landing = normalized_edge(previous.word[-1], obj.word[0])
            if landing in declared_edges:
                newly_committed.append(landing)
                collapsed[-1] = ObjectWord(
                    "token", previous.word + obj.word
                )
                continue
        collapsed.append(obj)
    return tuple(collapsed), physical_cut, tuple(newly_committed)


def tracked_token_potential(objects: Sequence[ObjectWord]) -> int:
    return run_potential(
        obj.word for obj in objects if obj.kind == "token"
    )


def _path_edges(word: Sequence[int]) -> frozenset[tuple[int, int]]:
    return frozenset(
        normalized_edge(left, right) for left, right in zip(word, word[1:])
    )


def materialized_objects(
    gap_patterns: Sequence[Sequence[int]],
) -> tuple[
    tuple[ObjectWord, ...],
    frozenset[tuple[int, int]],
    tuple[tuple[int, ...], ...],
]:
    """Materialize each gap as a sequence of committed path components.

    A pattern entry is the list of component lengths in that gap. Length one
    represents a committed singleton; every larger length represents one
    committed block. Components are assigned fresh labels and alternating
    orientations to exercise transport without introducing cross-component
    commitments.
    """
    expected_gaps = sum(token is None for token in TOKENS)
    if len(gap_patterns) != expected_gaps:
        raise ValueError(f"expected {expected_gaps} gap patterns")
    next_label = 14
    objects: list[ObjectWord] = []
    hidden_components: list[tuple[int, ...]] = []
    marked = set(token_internal_edges(initial_objects()))
    gap_id = 0
    for token in TOKENS:
        if token is not None:
            word = (token[0],) if token[0] == token[1] else token
            objects.append(ObjectWord("token", tuple(word)))
            continue
        gap_word: list[int] = []
        for component_index, length in enumerate(gap_patterns[gap_id]):
            if length < 1:
                raise ValueError("committed component lengths must be positive")
            component = tuple(range(next_label, next_label + length))
            next_label += length
            if (gap_id + component_index) % 2:
                component = tuple(reversed(component))
            hidden_components.append(component)
            gap_word.extend(component)
            marked.update(_path_edges(component))
        objects.append(ObjectWord("gap", tuple(gap_word), gap_id, 0))
        gap_id += 1
    return tuple(objects), frozenset(marked), tuple(hidden_components)


def target_cycle_for_hidden(
    hidden_components: Sequence[Sequence[int]],
) -> tuple[int, ...]:
    """Give one target-cycle completion containing all declared paths."""
    components = list(forest_components()) + [
        tuple(component) for component in hidden_components
    ]
    if not components:
        raise AssertionError("target completion has no components")
    cycle = tuple(value for component in components for value in component)
    required = token_internal_edges(initial_objects()) | DECLARED_EDGES
    for component in hidden_components:
        required |= _path_edges(component)
    if not required <= cycle_edges(cycle):
        raise AssertionError("constructed target cycle lost a required path")
    return cycle


def replay_gap_materialization(gap_patterns: Sequence[Sequence[int]]) -> int:
    objects, marked, hidden_components = materialized_objects(gap_patterns)
    target = cycle_edges(target_cycle_for_hidden(hidden_components))
    stack = object_projection(objects)
    hidden_potential = sum(
        SINGLETON_WEIGHT if len(component) == 1 else BLOCK_WEIGHT
        for component in hidden_components
    )
    if marked_potential(stack, marked) != tracked_token_potential(objects) + hidden_potential:
        raise AssertionError("initial gap potential does not separate additively")
    trivial_steps = 0
    for object_cut in OBJECT_CUTS:
        following, physical_cut, additions = advance_objects(objects, object_cut)
        if 0 < physical_cut < len(stack):
            boundary = normalized_edge(stack[physical_cut - 1], stack[physical_cut])
            if boundary in marked:
                raise AssertionError("materialized object cut breaks a committed bond")
        if physical_cut >= 2:
            stack = tuple(reversed(stack[:physical_cut])) + stack[physical_cut:]
        else:
            trivial_steps += 1
        if stack != object_projection(following):
            raise AssertionError("materialized object transport changed its projection")
        adjacent = physical_edges(stack)
        if not set(additions) <= target or not set(additions) <= adjacent:
            raise AssertionError("materialized declared landing is not a physical target edge")
        marked = frozenset(set(marked) | set(additions))
        if not marked <= adjacent:
            raise AssertionError("materialized replay lost a committed bond")
        if marked_potential(stack, marked) != tracked_token_potential(following) + hidden_potential:
            raise AssertionError("hidden gap contribution failed to cancel")
        objects = following
    return trivial_steps


def gap_transport_check() -> GapTransport:
    gap_count = sum(token is None for token in TOKENS)
    materializations = replayed_steps = trivial_steps = 0

    # Exhaust every empty/nonempty pattern. Nonempty representatives alternate
    # singleton and block components, which are the only two potential types.
    for mask in range(1 << gap_count):
        patterns = tuple(
            ((1 + (gap_id % 2),) if mask & (1 << gap_id) else ())
            for gap_id in range(gap_count)
        )
        trivial_steps += replay_gap_materialization(patterns)
        materializations += 1
        replayed_steps += len(OBJECT_CUTS)

    # Exercise multiple committed runs inside one opaque gap. Lengths 1, 2,
    # and 3 cover singleton, minimal block, and arbitrary-long-block behavior.
    multi_patterns = ((1, 1), (1, 2), (2, 1), (2, 2), (1, 3), (3, 1))
    for gap_id in range(gap_count):
        for pattern in multi_patterns:
            patterns = [() for _ in range(gap_count)]
            patterns[gap_id] = pattern
            trivial_steps += replay_gap_materialization(tuple(patterns))
            materializations += 1
            replayed_steps += len(OBJECT_CUTS)

    return GapTransport(
        materializations=materializations,
        replayed_steps=replayed_steps,
        empty_nonempty_patterns=1 << gap_count,
        multi_run_patterns=gap_count * len(multi_patterns),
        conditionally_trivial_steps=trivial_steps,
    )


def trivial_cut_check(maximum_objects: int = 7) -> TrivialCutTransport:
    """Check zero/one-pancake cuts as virtual tag updates plus free commits."""
    object_states = checked_prefixes = free_commitments = 0
    declared = frozenset({(0, 1)})
    for object_count in range(2, maximum_objects + 1):
        for cut in range(1, object_count):
            # The selected prefix contains either no pancake or one singleton.
            for singleton_position in (None, *range(cut)):
                objects: list[ObjectWord] = []
                for index in range(object_count):
                    if index == singleton_position:
                        objects.append(ObjectWord("token", (0,)))
                    elif index == cut:
                        objects.append(ObjectWord("token", (1,)))
                    else:
                        objects.append(ObjectWord("gap", (), index, 0))
                before = tuple(objects)
                stack = object_projection(before)
                following, physical_cut, additions = advance_objects(
                    before, cut, declared
                )
                if physical_cut > 1:
                    raise AssertionError("constructed trivial prefix is not trivial")
                if object_projection(following) != stack:
                    raise AssertionError("trivial physical cut changed the permutation")
                marked = token_internal_edges(before)
                adjacent = physical_edges(stack)
                if not set(additions) <= adjacent:
                    raise AssertionError("free commitment after a no-op is not physical")
                enlarged = frozenset(set(marked) | set(additions))
                if marked_potential(stack, enlarged) > marked_potential(stack, marked):
                    raise AssertionError("free commitment increased marked potential")
                object_states += 1
                checked_prefixes += 1
                free_commitments += len(additions)
    if free_commitments == 0:
        raise AssertionError("trivial-cut audit did not exercise a free commitment")
    return TrivialCutTransport(object_states, checked_prefixes, free_commitments)


def forest_components() -> tuple[tuple[int, ...], ...]:
    objects = initial_objects()
    nodes = set(object_projection(objects))
    adjacency: dict[int, list[int]] = {node: [] for node in nodes}
    required = token_internal_edges(objects) | DECLARED_EDGES
    for left, right in required:
        adjacency[left].append(right)
        adjacency[right].append(left)
    if any(len(neighbors) > 2 for neighbors in adjacency.values()):
        raise AssertionError("declared target graph is not a path forest")

    components: list[tuple[int, ...]] = []
    seen: set[int] = set()
    for seed in sorted(nodes):
        if seed in seen:
            continue
        component: set[int] = set()
        pending = [seed]
        while pending:
            node = pending.pop()
            if node in component:
                continue
            component.add(node)
            pending.extend(adjacency[node])
        endpoints = sorted(
            node for node in component if len(adjacency[node]) <= 1
        )
        if not endpoints:
            raise AssertionError("declared forest already contains a cycle")
        ordered: list[int] = []
        previous: int | None = None
        current = endpoints[0]
        while True:
            ordered.append(current)
            following = [
                node for node in adjacency[current] if node != previous
            ]
            if not following:
                break
            if len(following) != 1:
                raise AssertionError("declared target component branches")
            previous, current = current, following[0]
        if set(ordered) != component:
            raise AssertionError("failed to traverse declared component")
        seen.update(component)
        components.append(tuple(ordered))
    return tuple(sorted(components, key=lambda row: (min(row), row)))


def target_completions() -> tuple[tuple[int, ...], ...]:
    components = forest_components()
    first, rest = components[0], components[1:]
    unique: dict[frozenset[tuple[int, int]], tuple[int, ...]] = {}
    for permutation in itertools.permutations(rest):
        ordered = (first,) + permutation
        for reversals in itertools.product((False, True), repeat=len(ordered)):
            cycle = tuple(
                value
                for component, reverse in zip(ordered, reversals)
                for value in (reversed(component) if reverse else component)
            )
            unique.setdefault(cycle_edges(cycle), cycle)
    required = token_internal_edges(initial_objects()) | DECLARED_EDGES
    completions = tuple(
        unique[edges]
        for edges in sorted(unique, key=lambda item: tuple(sorted(item)))
    )
    for completion in completions:
        if not required <= cycle_edges(completion):
            raise AssertionError("target completion lost a required edge")
    return completions


def replay_completion(target_cycle: Sequence[int]) -> CompletionReplay:
    target = cycle_edges(target_cycle)
    required = token_internal_edges(initial_objects()) | DECLARED_EDGES
    if not required <= target:
        raise AssertionError("completion omits a token or declared target edge")

    objects = initial_objects()
    stack = object_projection(objects)
    if stack != tuple(range(14)):
        raise AssertionError("unexpected exact-double-0 empty-gap materialization")
    marked = token_internal_edges(objects)
    initial_marked = marked_potential(stack, marked)
    initial_maximal = run_potential(maximal_runs(stack, target))
    physical_cuts: list[int] = []
    executed_flips = 0

    for object_cut in OBJECT_CUTS:
        following, physical_cut, additions = advance_objects(objects, object_cut)
        physical_cuts.append(physical_cut)

        if 0 < physical_cut < len(stack):
            boundary = normalized_edge(stack[physical_cut - 1], stack[physical_cut])
            if boundary in marked:
                raise AssertionError("object cut breaks a committed bond")
        if physical_cut >= 2:
            stack = tuple(reversed(stack[:physical_cut])) + stack[physical_cut:]
            executed_flips += 1

        adjacent = physical_edges(stack)
        for addition in additions:
            if addition not in target:
                raise AssertionError("declared landing is not a target edge")
            if addition not in adjacent:
                raise AssertionError("declared landing is not physically adjacent")
        marked = frozenset(set(marked) | set(additions))
        if not marked <= adjacent:
            raise AssertionError("prefix reversal lost a committed bond")

        objects = following
        if stack != object_projection(objects):
            raise AssertionError("tagged object replay does not project to stack")
        if token_internal_edges(objects) != marked:
            raise AssertionError("token components disagree with committed bonds")
        if marked_potential(stack, marked) != tracked_token_potential(objects):
            raise AssertionError("tracked and committed-bond potentials disagree")

    final_marked = marked_potential(stack, marked)
    final_maximal = run_potential(maximal_runs(stack, target))
    return CompletionReplay(
        target_cycle=tuple(target_cycle),
        physical_cuts=tuple(physical_cuts),
        executed_flips=executed_flips,
        initial_marked_potential=initial_marked,
        final_marked_potential=final_marked,
        marked_gain=initial_marked - final_marked - FLIP_COST * executed_flips,
        initial_maximal_potential=initial_maximal,
        final_maximal_potential=final_maximal,
        maximal_run_gain=initial_maximal
        - final_maximal
        - FLIP_COST * executed_flips,
        final_stack=stack,
    )


def component_index(
    stack: Sequence[int], marked_edges: frozenset[tuple[int, int]]
) -> dict[int, int]:
    result: dict[int, int] = {}
    for index, component in enumerate(marked_components(stack, marked_edges)):
        for value in component:
            result[value] = index
    return result


def exhaustive_transport_check(maximum_n: int) -> ExhaustiveTransport:
    if maximum_n < 2 or maximum_n > 8:
        raise ValueError("maximum_n must lie in [2,8]")
    marked_states = legal_flips = optional_merges = 0
    maximum_latent_credit = 0
    for size in range(2, maximum_n + 1):
        target = cycle_edges(tuple(range(size)))
        for stack in itertools.permutations(range(size)):
            realized = tuple(sorted(target & physical_edges(stack)))
            for mask in range(1 << len(realized)):
                marked = frozenset(
                    edge
                    for index, edge in enumerate(realized)
                    if mask & (1 << index)
                )
                before = marked_potential(stack, marked)
                maximal = marked_potential(
                    stack, frozenset(target & physical_edges(stack))
                )
                if before < maximal:
                    raise AssertionError(
                        "committed partition is not a refinement potential"
                    )
                maximum_latent_credit = max(
                    maximum_latent_credit, before - maximal
                )
                marked_states += 1
                for cut in range(1, size + 1):
                    if cut < size:
                        boundary = normalized_edge(stack[cut - 1], stack[cut])
                        if boundary in marked:
                            continue
                    following = tuple(reversed(stack[:cut])) + stack[cut:]
                    if not marked <= physical_edges(following):
                        raise AssertionError("legal boundary flip lost a marked bond")
                    if marked_potential(following, marked) != before:
                        raise AssertionError("transport changed committed-run potential")
                    legal_flips += 1

                    indices = component_index(following, marked)
                    for edge in sorted(target & physical_edges(following) - marked):
                        left, right = edge
                        if indices[left] == indices[right]:
                            continue
                        enlarged = frozenset(set(marked) | {edge})
                        drop = before - marked_potential(following, enlarged)
                        if drop not in {
                            2 * SINGLETON_WEIGHT - BLOCK_WEIGHT,
                            SINGLETON_WEIGHT,
                            BLOCK_WEIGHT,
                        }:
                            raise AssertionError(
                                f"unexpected committed merge drop {drop}"
                            )
                        if drop <= 0:
                            raise AssertionError("committing a bond did not help")
                        optional_merges += 1
    return ExhaustiveTransport(
        maximum_n=maximum_n,
        marked_states=marked_states,
        legal_boundary_flips=legal_flips,
        optional_merges=optional_merges,
        maximum_latent_credit=maximum_latent_credit,
    )


def build_report(maximum_n: int = 6) -> dict[str, object]:
    if BLOCK_WEIGHT > 2 * SINGLETON_WEIGHT:
        raise AssertionError("marked-run potential is not bounded by A*n")
    merge_credits = {
        "singleton_singleton": 2 * SINGLETON_WEIGHT - BLOCK_WEIGHT,
        "singleton_block": SINGLETON_WEIGHT,
        "block_block": BLOCK_WEIGHT,
    }
    if min(merge_credits.values()) <= 0:
        raise AssertionError("committing a target bond must lower the potential")

    transport = exhaustive_transport_check(maximum_n)
    gap_transport = gap_transport_check()
    trivial_cuts = trivial_cut_check()
    completions = target_completions()
    replays = tuple(replay_completion(cycle) for cycle in completions)
    if len(replays) != 8:
        raise AssertionError(f"expected eight exact-double-0 completions, got {len(replays)}")
    if {row.physical_cuts for row in replays} != {EXPECTED_PHYSICAL_CUTS}:
        raise AssertionError("physical cut translation changed")
    if {row.executed_flips for row in replays} != {7}:
        raise AssertionError("the displayed branch should have seven nontrivial flips")
    if {row.marked_gain for row in replays} != {92}:
        raise AssertionError("committed-bond gain depends on target completion")

    displayed = next(
        row for row in replays if cycle_edges(row.target_cycle) == cycle_edges(DISPLAYED_BLOCKING_CYCLE)
    )
    if displayed.maximal_run_gain != -2910:
        raise AssertionError("published concrete counterexample gain changed")
    discrepancy = displayed.marked_gain - displayed.maximal_run_gain
    if discrepancy != 3002:
        raise AssertionError("counterexample discrepancy changed")
    if discrepancy != merge_credits["singleton_singleton"] + merge_credits[
        "singleton_block"
    ]:
        raise AssertionError("the two omitted initial bonds do not explain the gap")

    batch_margin_micro = (
        SCALE * min(row.marked_gain for row in replays)
        - TWO_RETURN_DEBT_MICRO
        - OBSERVATION_COST_MICRO
    )
    if batch_margin_micro != 4472:
        raise AssertionError("two-return marked-bond margin changed")

    maximal_gains = [row.maximal_run_gain for row in replays]
    return {
        "status": "committed-bond lifting witness verified",
        "weights": {
            "singleton": SINGLETON_WEIGHT,
            "block": BLOCK_WEIGHT,
            "flip": FLIP_COST,
        },
        "linear_upper_bound": {
            "potential_at_most": f"{SINGLETON_WEIGHT}*n",
            "condition": f"{BLOCK_WEIGHT} <= 2*{SINGLETON_WEIGHT}",
            "satisfied": True,
        },
        "merge_credits": merge_credits,
        "small_state_transport": asdict(transport),
        "gap_transport": asdict(gap_transport),
        "trivial_cut_transport": asdict(trivial_cuts),
        "exact_double_0": {
            "target_forest_components": [list(row) for row in forest_components()],
            "target_completions": len(replays),
            "physical_cuts": list(EXPECTED_PHYSICAL_CUTS),
            "marked_gain_min": min(row.marked_gain for row in replays),
            "marked_gain_max": max(row.marked_gain for row in replays),
            "maximal_run_gain_min": min(maximal_gains),
            "maximal_run_gain_max": max(maximal_gains),
            "maximal_run_blockers": sum(value < 0 for value in maximal_gains),
            "displayed_counterexample": {
                "cycle": list(DISPLAYED_BLOCKING_CYCLE),
                "maximal_run_gain": displayed.maximal_run_gain,
                "marked_gain": displayed.marked_gain,
                "initial_maximal_potential": displayed.initial_maximal_potential,
                "initial_marked_potential": displayed.initial_marked_potential,
                "final_potential": displayed.final_marked_potential,
                "discrepancy": discrepancy,
            },
        },
        "two_return_batch": {
            "escape_slack": 92,
            "return_debt": 22,
            "observation_charge": "1/8",
            "net_margin": "559/8",
            "net_margin_micro": batch_margin_micro,
        },
        "scope": (
            "This proves the completion-independent lifting of the certified "
            "branch to a committed-bond potential. It is not a complete "
            "1799/1100 controller or a new general upper bound."
        ),
    }


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--maximum-n", type=int, default=6)
    parser.add_argument("--json-out", type=Path)
    args = parser.parse_args()
    report = build_report(args.maximum_n)
    rendered = json.dumps(report, indent=2, sort_keys=True) + "\n"
    print(rendered, end="")
    if args.json_out is not None:
        args.json_out.parent.mkdir(parents=True, exist_ok=True)
        args.json_out.write_text(rendered, encoding="utf-8")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
