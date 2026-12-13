#!/usr/bin/env python3
"""Build recursive singleton-comb closure candidates for the two hard 8-8c leaves.

This generator is deliberately untrusted. The independent verifier must
reconstruct every stable-identity observation class, singleton continuation,
weakened exit case, and retained prefix-reversal witness.

A state separates ordinary revealed target bonds from one compressed ghost
path. The ghost path consumes one target port at each endpoint, but is never
available to a paying word. An observation continues only when the actual next
target component is a hidden singleton. The old current singleton is forgotten
and the path is composed. Every visible hit and every hidden block is weakened
by erasing the ghost path and becomes a finite paying-exit obligation.

Observation classes retain the exact source endpoint or gap position before
canonical relabeling. Canonically identical windows with different physical
target partners are therefore never silently identified.
"""
from __future__ import annotations

import argparse
import csv
import json
import subprocess
import sys
from dataclasses import dataclass
from pathlib import Path
from typing import Iterable

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))

from cyclic_cases import (  # noqa: E402
    Case,
    canonical,
    case_key,
    edge,
    format_edges,
    format_tokens,
    validate,
)
from verify_gap_end_certificates import load_cases, parse_path, verify_path  # noqa: E402
from verify_record_source_replacements import (  # noqa: E402
    independent_capacities,
    independent_expand_at,
    independent_graph,
)

A, B, C = 1799, 2395, 1100
SPINES = {
    "8-8c-n@7@9@2@1": 2,
    "8-8c-a@8@9@10@9": 2,
    "8-8c-a@8@9@10@10": 2,
    "8-8c-a@8@9@10@13": 2,
}
MAX_STATES = 256


def fingerprint(case: Case) -> tuple[object, object, bool]:
    return case.tokens, case.edges, case.cycle


def normalize_with_mapping(
    tokens: Iterable[tuple[int, int] | None],
    edges: Iterable[tuple[int, int]],
) -> tuple[tuple[tuple[int, int] | None, ...], frozenset[tuple[int, int]], dict[int, int]]:
    """First-occurrence relabeling that retains anonymous gaps.

    Unlike ``canonical(Case(...))``, this helper does not assume the compressed
    edge graph is a forest. A ghost-path return can form an abstract cycle even
    though erasing the ghost restores a valid physical exit case.
    """
    mapping: dict[int, int] = {}
    next_id = 0
    normalized: list[tuple[int, int] | None] = []
    for token in tokens:
        if token is None:
            if not normalized or normalized[-1] is None:
                continue
            normalized.append(None)
            continue
        left, right = token
        for value in (left, right):
            if value not in mapping:
                mapping[value] = next_id
                next_id += 1
        normalized.append((mapping[left], mapping[right]))
    normalized_edges = frozenset(edge(mapping[a], mapping[b]) for a, b in edges)
    return tuple(normalized), normalized_edges, mapping


@dataclass(frozen=True, slots=True)
class Observation:
    key: str
    kind: str
    shape: str | None
    tokens: tuple[tuple[int, int] | None, ...]
    edges: frozenset[tuple[int, int]]
    compressed_cycle: bool
    old_to_child: tuple[tuple[int, int], ...]
    fresh_to_child: tuple[int, ...]

    def old_map(self) -> dict[int, int]:
        return dict(self.old_to_child)

    def forest_case(self) -> Case:
        if self.compressed_cycle:
            raise AssertionError("compressed cycle is not a forest Case")
        result = Case(self.tokens, self.edges, False)
        validate(result)
        return result


@dataclass(frozen=True, slots=True)
class GhostState:
    compressed: Case
    direct_edges: frozenset[tuple[int, int]]
    ghost: tuple[int, int]
    cursor: int
    anchor: int

    def __post_init__(self) -> None:
        if self.compressed.cycle:
            raise ValueError("comb state cannot already be a cycle")
        if self.ghost in self.direct_edges:
            raise ValueError("ghost path was counted as a direct edge")
        if self.compressed.edges != self.direct_edges | {self.ghost}:
            raise ValueError("compressed edge partition is inconsistent")
        token = next(
            (token for token in self.compressed.tokens if token and self.cursor in token),
            None,
        )
        if token != (self.cursor, self.cursor):
            raise ValueError("comb cursor must be a singleton")
        if self.cursor not in self.ghost or self.anchor not in self.ghost:
            raise ValueError("ghost path endpoints do not match cursor/anchor")
        if self.cursor == self.anchor:
            raise ValueError("ghost path endpoints collapsed")
        room = independent_capacities(self.compressed)
        if room.get(self.cursor, 0) != 1:
            raise ValueError("comb cursor does not have exactly one free target port")
        validate(self.compressed)

    def key(self) -> tuple[object, ...]:
        return (
            case_key(self.compressed),
            tuple(sorted(self.direct_edges)),
            self.ghost,
            self.cursor,
            self.anchor,
        )


def make_state(
    tokens: Iterable[tuple[int, int] | None],
    direct_edges: Iterable[tuple[int, int]],
    ghost: tuple[int, int],
    cursor: int,
    anchor: int,
) -> GhostState:
    normalized_tokens, normalized_edges, mapping = normalize_with_mapping(
        tokens, frozenset(direct_edges) | {edge(*ghost)}
    )
    compressed = Case(normalized_tokens, normalized_edges, False)
    validate(compressed)
    normalized_direct = frozenset(
        edge(mapping[a], mapping[b]) for a, b in direct_edges
    )
    normalized_ghost = edge(mapping[ghost[0]], mapping[ghost[1]])
    return GhostState(
        compressed,
        normalized_direct,
        normalized_ghost,
        mapping[cursor],
        mapping[anchor],
    )


def observation_classes(case: Case, endpoint: int) -> tuple[Observation, ...]:
    """Enumerate physical next-neighbour classes with exact transport maps."""
    room = independent_capacities(case)
    if case.cycle or room.get(endpoint, 0) <= 0:
        raise AssertionError("observation endpoint is not free")
    old_labels = sorted(
        {value for token in case.tokens if token is not None for value in token}
    )
    observations: list[Observation] = []

    for other in sorted(room):
        if other == endpoint or room[other] <= 0:
            continue
        joining = edge(endpoint, other)
        if joining in case.edges:
            continue
        components, cycles = independent_graph(case, joining)
        if cycles and (cycles != 1 or components != 1):
            continue
        # No new labels are introduced. Keeping the source labels and gaps is
        # the unique stable-identity transport, including abstract cycle closes.
        observations.append(
            Observation(
                key=f"existing:{other}",
                kind="existing",
                shape=None,
                tokens=case.tokens,
                edges=case.edges | {joining},
                compressed_cycle=bool(cycles),
                old_to_child=tuple((label, label) for label in old_labels),
                fresh_to_child=(),
            )
        )

    ids = set(old_labels)
    fresh = max(ids) + 1
    pair = fresh + 1
    shapes = (
        ("singleton", (fresh, fresh), (fresh,)),
        ("forward-block", (fresh, pair), (fresh, pair)),
        ("reverse-block", (pair, fresh), (fresh, pair)),
    )
    for gap_index, token in enumerate(case.tokens):
        if token is not None:
            continue
        for shape_name, shape, new_labels in shapes:
            raw_tokens = (
                case.tokens[:gap_index]
                + (None, shape, None)
                + case.tokens[gap_index + 1 :]
            )
            tokens, edges, mapping = normalize_with_mapping(
                raw_tokens, case.edges | {edge(endpoint, fresh)}
            )
            child = Case(tokens, edges, False)
            validate(child)
            observations.append(
                Observation(
                    key=f"gap:{gap_index}:{shape_name}",
                    kind="fresh",
                    shape=shape_name,
                    tokens=tokens,
                    edges=edges,
                    compressed_cycle=False,
                    old_to_child=tuple(
                        (label, mapping[label]) for label in old_labels
                    ),
                    fresh_to_child=tuple(mapping[label] for label in new_labels),
                )
            )
    keys = [row.key for row in observations]
    if len(keys) != len(set(keys)):
        raise AssertionError("observation class keys are not unique")
    return tuple(sorted(observations, key=lambda row: row.key))


def singleton_advance(state: GhostState, observation: Observation) -> GhostState | None:
    """Compose the path across one newly observed hidden singleton."""
    if observation.kind != "fresh" or observation.shape != "singleton":
        return None
    if len(observation.fresh_to_child) != 1:
        raise AssertionError("singleton observation has the wrong fresh map")
    mapping = observation.old_map()
    old_cursor = mapping[state.cursor]
    old_anchor = mapping[state.anchor]
    fresh = observation.fresh_to_child[0]
    child = observation.forest_case()
    ghost_image = edge(mapping[state.ghost[0]], mapping[state.ghost[1]])
    new_bond = edge(old_cursor, fresh)
    if ghost_image not in child.edges or new_bond not in child.edges:
        raise AssertionError("singleton observation lost one path segment")
    old_token = next(
        (token for token in child.tokens if token and old_cursor in token), None
    )
    fresh_token = next(
        (token for token in child.tokens if token and fresh in token), None
    )
    if old_token != (old_cursor, old_cursor) or fresh_token != (fresh, fresh):
        raise AssertionError("singleton continuation changed token shape")
    tokens = tuple(None if token == old_token else token for token in child.tokens)
    mapped_direct = frozenset(
        edge(mapping[a], mapping[b]) for a, b in state.direct_edges
    )
    if not mapped_direct <= child.edges:
        raise AssertionError("singleton observation destroyed a direct bond")
    return make_state(
        tokens,
        mapped_direct,
        edge(old_anchor, fresh),
        fresh,
        old_anchor,
    )


def exit_case(state: GhostState, observation: Observation) -> Case | None:
    """Erase the compressed path while retaining the actual observed bond."""
    mapping = observation.old_map()
    ghost_image = edge(mapping[state.ghost[0]], mapping[state.ghost[1]])
    if ghost_image not in observation.edges:
        raise AssertionError("observation lost the ghost image")
    direct_edges = frozenset(pair for pair in observation.edges if pair != ghost_image)
    try:
        weakened = canonical(Case(observation.tokens, direct_edges, False))
        validate(weakened)
    except ValueError:
        return None
    return weakened


def spine_case(stored: dict[str, object], case_id: str) -> Case:
    parent_id, endpoint, outcome = case_id.rsplit("@", 2)
    parent = stored[parent_id]
    probe = canonical(Case(parent.tokens, parent.edges, False))
    result = canonical(independent_expand_at(probe, int(endpoint))[int(outcome)])
    validate(result)
    return result


def initial_state(base: Case, cursor: int) -> GhostState:
    incident = [pair for pair in base.edges if cursor in pair]
    if len(incident) != 1:
        raise AssertionError("comb entry does not have one predecessor bond")
    ghost = incident[0]
    anchor = ghost[0] if ghost[1] == cursor else ghost[1]
    return make_state(base.tokens, base.edges - {ghost}, ghost, cursor, anchor)


def load_existing_witnesses(data: Path):
    result: dict[tuple[object, object, bool], tuple[tuple[int, ...], int, str]] = {}
    for case_name, path_name in (
        ("record_source_observation_cases.tsv", "record_source_observation_paths.tsv"),
        (
            "record_source_second_observation_cases.tsv",
            "record_source_second_observation_paths.tsv",
        ),
    ):
        cases = load_cases(data / case_name)
        with (data / path_name).open(newline="") as handle:
            for row in csv.DictReader(handle, delimiter="\t"):
                if row.get("status") != "pass" or row["id"] not in cases:
                    continue
                source = cases[row["id"]]
                try:
                    case = canonical(Case(source.tokens, source.edges, False))
                except ValueError:
                    continue
                cuts = parse_path(row.get("path", ""))
                if not cuts:
                    continue
                replay = verify_path(
                    case.tokens,
                    case.edges,
                    cuts,
                    singleton_weight=A,
                    block_weight=B,
                    end_credit=0,
                    flip_cost=C,
                )
                if replay.slack < 0:
                    raise AssertionError(f"stored path became negative: {row['id']}")
                candidate = (cuts, replay.slack, row["id"])
                old = result.get(fingerprint(case))
                if old is None or (len(cuts), -replay.slack) < (len(old[0]), -old[1]):
                    result[fingerprint(case)] = candidate
    return result


def crack(searcher: Path, case: Case, cap_millions: int) -> dict[str, object]:
    completed = subprocess.run(
        [
            str(searcher),
            format_tokens(case.tokens),
            format_edges(case.edges),
            str(cap_millions),
            "--best-first",
        ],
        capture_output=True,
        text=True,
        check=True,
    )
    return json.loads(completed.stdout)


def witness_for(
    case: Case,
    existing,
    searcher: Path | None,
    cap_millions: int,
    escalate_millions: int,
) -> dict[str, object] | None:
    retained = existing.get(fingerprint(case))
    if retained is not None:
        cuts, slack, source_id = retained
        return {
            "path": list(cuts),
            "slack": slack,
            "source": f"retained:{source_id}",
            "generated": 0,
        }
    if searcher is None or max(cap_millions, escalate_millions) <= 0:
        return None
    first = crack(searcher, case, max(1, cap_millions))
    if first.get("status") != "pass" and escalate_millions > cap_millions:
        first = crack(searcher, case, escalate_millions)
    if first.get("status") != "pass":
        return None
    cuts = tuple(int(value) for value in first["path"])
    replay = verify_path(
        case.tokens,
        case.edges,
        cuts,
        singleton_weight=A,
        block_weight=B,
        end_credit=0,
        flip_cost=C,
    )
    if replay.slack != int(first["slack"]) or replay.slack < 0:
        raise AssertionError("native witness did not replay independently")
    return {
        "path": list(cuts),
        "slack": replay.slack,
        "source": "native-best-first",
        "generated": int(first.get("generated", 0)),
    }


def serialize_state(state: GhostState) -> dict[str, object]:
    return {
        "tokens": format_tokens(state.compressed.tokens),
        "direct_edges": format_edges(state.direct_edges),
        "ghost": f"{state.ghost[0]}-{state.ghost[1]}",
        "cursor": state.cursor,
        "anchor": state.anchor,
    }


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--searcher", type=Path)
    parser.add_argument("--cap-millions", type=int, default=0)
    parser.add_argument("--escalate-millions", type=int, default=0)
    parser.add_argument(
        "--out", type=Path, default=ROOT / "data/ghost_comb_closure.json"
    )
    parser.add_argument("--only", nargs="*", default=None)
    args = parser.parse_args()

    data = ROOT / "data"
    stored: dict[str, object] = {}
    for table in (
        "record_source_observation_cases.tsv",
        "record_source_second_observation_cases.tsv",
    ):
        stored.update(load_cases(data / table))
    existing = load_existing_witnesses(data)

    targets = args.only or list(SPINES)
    certificates: dict[str, object] = {}
    for case_id in targets:
        start = initial_state(spine_case(stored, case_id), SPINES[case_id])
        states: dict[tuple[object, ...], tuple[str, GhostState]] = {
            start.key(): ("S0", start)
        }
        order = [start.key()]
        transitions: list[dict[str, object]] = []
        exits: dict[str, object] = {}
        open_exits: list[dict[str, object]] = []
        witness_cache: dict[tuple[object, object, bool], dict[str, object] | None] = {}
        compressed_cycle_exits = 0
        invalid_weakenings = 0
        index = 0
        while index < len(order):
            key = order[index]
            name, state = states[key]
            index += 1
            for observation in observation_classes(state.compressed, state.cursor):
                successor = singleton_advance(state, observation)
                if successor is not None:
                    successor_key = successor.key()
                    if successor_key not in states:
                        if len(states) >= MAX_STATES:
                            raise AssertionError("ghost comb exceeded finite state cap")
                        states[successor_key] = (f"S{len(states)}", successor)
                        order.append(successor_key)
                    transitions.append(
                        {
                            "state": name,
                            "observation": observation.key,
                            "target": states[successor_key][0],
                            "kind": "hidden-singleton-advance",
                        }
                    )
                    continue
                if observation.compressed_cycle:
                    compressed_cycle_exits += 1
                weak = exit_case(state, observation)
                exit_id = f"{name}::{observation.key}"
                if weak is None:
                    invalid_weakenings += 1
                    open_exits.append(
                        {
                            "exit": exit_id,
                            "reason": "ghost-erasure-not-a-forest",
                            "tokens": format_tokens(observation.tokens),
                            "edges": format_edges(observation.edges),
                        }
                    )
                    continue
                weak_key = fingerprint(weak)
                if weak_key not in witness_cache:
                    witness_cache[weak_key] = witness_for(
                        weak,
                        existing,
                        args.searcher,
                        args.cap_millions,
                        args.escalate_millions,
                    )
                witness = witness_cache[weak_key]
                if witness is None:
                    open_exits.append(
                        {
                            "exit": exit_id,
                            "reason": "no-retained-paying-witness",
                            "tokens": format_tokens(weak.tokens),
                            "edges": format_edges(weak.edges),
                        }
                    )
                else:
                    exits[exit_id] = {
                        "tokens": format_tokens(weak.tokens),
                        "edges": format_edges(weak.edges),
                        "compressed_cycle": observation.compressed_cycle,
                        **witness,
                    }
            args.out.parent.mkdir(parents=True, exist_ok=True)
            partial = dict(certificates)
            partial[case_id] = {
                "states": {value[0]: serialize_state(value[1]) for value in states.values()},
                "transitions": transitions,
                "exits": exits,
                "open_exits": open_exits,
            }
            args.out.write_text(json.dumps(partial, indent=2, sort_keys=True) + "\n")

        certificates[case_id] = {
            "states": {value[0]: serialize_state(value[1]) for value in states.values()},
            "transitions": transitions,
            "exits": exits,
            "open_exits": open_exits,
            "summary": {
                "states": len(states),
                "transitions": len(transitions),
                "paying_exits": len(exits),
                "open_exits": len(open_exits),
                "compressed_cycle_exits": compressed_cycle_exits,
                "invalid_weakenings": invalid_weakenings,
                "unique_exit_cases": len(witness_cache),
            },
        }
        args.out.write_text(json.dumps(certificates, indent=2, sort_keys=True) + "\n")
        print(case_id, certificates[case_id]["summary"], flush=True)

    complete = set(certificates) == set(targets) and all(
        not row["open_exits"] for row in certificates.values()
    )
    print(
        json.dumps(
            {
                "complete": complete,
                "spines": {
                    key: value["summary"] for key, value in certificates.items()
                },
            },
            indent=2,
            sort_keys=True,
        )
    )
    return 0 if complete else 2


if __name__ == "__main__":
    raise SystemExit(main())
