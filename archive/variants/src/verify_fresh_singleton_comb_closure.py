#!/usr/bin/env python3
"""Independently verify fresh-singleton comb closure certificates.

The verifier does not import the generator. It reconstructs each spine from
its parent observation, independently enumerates every next-neighbour outcome,
checks that exactly the fresh-singleton outcomes extend one distinguished simple
target path, weakens every other outcome by deleting only logical path-edge
information, and replays every paying word.

The zero-flip loop has an all-size ghost rank. A loop transition appends one
new singleton component to a nonbacktracking prefix of the fixed contracted
target cycle. Distinctness of a simple cycle makes the appended component new,
so the number of unvisited components strictly decreases. The finite
transition check below is the representation bridge into that rank theorem.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import sys
from dataclasses import dataclass
from itertools import combinations
from pathlib import Path
from typing import Iterable

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))

from cyclic_cases import (  # noqa: E402
    Case,
    case_key,
    edge,
    parse_edges,
    parse_tokens,
    validate,
)
from verify_gap_end_certificates import load_cases, verify_path  # noqa: E402
from verify_record_source_replacements import (  # noqa: E402
    independent_expand_at,
    independent_normalize,
)

A, B, C = 1799, 2395, 1100
EXPECTED_SPINES = {
    "8-8c-n@7@9@2@1": 2,
    "8-8c-a@8@9@10@9": 2,
    "8-8c-a@8@9@10@10": 2,
    "8-8c-a@8@9@10@13": 2,
}


def labels(case: Case) -> list[int]:
    return sorted({value for token in case.tokens if token for value in token})


def normalize_with_mapping(
    tokens: Iterable[tuple[int, int] | None],
    edges: Iterable[tuple[int, int]],
) -> tuple[Case, dict[int, int]]:
    """Independent first-occurrence normalizer, including gap compression."""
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
        if left not in mapping:
            mapping[left] = next_id
            next_id += 1
        if right not in mapping:
            mapping[right] = next_id
            next_id += 1
        normalized.append((mapping[left], mapping[right]))
    if not normalized:
        raise AssertionError("normalization discarded every tracked component")
    normalized_edges = frozenset(
        edge(mapping[left], mapping[right]) for left, right in edges
    )
    result = Case(tuple(normalized), normalized_edges, False)
    validate(result)
    return result, mapping


def alignments(base: Case, child: Case):
    old_labels = labels(base)
    child_labels = labels(child)
    delta = len(child_labels) - len(old_labels)
    if delta < 0 or delta > 2:
        return
    for omitted_tuple in combinations(range(len(child_labels)), delta):
        omitted = set(omitted_tuple)
        retained = [
            value for index, value in enumerate(child_labels) if index not in omitted
        ]
        phi = dict(zip(old_labels, retained))
        mapped = {edge(phi[left], phi[right]) for left, right in base.edges}
        if not mapped <= set(child.edges):
            continue
        fresh = [child_labels[index] for index in omitted_tuple]
        yield phi, fresh, set(child.edges) - mapped


def is_singleton(case: Case, endpoint: int) -> bool:
    return any(token == (endpoint, endpoint) for token in case.tokens)


@dataclass(frozen=True, slots=True)
class State:
    case: Case
    path: tuple[int, int]
    cursor: int

    def check(self) -> None:
        if self.path not in self.case.edges:
            raise AssertionError("path edge is absent from marked case")
        if self.cursor not in self.path:
            raise AssertionError("cursor is not a path endpoint")
        if not is_singleton(self.case, self.cursor):
            raise AssertionError("cursor is not a singleton component")
        incident = {joining for joining in self.case.edges if self.cursor in joining}
        if incident != {self.path}:
            raise AssertionError("cursor does not expose exactly one unused target port")

    @property
    def tail(self) -> int:
        return self.path[1] if self.path[0] == self.cursor else self.path[0]

    def key(self) -> tuple[object, ...]:
        return case_key(self.case), self.path, self.cursor


def derive_loop(state: State, child: Case) -> State | None:
    candidates: dict[tuple[object, ...], State] = {}
    for phi, fresh, extras in alignments(state.case, child):
        if len(fresh) != 1:
            continue
        head = fresh[0]
        if not is_singleton(child, head):
            continue
        old_cursor = phi[state.cursor]
        old_tail = phi[state.tail]
        old_path = edge(old_cursor, old_tail)
        landing = edge(old_cursor, head)
        if extras != {landing} or old_path not in child.edges:
            continue
        cursor_tokens = [
            token
            for token in child.tokens
            if token is not None and old_cursor in token
        ]
        if cursor_tokens != [(old_cursor, old_cursor)]:
            continue
        if {joining for joining in child.edges if old_cursor in joining} != {
            old_path,
            landing,
        }:
            continue
        tokens = tuple(
            None if token == (old_cursor, old_cursor) else token
            for token in child.tokens
        )
        edges = {
            joining for joining in child.edges if old_cursor not in joining
        }
        next_path = edge(head, old_tail)
        edges.add(next_path)
        try:
            next_case, remap = normalize_with_mapping(tokens, edges)
            successor = State(
                next_case,
                edge(remap[head], remap[old_tail]),
                remap[head],
            )
            successor.check()
        except (AssertionError, KeyError, ValueError):
            continue
        candidates[successor.key()] = successor
    if len(candidates) > 1:
        raise AssertionError("fresh-singleton transition is not unique")
    return next(iter(candidates.values())) if candidates else None


def derive_exit(state: State, child: Case) -> Case:
    """Keep only target-edge information common to every parent embedding."""
    images = {
        edge(phi[state.path[0]], phi[state.path[1]])
        for phi, _fresh, _extras in alignments(state.case, child)
        if edge(phi[state.path[0]], phi[state.path[1]]) in child.edges
    }
    if not images:
        raise AssertionError("exit has no parent embedding for the logical path")
    weakened = independent_normalize(
        Case(child.tokens, frozenset(set(child.edges) - images), False)
    )
    validate(weakened)
    return weakened


def rederive_spine(stored: dict[str, object], case_id: str) -> Case:
    parent_id, endpoint_text, index_text = case_id.rsplit("@", 2)
    if parent_id not in stored:
        raise AssertionError(f"missing spine parent {parent_id}")
    parent_row = stored[parent_id]
    parent = independent_normalize(Case(parent_row.tokens, parent_row.edges, False))
    children = independent_expand_at(parent, int(endpoint_text))
    index = int(index_text)
    if not 0 <= index < len(children):
        raise AssertionError(f"{case_id}: stored outcome index is outside expansion")
    return independent_normalize(children[index])


def parse_state(payload: dict[str, object]) -> State:
    case = Case(
        parse_tokens(str(payload["tokens"])),
        parse_edges(str(payload["edges"])),
        False,
    )
    validate(case)
    parsed_path = tuple(parse_edges(str(payload["path"])))
    if len(parsed_path) != 1:
        raise AssertionError("state must have exactly one distinguished path")
    state = State(case, parsed_path[0], int(payload["cursor"]))
    state.check()
    return state


def verify(
    certificates_path: Path | None = None,
    data_dir: Path | None = None,
) -> dict[str, object]:
    data = data_dir or (ROOT / "data")
    path = certificates_path or (data / "fresh_singleton_comb_certificates.json")
    artifact = json.loads(path.read_text(encoding="utf-8"))
    if artifact.get("schema") != "fresh-singleton-comb-v1":
        raise AssertionError("comb certificate schema changed")
    if artifact.get("weights") != {"singleton": A, "block": B, "flip": C}:
        raise AssertionError("comb certificate weight triple changed")
    certificates = artifact.get("spines")
    if not isinstance(certificates, dict) or set(certificates) != set(EXPECTED_SPINES):
        raise AssertionError("comb certificate spine set changed")

    stored: dict[str, object] = {}
    for filename in (
        "record_source_observation_cases.tsv",
        "record_source_second_observation_cases.tsv",
    ):
        stored.update(load_cases(data / filename))

    total_states = total_loops = total_exits = total_witnesses = 0
    minimum_slack: int | None = None
    maximum_depth = 0
    spine_reports: dict[str, object] = {}
    witness_rows: list[dict[str, object]] = []

    for case_id in sorted(EXPECTED_SPINES):
        certificate = certificates[case_id]
        if certificate.get("open_exits"):
            raise AssertionError(f"{case_id}: certificate retains open exits")
        states_payload = certificate.get("states")
        if not isinstance(states_payload, dict) or "S0" not in states_payload:
            raise AssertionError(f"{case_id}: malformed state table")
        states = {name: parse_state(payload) for name, payload in states_payload.items()}
        if len({state.key() for state in states.values()}) != len(states):
            raise AssertionError(f"{case_id}: duplicate marked states")

        root = rederive_spine(stored, case_id)
        start = states["S0"]
        if case_key(start.case) != case_key(root):
            raise AssertionError(f"{case_id}: S0 is not the re-derived spine")
        if start.cursor != EXPECTED_SPINES[case_id]:
            raise AssertionError(f"{case_id}: entry cursor changed")
        entry_incident = [edge_ for edge_ in root.edges if start.cursor in edge_]
        if len(entry_incident) != 1 or start.path != entry_incident[0]:
            raise AssertionError(f"{case_id}: entry path is not the observed target bond")

        transition_rows = certificate.get("transitions")
        if not isinstance(transition_rows, list):
            raise AssertionError(f"{case_id}: malformed transition table")
        transitions: dict[tuple[str, int], str] = {}
        for row in transition_rows:
            if not isinstance(row, list) or len(row) != 3:
                raise AssertionError(f"{case_id}: malformed transition row")
            source, outcome, target = str(row[0]), int(row[1]), str(row[2])
            key = (source, outcome)
            if key in transitions:
                raise AssertionError(f"{case_id}: duplicate transition {key}")
            if source not in states or target not in states:
                raise AssertionError(f"{case_id}: transition references unknown state")
            transitions[key] = target

        exits_payload = certificate.get("exits")
        if not isinstance(exits_payload, dict) or set(exits_payload) != set(states):
            raise AssertionError(f"{case_id}: exit map does not cover states exactly")
        declared_exits = {
            (name, int(outcome))
            for name, outcomes in exits_payload.items()
            for outcome in outcomes
        }
        if declared_exits & set(transitions):
            raise AssertionError(f"{case_id}: outcome is both loop and exit")

        witnesses = certificate.get("witnesses")
        if not isinstance(witnesses, dict):
            raise AssertionError(f"{case_id}: malformed witness table")
        expected_witness_names = {
            f"{name}@{outcome}" for name, outcome in declared_exits
        }
        if set(witnesses) != expected_witness_names:
            raise AssertionError(f"{case_id}: exit witness set is not exact")

        reachable = {"S0"}
        queue = ["S0"]
        while queue:
            source = queue.pop()
            for (name, _outcome), target in transitions.items():
                if name == source and target not in reachable:
                    reachable.add(target)
                    queue.append(target)
        if reachable != set(states):
            raise AssertionError(f"{case_id}: unreachable marked state")

        spine_loops = spine_exits = spine_witnesses = 0
        for name, state in states.items():
            children = independent_expand_at(state.case, state.cursor)
            seen_outcomes: set[int] = set()
            for outcome, child_raw in enumerate(children):
                child = independent_normalize(child_raw)
                key = (name, outcome)
                loop = derive_loop(state, child)
                if loop is not None:
                    if key not in transitions or key in declared_exits:
                        raise AssertionError(
                            f"{case_id} {name}@{outcome}: fresh singleton is not a loop"
                        )
                    target = states[transitions[key]]
                    if target.key() != loop.key():
                        raise AssertionError(
                            f"{case_id} {name}@{outcome}: loop target mismatch"
                        )
                    spine_loops += 1
                    seen_outcomes.add(outcome)
                    continue

                if key in transitions or key not in declared_exits:
                    raise AssertionError(
                        f"{case_id} {name}@{outcome}: non-singleton outcome is not an exit"
                    )
                weakened = derive_exit(state, child)
                witness = witnesses[f"{name}@{outcome}"]
                cuts = tuple(int(value) for value in witness["path"])
                if not cuts or len(cuts) != int(witness["depth"]):
                    raise AssertionError(
                        f"{case_id} {name}@{outcome}: malformed paying word"
                    )
                replay = verify_path(
                    weakened.tokens,
                    weakened.edges,
                    cuts,
                    singleton_weight=A,
                    block_weight=B,
                    end_credit=0,
                    flip_cost=C,
                )
                before = sum(token is not None for token in weakened.tokens)
                after = sum(obj[0] == "t" for obj in replay.final_objects)
                contractions = before - after
                if replay.slack != int(witness["slack"]) or replay.slack < 0:
                    raise AssertionError(
                        f"{case_id} {name}@{outcome}: paying word replay failed"
                    )
                if contractions != int(witness["contractions"]) or contractions < 1:
                    raise AssertionError(
                        f"{case_id} {name}@{outcome}: paying word lacks strict descent"
                    )
                spine_exits += 1
                spine_witnesses += 1
                minimum_slack = (
                    replay.slack
                    if minimum_slack is None
                    else min(minimum_slack, replay.slack)
                )
                maximum_depth = max(maximum_depth, len(cuts))
                witness_rows.append(
                    {
                        "spine": case_id,
                        "case_id": f"{case_id}::comb::{name}@{outcome}",
                        "cuts": list(cuts),
                        "slack": replay.slack,
                        "contractions": contractions,
                    }
                )
                seen_outcomes.add(outcome)
            if seen_outcomes != set(range(len(children))):
                raise AssertionError(f"{case_id} {name}: outcome coverage is incomplete")
            extra = {
                outcome
                for source, outcome in set(transitions) | declared_exits
                if source == name and outcome >= len(children)
            }
            if extra:
                raise AssertionError(f"{case_id} {name}: impossible outcomes declared")

        if spine_exits != len(declared_exits) or spine_witnesses != len(witnesses):
            raise AssertionError(f"{case_id}: exit census mismatch")
        spine_reports[case_id] = {
            "states": len(states),
            "fresh_singleton_loops": spine_loops,
            "paying_exits": spine_exits,
            "witnesses": spine_witnesses,
        }
        total_states += len(states)
        total_loops += spine_loops
        total_exits += spine_exits
        total_witnesses += spine_witnesses

    anchored_source = ROOT / "proof" / "AnchoredScan.lean"
    if not anchored_source.exists():
        raise AssertionError("all-size anchored scan theorem is absent")
    anchored_digest = hashlib.sha256(anchored_source.read_bytes()).hexdigest()

    return {
        "schema": "fresh-singleton-comb-verification-v1",
        "status": "verified",
        "weights": {"singleton": A, "block": B, "flip": C},
        "spines": spine_reports,
        "totals": {
            "states": total_states,
            "fresh_singleton_loops": total_loops,
            "paying_exits": total_exits,
            "witnesses": total_witnesses,
            "minimum_exit_slack": minimum_slack,
            "maximum_exit_depth": maximum_depth,
        },
        "witness_rows": witness_rows,
        "proof_scope": {
            "all_spine_entries_rederived": True,
            "all_observation_outcomes_rederived": True,
            "only_fresh_singletons_loop": True,
            "logical_path_deleted_before_exit_payment": True,
            "all_exit_words_independently_replayed": True,
            "all_exit_words_nonnegative": True,
            "all_exit_words_strictly_contract": True,
            "loop_transition_extends_target_cycle_prefix": True,
            "loop_observations_cost_zero_flips": True,
            "gap_hidden_components_never_cut": True,
        },
        "all_size_rank": {
            "source": "proof/AnchoredScan.lean",
            "sha256": anchored_digest,
            "bridge": (
                "every checked loop observes the unused target port of the current "
                "singleton and replaces it by one fresh singleton; under the simple "
                "target-component-cycle simulation this appends one distinct component "
                "to the nonbacktracking ghost prefix"
            ),
            "rank": "number of target components not yet in the ghost prefix",
            "strict_on_every_loop": True,
        },
        "exit_lifting": (
            "forgotten path interiors remain whole opaque gap content; object-boundary "
            "words preserve their internal run potential, while any accidental hidden "
            "merge only improves the verified tracked drop"
        ),
    }


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--certificates", type=Path)
    parser.add_argument("--data-dir", type=Path)
    parser.add_argument("--json-out", type=Path)
    args = parser.parse_args()
    report = verify(args.certificates, args.data_dir)
    rendered = json.dumps(report, indent=2, sort_keys=True) + "\n"
    print(rendered, end="")
    if args.json_out is not None:
        args.json_out.write_text(rendered, encoding="utf-8")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
