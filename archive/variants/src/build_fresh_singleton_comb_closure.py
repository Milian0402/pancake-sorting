#!/usr/bin/env python3
"""Build paying fresh-singleton comb controllers for the two hard 8-8c leaves.

Only a genuinely fresh singleton outcome stays in the zero-flip loop. The
current singleton is then forgotten into its positional gap and the distinguished
target path is extended to the new singleton. Every tracked coincidence and
every fresh block is an exit and must carry a paying object-boundary word.

The generated JSON is discovery output. ``verify_fresh_singleton_comb_closure``
independently re-derives every observation, transition, exit weakening and word.
"""
from __future__ import annotations

import argparse
import json
import subprocess
import sys
import time
from dataclasses import dataclass
from itertools import combinations
from pathlib import Path
from typing import Iterable

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))

from cyclic_cases import (  # noqa: E402
    Case,
    _expand_at,
    canonical,
    case_key,
    edge,
    format_edges,
    format_tokens,
    validate,
)
from verify_gap_end_certificates import load_cases, verify_path  # noqa: E402

A, B, C = 1799, 2395, 1100
SPINES = {
    "8-8c-n@7@9@2@1": 2,
    "8-8c-a@8@9@10@9": 2,
    "8-8c-a@8@9@10@10": 2,
    "8-8c-a@8@9@10@13": 2,
}
MAX_STATES = 256


def labels(case: Case) -> list[int]:
    return sorted({value for token in case.tokens if token for value in token})


def canonical_with_mapping(
    tokens: Iterable[tuple[int, int] | None],
    edges: Iterable[tuple[int, int]],
    cycle: bool = False,
) -> tuple[Case, dict[int, int]]:
    mapping: dict[int, int] = {}
    next_id = 0
    out_tokens: list[tuple[int, int] | None] = []
    for token in tokens:
        if token is None:
            if cycle:
                continue
            if not out_tokens or out_tokens[-1] is None:
                continue
            out_tokens.append(None)
            continue
        left, right = token
        for value in (left, right):
            if value not in mapping:
                mapping[value] = next_id
                next_id += 1
        out_tokens.append((mapping[left], mapping[right]))
    if not out_tokens:
        raise ValueError("canonical state became empty")
    out_edges = frozenset(edge(mapping[a], mapping[b]) for a, b in edges)
    result = Case(tuple(out_tokens), out_edges, cycle)
    validate(result)
    return result, mapping


def alignments(base: Case, child: Case):
    """Order-preserving old-label injections into one observation child."""
    old = labels(base)
    new = labels(child)
    delta = len(new) - len(old)
    if delta < 0 or delta > 2:
        return
    for skipped_indices in combinations(range(len(new)), delta):
        skipped = set(skipped_indices)
        kept = [value for i, value in enumerate(new) if i not in skipped]
        phi = dict(zip(old, kept))
        mapped_edges = {edge(phi[a], phi[b]) for a, b in base.edges}
        if not mapped_edges <= set(child.edges):
            continue
        fresh = [new[i] for i in skipped_indices]
        yield phi, fresh, set(child.edges) - mapped_edges


def singleton_token(case: Case, endpoint: int) -> bool:
    return any(token == (endpoint, endpoint) for token in case.tokens)


@dataclass(frozen=True, slots=True)
class MarkedState:
    case: Case
    path: tuple[int, int]
    cursor: int

    def __post_init__(self) -> None:
        if self.path not in self.case.edges:
            raise ValueError("distinguished path must be one case edge")
        if self.cursor not in self.path:
            raise ValueError("cursor must be one end of the distinguished path")
        if not singleton_token(self.case, self.cursor):
            raise ValueError("comb cursor must be a singleton component")
        incident = [joining for joining in self.case.edges if self.cursor in joining]
        if set(incident) != {self.path}:
            raise ValueError("cursor must have exactly the path edge before observation")

    @property
    def tail(self) -> int:
        return self.path[1] if self.path[0] == self.cursor else self.path[0]

    def key(self) -> tuple[object, ...]:
        return case_key(self.case), self.path, self.cursor


def loop_successor(state: MarkedState, child: Case) -> MarkedState | None:
    """Return the unique fresh-singleton extension successor, if this is one."""
    candidates: dict[tuple[object, ...], MarkedState] = {}
    for phi, fresh, extras in alignments(state.case, child):
        if len(fresh) != 1:
            continue
        new_head = fresh[0]
        if not singleton_token(child, new_head):
            continue
        mapped_cursor = phi[state.cursor]
        mapped_tail = phi[state.tail]
        mapped_path = edge(mapped_cursor, mapped_tail)
        expected_extra = edge(mapped_cursor, new_head)
        if extras != {expected_extra}:
            continue
        if mapped_path not in child.edges:
            continue
        old_tokens = [
            token
            for token in child.tokens
            if token is not None and mapped_cursor in token
        ]
        if old_tokens != [(mapped_cursor, mapped_cursor)]:
            continue
        incident = {joining for joining in child.edges if mapped_cursor in joining}
        if incident != {mapped_path, expected_extra}:
            continue

        weakened_tokens = tuple(
            None if token == (mapped_cursor, mapped_cursor) else token
            for token in child.tokens
        )
        weakened_edges = {
            joining for joining in child.edges if mapped_cursor not in joining
        }
        new_path = edge(new_head, mapped_tail)
        weakened_edges.add(new_path)
        try:
            successor_case, remap = canonical_with_mapping(
                weakened_tokens, weakened_edges, False
            )
            successor = MarkedState(
                successor_case,
                edge(remap[new_head], remap[mapped_tail]),
                remap[new_head],
            )
        except (KeyError, ValueError):
            continue
        candidates[successor.key()] = successor
    if len(candidates) == 1:
        return next(iter(candidates.values()))
    if len(candidates) > 1:
        raise ValueError("observation has multiple fresh-singleton successors")
    return None


def exit_case(state: MarkedState, child: Case) -> Case:
    """Delete every possible image of the logical path edge.

    Canonical anonymous outcomes can have two parent embeddings. The physical
    controller knows which edge is the old logical path, but a uniform word
    must work for both embeddings. Keeping only the edge information common
    to all embeddings is exactly deletion of the union of possible path images.
    This may also forget the newly observed target edge, which is conservative.
    """
    images = {
        edge(phi[state.path[0]], phi[state.path[1]])
        for phi, _fresh, _extras in alignments(state.case, child)
        if edge(phi[state.path[0]], phi[state.path[1]]) in child.edges
    }
    if not images:
        raise ValueError("exit has no parent embedding for the logical path")
    weakened = canonical(
        Case(child.tokens, frozenset(set(child.edges) - images), False)
    )
    validate(weakened)
    return weakened


def crack(searcher: Path, case: Case, cap_millions: int) -> dict[str, object]:
    completed = subprocess.run(
        [
            str(searcher),
            format_tokens(case.tokens),
            format_edges(case.edges),
            str(cap_millions),
            "--best-first",
        ],
        text=True,
        capture_output=True,
        check=True,
    )
    return json.loads(completed.stdout)


def load_spine(case_id: str) -> Case:
    stored = {}
    for table in (
        "record_source_observation_cases.tsv",
        "record_source_second_observation_cases.tsv",
    ):
        stored.update(load_cases(ROOT / "data" / table))
    if case_id not in stored:
        raise KeyError(f"missing stored spine case {case_id}")
    row = stored[case_id]
    result = canonical(Case(row.tokens, row.edges, False))
    validate(result)
    return result


def build_spine(
    case_id: str,
    head: int,
    *,
    searcher: Path | None,
    cap_millions: int,
    escalate_millions: int,
    cache: dict[tuple[object, ...], dict[str, object]],
) -> dict[str, object]:
    base = load_spine(case_id)
    incident = [joining for joining in base.edges if head in joining]
    if len(incident) != 1:
        raise ValueError(f"{case_id}: entry head does not have one path edge")
    start = MarkedState(base, incident[0], head)

    states: dict[tuple[object, ...], tuple[str, MarkedState]] = {
        start.key(): ("S0", start)
    }
    order = [start.key()]
    transitions: list[list[object]] = []
    exits: dict[str, list[int]] = {}
    exit_cases: dict[tuple[str, int], Case] = {}
    problems: list[list[object]] = []

    index = 0
    while index < len(order):
        key = order[index]
        name, state = states[key]
        index += 1
        exits[name] = []
        for outcome, child_raw in enumerate(_expand_at(state.case, state.cursor)):
            child = canonical(child_raw)
            try:
                successor = loop_successor(state, child)
            except ValueError as error:
                problems.append([name, outcome, "ambiguous-loop", str(error)])
                continue
            if successor is not None:
                successor_key = successor.key()
                if successor_key not in states:
                    if len(states) >= MAX_STATES:
                        raise ValueError(f"{case_id}: state cap exceeded")
                    states[successor_key] = (f"S{len(states)}", successor)
                    order.append(successor_key)
                transitions.append([name, outcome, states[successor_key][0]])
                continue
            try:
                weakened = exit_case(state, child)
            except ValueError as error:
                problems.append([name, outcome, "ambiguous-exit", str(error)])
                continue
            exits[name].append(outcome)
            exit_cases[(name, outcome)] = weakened

    payload_states: dict[str, object] = {}
    for key in order:
        name, state = states[key]
        payload_states[name] = {
            "tokens": format_tokens(state.case.tokens),
            "edges": format_edges(state.case.edges),
            "path": format_edges({state.path}),
            "cursor": state.cursor,
        }

    witnesses: dict[str, object] = {}
    open_exits = list(problems)
    for (name, outcome), weakened in sorted(exit_cases.items()):
        if searcher is None:
            open_exits.append([name, outcome, "unsearched"])
            continue
        cache_key = case_key(weakened)
        started = time.monotonic()
        found = cache.get(cache_key)
        if found is None:
            found = crack(searcher, weakened, cap_millions)
            if found.get("status") != "pass" and escalate_millions > cap_millions:
                found = crack(searcher, weakened, escalate_millions)
            cache[cache_key] = found
        elapsed = round(time.monotonic() - started, 2)
        if found.get("status") != "pass":
            open_exits.append([name, outcome, str(found.get("status", "no-word"))])
            print(f"{case_id} {name}@{outcome}: OPEN ({elapsed}s)", flush=True)
            continue
        path = tuple(int(value) for value in found["path"])
        replay = verify_path(
            weakened.tokens,
            weakened.edges,
            path,
            singleton_weight=A,
            block_weight=B,
            end_credit=0,
            flip_cost=C,
        )
        before = sum(token is not None for token in weakened.tokens)
        after = sum(obj[0] == "t" for obj in replay.final_objects)
        contractions = before - after
        if replay.slack != int(found["slack"]) or replay.slack < 0:
            raise ValueError(f"{case_id} {name}@{outcome}: replay mismatch")
        if contractions < 1:
            raise ValueError(f"{case_id} {name}@{outcome}: no contraction")
        witnesses[f"{name}@{outcome}"] = {
            "path": list(path),
            "slack": replay.slack,
            "depth": len(path),
            "contractions": contractions,
        }
        print(
            f"{case_id} {name}@{outcome}: pass depth {len(path)} "
            f"slack {replay.slack} ({elapsed}s)",
            flush=True,
        )

    return {
        "head": head,
        "states": payload_states,
        "transitions": transitions,
        "exits": exits,
        "witnesses": witnesses,
        "open_exits": open_exits,
        "counts": {
            "states": len(payload_states),
            "transitions": len(transitions),
            "exits": len(exit_cases),
            "witnesses": len(witnesses),
        },
    }


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--searcher", type=Path)
    parser.add_argument("--classify-only", action="store_true")
    parser.add_argument("--cap-millions", type=int, default=20)
    parser.add_argument("--escalate-millions", type=int, default=120)
    parser.add_argument(
        "--output",
        type=Path,
        default=ROOT / "data" / "fresh_singleton_comb_certificates.json",
    )
    parser.add_argument("--only", nargs="*", choices=tuple(SPINES))
    args = parser.parse_args()
    if not args.classify_only and args.searcher is None:
        parser.error("--searcher is required unless --classify-only is set")
    if args.searcher is not None and not args.searcher.exists():
        parser.error(f"searcher does not exist: {args.searcher}")

    selected = args.only or list(SPINES)
    cache: dict[tuple[object, ...], dict[str, object]] = {}
    spines: dict[str, object] = {}
    for case_id in selected:
        spines[case_id] = build_spine(
            case_id,
            SPINES[case_id],
            searcher=None if args.classify_only else args.searcher,
            cap_millions=args.cap_millions,
            escalate_millions=args.escalate_millions,
            cache=cache,
        )
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(
            json.dumps(
                {
                    "schema": "fresh-singleton-comb-v1",
                    "weights": {"singleton": A, "block": B, "flip": C},
                    "spines": spines,
                },
                indent=2,
                sort_keys=True,
            )
            + "\n",
            encoding="utf-8",
        )
        counts = spines[case_id]["counts"]
        print(
            f"== {case_id}: {counts['states']} states, "
            f"{counts['transitions']} loops, {counts['exits']} exits, "
            f"{len(spines[case_id]['open_exits'])} open",
            flush=True,
        )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
