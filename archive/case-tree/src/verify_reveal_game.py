#!/usr/bin/env python3
"""Independently verify a reveal-game certificate.

This verifier shares only the case language (``cyclic_cases``) with the
generator. Every flip outcome set is re-derived here by a flat enumeration of
junction events and reveal events, written independently of the generator's
recursive construction; observation outcomes are re-derived from the expansion
disjunction of ``cyclic_cases``, whose own coverage checker is separate.

Checks, in order:

1.  File shape: every state row parses to a unique canonical case; one action
    per state; per-row cost matches the selected accounting mode
    (``flip_cost * scale`` for flips, and zero for clean zero-flip actions).
2.  Roots: both root cases appear among the states.
3.  Closure: every outcome target is itself a certificate state.
4.  Sinks: exactly the single-token gapless states; they carry the terminal
    credit and no action.
5.  Outcome exactness: for every chosen action the certificate's outcome set
    equals the independently derived one, target by target, drop by drop.
6.  Credits: nonnegative, bounded, and for every outcome edge
    ``drop - cost + credit[source] - credit[target] >= 0``.

Together with the envelope (block weight at most twice singleton weight) and
the terminal rotation these imply ``f(n) <= (A/c) n + O(1)``. In clean mode,
the verifier separately rejects cycles in the credit-constant zero-flip
subgraph; strict credit decreases cannot continue forever. Historical
micro-cost certificates instead charge eight units for zero-flip actions.
Every inequality then telescopes along every concrete play. See GAME_PROOF.md.
"""

from __future__ import annotations

import argparse
import json
import sys
from dataclasses import dataclass
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

from cyclic_cases import (
    Case,
    canonical,
    case_key,
    free_endpoints,
    graph_components,
    token_ids,
    roots,
    _expand_at,
)


@dataclass(frozen=True)
class Row:
    state: str
    action: str
    target: str
    drop: int
    cost: int


def parse_tokens(text: str):
    return tuple(
        None if item == "g" else tuple(map(int, item.split(",")))
        for item in text.split(";")
    )


def parse_edges(text: str) -> frozenset:
    if not text:
        return frozenset()
    out = []
    for item in text.split(","):
        a, b = map(int, item.split("-"))
        out.append((min(a, b), max(a, b)))
    return frozenset(out)


def is_sink_case(case: Case) -> bool:
    tokens = [token for token in case.tokens if token is not None]
    return len(tokens) == 1 and len(tokens) == len(case.tokens)


def capacities(case: Case) -> dict[int, int]:
    room: dict[int, int] = {}
    for token in case.tokens:
        if token is None:
            continue
        a, b = token
        if a == b:
            room[a] = 2
        else:
            room[a] = 1
            room[b] = 1
    for a, b in case.edges:
        room[a] -= 1
        room[b] -= 1
    return room


def merge_drop(left: tuple, right: tuple, singleton: int, block: int, scale: int) -> int:
    left_single = left[0] == left[1]
    right_single = right[0] == right[1]
    if left_single and right_single:
        return (2 * singleton - block) * scale
    if left_single or right_single:
        return singleton * scale
    return block * scale


def derive_flip(case: Case, cut: int, singleton: int, block: int, scale: int):
    """Independent enumeration of flip outcomes: junction events crossed with
    reveal events. Returns None for a symbolic no-op, else a dict mapping the
    successor case key to (case, drop)."""
    objects = list(case.tokens)
    top = objects[0]
    prefix = [None if obj is None else (obj[1], obj[0]) for obj in reversed(objects[:cut])]
    suffix = objects[cut:]
    if prefix + suffix == objects:
        return None

    down_face = top[0]
    room = capacities(case)
    used = token_ids(case.tokens)
    fresh_base = max(used) + 1

    junction_events: list[tuple[str, list, frozenset, int]] = []
    landing = prefix[-1]
    body = prefix[:-1]

    def token_meet(target, rest: list, forced_tag: str) -> None:
        """Events for the landing endpoint meeting ``target`` directly, which
        happens immediately below the cut or through an empty gap."""
        meet = target[0]
        key = (min(down_face, meet), max(down_face, meet))
        merged = (landing[0], target[1])
        merged_tokens = body + [merged] + rest
        merge_delta = merge_drop(landing, target, singleton, block, scale)
        if key in case.edges:
            junction_events.append(
                (forced_tag, merged_tokens, case.edges - {key}, merge_delta)
            )
            return
        if room[down_face] > 0 and room[meet] > 0:
            components, cycles = graph_components(case, key)
            if cycles == 0:
                junction_events.append(
                    (forced_tag, merged_tokens, case.edges, merge_delta)
                )
            elif cycles == 1 and len(components) == 1:
                junction_events.append(
                    ("close", merged_tokens, case.edges, merge_delta)
                )

    if not suffix:
        junction_events.append(("none", body + [landing], case.edges, 0))
    elif suffix[0] is None:
        junction_events.append(("noext", body + [landing] + suffix, case.edges, 0))
        if room[down_face] > 0:
            single = (fresh_base, fresh_base)
            junction_events.append(
                (
                    "extS",
                    body + [(landing[0], single[1])] + suffix,
                    case.edges,
                    merge_drop(landing, single, singleton, block, scale),
                )
            )
            pair = (fresh_base, fresh_base + 1)
            junction_events.append(
                (
                    "extB",
                    body + [(landing[0], pair[1])] + suffix,
                    case.edges,
                    merge_drop(landing, pair, singleton, block, scale),
                )
            )
        # The gap may be empty, in which case the junction reaches the token
        # after it and the empty gap dissolves.
        if len(suffix) >= 2:
            if suffix[1] is None:
                raise AssertionError("adjacent gaps cannot occur")
            token_meet(suffix[1], list(suffix[2:]), "through")
    else:
        below = suffix[0]
        key = (min(down_face, below[0]), max(down_face, below[0]))
        if key not in case.edges:
            junction_events.append(("nomerge", body + [landing] + suffix, case.edges, 0))
        token_meet(below, list(suffix[1:]), "merge")

    derived: dict[tuple, tuple[Case, int]] = {}

    def register(raw_tokens: list, edges: frozenset, drop: int, closed: bool) -> None:
        if closed:
            kept = tuple(token for token in raw_tokens if token is not None)
            result = canonical(Case(kept, edges, True))
        else:
            keep = {
                item
                for token in raw_tokens
                if token is not None
                for item in token
            }
            trimmed = frozenset(
                pair for pair in edges if pair[0] in keep and pair[1] in keep
            )
            result = canonical(Case(tuple(raw_tokens), trimmed, False))
        key = case_key(result)
        existing = derived.get(key)
        if existing is None or drop < existing[1]:
            derived[key] = (result, drop)

    for kind, tokens, edges, drop in junction_events:
        closed = kind == "close" or case.cycle
        if not tokens:
            raise AssertionError("flip produced an empty object list")
        if tokens[0] is not None or closed:
            register(tokens, edges, drop, closed)
            continue
        # Exactly one leading gap is possible; branch its reveal.
        rest = list(tokens[1:])
        if not rest or rest[0] is None:
            raise AssertionError("adjacent leading gaps cannot occur")
        register(rest, edges, drop, False)
        reveal_base = fresh_base + 2
        register([(reveal_base, reveal_base), None] + rest, edges, drop, False)
        register([(reveal_base, reveal_base + 1), None] + rest, edges, drop, False)

    return derived


def derive_observe(case: Case, endpoint: int):
    children = _expand_at(case, endpoint)
    return {case_key(child): (child, 0) for child in children}


def derive_forget(case: Case, index: int):
    tokens = list(case.tokens)
    dropped = tokens[index]
    if index <= 0 or dropped is None:
        raise AssertionError("forget must name a non-top token")
    tokens[index] = None
    gone = {dropped[0], dropped[1]}
    edges = frozenset(
        pair for pair in case.edges if pair[0] not in gone and pair[1] not in gone
    )
    child = canonical(Case(tuple(tokens), edges, False))
    return {case_key(child): (child, 0)}


def canonical_declared_outcomes(
    state: str,
    action: str,
    declared: dict[str, tuple[int, int]],
    states: dict[str, Case],
) -> dict[tuple, tuple[str, int]]:
    """Index declared targets without hiding canonical duplicates."""
    by_key: dict[tuple, tuple[str, int]] = {}
    for target, (drop, _cost) in declared.items():
        key = case_key(states[target])
        previous = by_key.get(key)
        if previous is not None:
            raise AssertionError(
                f"{state} {action}: targets {previous[0]} and {target} "
                "name the same canonical outcome"
            )
        by_key[key] = (target, drop)
    return by_key


def verify(path: Path, singleton: int, block: int, flip_cost: int, scale: int,
           credit_cap: int, clean: bool = False) -> dict:
    if block > 2 * singleton:
        raise AssertionError("envelope violated: block weight above twice singleton")
    if min(singleton, block, flip_cost) <= 0 or scale < 2:
        raise AssertionError("weights must be positive with scale at least two")

    states: dict[str, Case] = {}
    credits: dict[str, int] = {}
    actions: dict[str, str] = {}
    rows: list[Row] = []
    terminal_rows: set[str] = set()
    canonical_state_names: dict[tuple, str] = {}

    with path.open() as handle:
        header = handle.readline().rstrip("\n").split("\t")
        expected = [
            "state", "tokens", "edges", "marker", "credit", "action",
            "outcome_index", "target", "drop", "cost", "tag",
        ]
        if header != expected:
            raise AssertionError(f"unexpected header {header}")
        for number, line in enumerate(handle, 2):
            row = dict(zip(header, line.rstrip("\n").split("\t")))
            case = canonical(
                Case(
                    parse_tokens(row["tokens"]),
                    parse_edges(row["edges"]),
                    row["marker"] == "cycle",
                )
            )
            name = row["state"]
            key = case_key(case)
            canonical_name = canonical_state_names.get(key)
            if canonical_name is not None and canonical_name != name:
                raise AssertionError(
                    f"line {number}: states {canonical_name} and {name} "
                    "name the same canonical case"
                )
            canonical_state_names[key] = name
            if name in states:
                if case_key(states[name]) != case_key(case):
                    raise AssertionError(f"line {number}: state {name} redefined")
                if credits[name] != int(row["credit"]):
                    raise AssertionError(f"line {number}: credit of {name} varies")
            else:
                states[name] = case
                credit = int(row["credit"])
                if credit < 0 or credit > credit_cap:
                    raise AssertionError(f"line {number}: credit out of range")
                credits[name] = credit
            if row["action"] == "terminal":
                terminal_rows.add(name)
                continue
            previous = actions.setdefault(name, row["action"])
            if previous != row["action"]:
                raise AssertionError(f"line {number}: {name} chooses two actions")
            rows.append(
                Row(name, row["action"], row["target"], int(row["drop"]), int(row["cost"]))
            )

    key_to_name = canonical_state_names
    for root in roots():
        if case_key(root) not in key_to_name:
            raise AssertionError("a root case is missing from the certificate")

    flip_charge = flip_cost * scale
    outcome_map: dict[tuple[str, str], dict[str, tuple[int, int]]] = {}
    for row in rows:
        if row.target not in states:
            raise AssertionError(f"outcome target {row.target} is not a state")
        expected_cost = flip_charge if row.action.startswith("flip:") else (0 if clean else 8)
        if row.cost != expected_cost:
            raise AssertionError(f"{row.state} {row.action}: cost {row.cost} wrong")
        slot = outcome_map.setdefault((row.state, row.action), {})
        if row.target in slot:
            raise AssertionError(f"{row.state} {row.action}: duplicate target row")
        slot[row.target] = (row.drop, row.cost)
        weight = row.drop - row.cost
        if weight + credits[row.state] - credits[row.target] < 0:
            raise AssertionError(
                f"credit inequality fails: {row.state} -{row.action}-> {row.target}"
            )

    if clean:
        # Clean accounting prices flips alone; termination of zero-flip
        # play needs its own certificate: the zero-flip subgraph
        # restricted to credit-constant transitions must be acyclic
        # (credit-decreasing stalls cannot cycle, credits are bounded).
        stall_edges: dict[str, list[str]] = {}
        indegree: dict[str, int] = {}
        for row in rows:
            if row.action.startswith("flip:"):
                continue
            if credits[row.state] != credits[row.target]:
                continue
            stall_edges.setdefault(row.state, []).append(row.target)
            indegree[row.target] = indegree.get(row.target, 0) + 1
            indegree.setdefault(row.state, indegree.get(row.state, 0))
        queue = [n for n, d in indegree.items() if d == 0]
        removed = 0
        while queue:
            node = queue.pop()
            removed += 1
            for target in stall_edges.get(node, []):
                indegree[target] -= 1
                if indegree[target] == 0:
                    queue.append(target)
        if removed != len(indegree):
            raise AssertionError(
                "zero-flip stalling cycle: the credit-constant stall "
                "subgraph is not acyclic")

    checked_sinks = 0
    checked_actions = 0
    for name, case in states.items():
        if is_sink_case(case):
            if name in actions:
                raise AssertionError(f"sink {name} has an action")
            if name not in terminal_rows:
                raise AssertionError(f"sink {name} lacks its terminal row")
            if credits[name] < 4 * flip_charge:
                raise AssertionError(f"sink {name} credit below the rotation bound")
            checked_sinks += 1
            continue
        if name not in actions:
            raise AssertionError(f"open state {name} has no action")
        label = actions[name]
        kind, argument_text = label.split(":")
        argument = int(argument_text)
        if kind == "flip":
            derived = derive_flip(case, argument, singleton, block, scale)
            if derived is None:
                raise AssertionError(f"{name}: chosen flip is a symbolic no-op")
        elif kind == "observe":
            if case.cycle:
                raise AssertionError(f"{name}: observing inside a cycle state")
            if argument not in free_endpoints(case):
                raise AssertionError(f"{name}: observed endpoint is not free")
            derived = derive_observe(case, argument)
        elif kind == "forget":
            derived = derive_forget(case, argument)
        else:
            raise AssertionError(f"{name}: unknown action kind {kind}")

        declared = outcome_map.get((name, label))
        if declared is None:
            raise AssertionError(f"{name}: no outcome rows for its action")
        declared_by_key = canonical_declared_outcomes(
            name, label, declared, states
        )
        if set(declared_by_key) != set(derived):
            raise AssertionError(
                f"{name} {label}: declared outcomes do not match the derived set"
            )
        for key, (target, drop) in declared_by_key.items():
            if drop != derived[key][1]:
                raise AssertionError(
                    f"{name} {label} -> {target}: declared drop {drop}, "
                    f"derived {derived[key][1]}"
                )
        checked_actions += 1

    return {
        "states": len(states),
        "sinks": checked_sinks,
        "actions_verified": checked_actions,
        "outcome_rows": len(rows),
        "max_credit": max(credits.values(), default=0),
        "ratio": f"{singleton}/{flip_cost}",
    }


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("certificate")
    parser.add_argument("--singleton", type=int, required=True)
    parser.add_argument("--block", type=int, required=True)
    parser.add_argument("--flip-cost", type=int, required=True)
    parser.add_argument("--scale", type=int, default=64)
    parser.add_argument("--credit-cap", type=int, default=1_000_000)
    parser.add_argument("--clean", action="store_true")
    args = parser.parse_args()
    summary = verify(
        Path(args.certificate),
        args.singleton,
        args.block,
        args.flip_cost,
        args.scale,
        args.credit_cap,
        clean=args.clean,
    )
    print(json.dumps(summary, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
