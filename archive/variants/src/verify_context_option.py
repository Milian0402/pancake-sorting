#!/usr/bin/env python3
"""Independently verify a clean, progress-return option for one control leaf.

The option begins at one fully refined leaf of the audited 18/11 tree. It may
use an atomic summary of the published macro, ordinary endpoint-aware flips,
observations, and endpoint anonymization. Whole-token forgetting is forbidden.
Every return state carries one common constant reserve and must expose fewer
tracked maximal runs than the root, or be a complete terminal configuration.

The published option summary is not trusted. This verifier expands it back into
primitive flips with the independent anonymous flip derivation, includes every
off-script branch, and checks the effective summary weight branch by branch.
"""

from __future__ import annotations

import argparse
import json
from collections import deque
from dataclasses import dataclass
from pathlib import Path

import verify_anonymized_reveal_game as anonymous
import verify_reveal_game as base
from anonymized_reveal_game import decode_endpoint_argument
from cyclic_cases import (
    ANON,
    Case,
    anonymize_endpoint,
    canonical,
    case_key,
    edge,
    parse_edges,
    parse_tokens,
)
from verify_published_certificate import (
    Case as PublishedCase,
    parse_certificate,
    read_certificate,
)


@dataclass(frozen=True)
class Row:
    state: str
    action: str
    target: str
    drop: int
    cost: int


def visible_runs(case: Case) -> int:
    return sum(token is not None for token in case.tokens)


def published_cut(state: str) -> int:
    if state.count("|") != 1:
        raise AssertionError("published nonfinal state lacks one cut")
    cut = len(state.split("|", 1)[0].split())
    if cut < 1:
        raise AssertionError("published cut has empty prefix")
    return cut


def _left(obj: str) -> str | None:
    return obj[0] if obj and obj[0].isupper() else None


def _right(obj: str) -> str | None:
    return obj[-1] if obj and obj[-1].isupper() else None


def translate_published_state(state: str) -> Case:
    """Independent published-object to anonymous-endpoint translation."""
    ids: dict[str, int] = {}
    next_id = 0
    tokens = []
    internal_pairs: set[tuple[str, str]] = set()

    def id_for(letter: str) -> int:
        nonlocal next_id
        if letter not in ids:
            ids[letter] = next_id
            next_id += 1
        return ids[letter]

    for obj in state.replace("|", " ").split():
        if obj == "_":
            tokens.append(None)
            continue
        if "*" in obj:
            raise AssertionError("induction marker is not a physical option")
        letters = [char for char in obj if char.isupper()]
        if "~" not in obj:
            if len(letters) != 1 or len(obj) != 1:
                raise AssertionError(f"unsupported object {obj}")
            value = id_for(letters[0])
            tokens.append((value, value))
            continue
        left_name, right_name = _left(obj), _right(obj)
        left = ANON if left_name is None else id_for(left_name)
        right = ANON if right_name is None else id_for(right_name)
        tokens.append((left, right))
        if left_name is not None and right_name is not None:
            internal_pairs.add(tuple(sorted((left_name, right_name))))

    edges = set()
    for letter, endpoint in ids.items():
        successor = chr(ord(letter) + 1)
        if successor not in ids:
            continue
        if tuple(sorted((letter, successor))) in internal_pairs:
            continue
        edges.add(edge(endpoint, ids[successor]))
    return canonical(Case(tuple(tokens), frozenset(edges), False))


def derive_published_option(
    published: PublishedCase,
    singleton: int,
    block: int,
    flip_cost: int,
    scale: int,
) -> dict[tuple, tuple[Case, int]]:
    """Expand the archived macro into conservative outer option outcomes.

    The summary action is charged for all F archived flips. If an adversarial
    branch exits after k flips, its effective drop is increased by the cost of
    the F-k unexecuted flips. Thus every summary edge has exactly the primitive
    path weight actually incurred on that branch.
    """
    total_flips = len(published.states) - 1
    flip_charge = flip_cost * scale
    accumulated_drop = 0
    summaries: dict[tuple, tuple[Case, int]] = {}

    def register(case: Case, effective_drop: int) -> None:
        key = case_key(case)
        previous = summaries.get(key)
        if previous is None or effective_drop < previous[1]:
            summaries[key] = (case, effective_drop)

    for step, (current_text, expected_text) in enumerate(
        zip(published.states, published.states[1:]), 1
    ):
        current = translate_published_state(current_text)
        expected = translate_published_state(expected_text)
        derived = anonymous.derive_flip(
            current,
            published_cut(current_text),
            singleton,
            block,
            scale,
        )
        if derived is None:
            raise AssertionError(
                f"{published.name}, flip {step}: scripted cut is a no-op"
            )
        expected_key = case_key(expected)
        if expected_key not in derived:
            raise AssertionError(
                f"{published.name}, flip {step}: scripted successor absent"
            )
        for key, (child, drop) in derived.items():
            if key == expected_key:
                continue
            register(
                child,
                accumulated_drop
                + drop
                + (total_flips - step) * flip_charge,
            )
        accumulated_drop += derived[expected_key][1]

    register(
        translate_published_state(published.states[-1]), accumulated_drop
    )
    return summaries


def _declared_by_key(
    state: str,
    action: str,
    declared: dict[str, tuple[int, int]],
    states: dict[str, Case],
) -> dict[tuple, tuple[str, int]]:
    result: dict[tuple, tuple[str, int]] = {}
    for target, (drop, _cost) in declared.items():
        key = case_key(states[target])
        if key in result:
            raise AssertionError(
                f"{state} {action}: duplicate canonical outcome {target}"
            )
        result[key] = (target, drop)
    return result


def _derive(
    case: Case,
    action: str,
    singleton: int,
    block: int,
    flip_cost: int,
    scale: int,
    published: PublishedCase,
):
    kind, argument_text = action.split(":", 1)
    argument = int(argument_text)
    if kind == "flip":
        return anonymous.derive_flip(case, argument, singleton, block, scale)
    if kind == "observe":
        return base.derive_observe(case, argument)
    if kind == "anonymize":
        token_index, side = decode_endpoint_argument(argument)
        child = anonymize_endpoint(case, token_index, side)
        return {case_key(child): (child, 0)}
    if kind == "option":
        root = translate_published_state(published.states[0])
        if argument != 0 or case_key(case) != case_key(root):
            raise AssertionError(
                "published option is only available at its exact root"
            )
        return derive_published_option(
            published, singleton, block, flip_cost, scale
        )
    if kind == "forget":
        raise AssertionError(
            "whole-token forgetting is forbidden in a progress option"
        )
    raise AssertionError(f"unknown option action {action}")


def verify(
    path: Path,
    *,
    singleton: int,
    block: int,
    flip_cost: int,
    scale: int,
    credit_cap: int,
    reserve: int,
    published: PublishedCase,
) -> dict[str, object]:
    if min(singleton, block, flip_cost) <= 0 or scale < 2:
        raise AssertionError("invalid weights")
    if block > 2 * singleton:
        raise AssertionError("block envelope violated")
    if reserve < 0 or reserve > credit_cap:
        raise AssertionError("invalid option reserve")

    required_root = translate_published_state(published.states[0])
    states: dict[str, Case] = {}
    credits: dict[str, int] = {}
    selected: dict[str, str] = {}
    rows: list[Row] = []
    returns: set[str] = set()
    canonical_names: dict[tuple, str] = {}

    with path.open(encoding="utf-8") as handle:
        header = handle.readline().rstrip("\n").split("\t")
        expected = [
            "state",
            "tokens",
            "edges",
            "marker",
            "credit",
            "action",
            "outcome_index",
            "target",
            "drop",
            "cost",
            "tag",
        ]
        if header != expected:
            raise AssertionError(f"unexpected header {header}")
        for line_number, line in enumerate(handle, 2):
            columns = dict(zip(header, line.rstrip("\n").split("\t")))
            case = canonical(
                Case(
                    parse_tokens(columns["tokens"]),
                    parse_edges(columns["edges"]),
                    columns["marker"] == "cycle",
                )
            )
            name = columns["state"]
            key = case_key(case)
            previous_name = canonical_names.get(key)
            if previous_name is not None and previous_name != name:
                raise AssertionError(
                    f"line {line_number}: duplicate canonical states "
                    f"{previous_name} and {name}"
                )
            canonical_names[key] = name
            credit = int(columns["credit"])
            if credit < 0 or credit > credit_cap:
                raise AssertionError(f"line {line_number}: credit out of range")
            if name in states:
                if states[name] != case or credits[name] != credit:
                    raise AssertionError(f"line {line_number}: state redefined")
            else:
                states[name] = case
                credits[name] = credit

            action = columns["action"]
            if action == "return":
                if columns["target"] != "-" or int(columns["drop"]) or int(
                    columns["cost"]
                ):
                    raise AssertionError(f"line {line_number}: malformed return")
                returns.add(name)
                continue
            previous = selected.setdefault(name, action)
            if previous != action:
                raise AssertionError(f"line {line_number}: two selected actions")
            rows.append(
                Row(
                    name,
                    action,
                    columns["target"],
                    int(columns["drop"]),
                    int(columns["cost"]),
                )
            )

    root_key = case_key(required_root)
    if root_key not in canonical_names:
        raise AssertionError("required option root is missing")
    root_name = canonical_names[root_key]
    if credits[root_name] > reserve:
        raise AssertionError(
            "option root needs more than the reusable reserve"
        )
    root_runs = visible_runs(states[root_name])

    for name in returns:
        if name in selected:
            raise AssertionError(f"return state {name} also has an action")
        if credits[name] != reserve:
            raise AssertionError(f"return state {name} has the wrong reserve")
        if not (
            visible_runs(states[name]) < root_runs
            or base.is_sink_case(states[name])
        ):
            raise AssertionError(
                f"return state {name} has no certified run-count progress"
            )

    outcome_map: dict[tuple[str, str], dict[str, tuple[int, int]]] = {}
    flip_charge = flip_cost * scale
    option_charge = (len(published.states) - 1) * flip_charge
    for row in rows:
        if row.target not in states:
            raise AssertionError(f"unknown target {row.target}")
        if row.action.startswith("flip:"):
            expected_cost = flip_charge
        elif row.action.startswith("option:"):
            expected_cost = option_charge
        else:
            expected_cost = 0
        if row.cost != expected_cost:
            raise AssertionError(
                f"{row.state} {row.action}: cost {row.cost}, "
                f"expected {expected_cost}"
            )
        slot = outcome_map.setdefault((row.state, row.action), {})
        if row.target in slot:
            raise AssertionError(f"duplicate target row for {row.state}")
        slot[row.target] = (row.drop, row.cost)
        if (
            row.drop
            - row.cost
            + credits[row.state]
            - credits[row.target]
            < 0
        ):
            raise AssertionError(
                f"credit inequality fails on {row.state} -> {row.target}"
            )

    checked_actions = 0
    for name, case in states.items():
        if name in returns:
            continue
        action = selected.get(name)
        if action is None:
            raise AssertionError(f"open state {name} has no action")
        derived = _derive(
            case,
            action,
            singleton,
            block,
            flip_cost,
            scale,
            published,
        )
        if derived is None:
            raise AssertionError(f"{name} selects a symbolic no-op")
        declared = _declared_by_key(
            name,
            action,
            outcome_map[(name, action)],
            states,
        )
        if set(derived) != set(declared):
            missing = set(derived) - set(declared)
            extra = set(declared) - set(derived)
            raise AssertionError(
                f"{name} {action}: outcome mismatch, "
                f"missing={len(missing)}, extra={len(extra)}"
            )
        for key, (_child, drop) in derived.items():
            _target, declared_drop = declared[key]
            if drop != declared_drop:
                raise AssertionError(f"{name} {action}: drop mismatch")
        checked_actions += 1

    zero_adjacency: dict[str, list[str]] = {}
    indegree = {name: 0 for name in states}
    for row in rows:
        if row.action.startswith(("flip:", "option:")):
            continue
        zero_adjacency.setdefault(row.state, []).append(row.target)
        indegree[row.target] += 1
    queue = deque(name for name, degree in indegree.items() if degree == 0)
    removed = 0
    while queue:
        name = queue.popleft()
        removed += 1
        for target in zero_adjacency.get(name, []):
            indegree[target] -= 1
            if indegree[target] == 0:
                queue.append(target)
    if removed != len(states):
        raise AssertionError("selected option contains a zero-flip cycle")

    reachable: set[str] = set()
    queue = deque([root_name])
    while queue:
        name = queue.popleft()
        if name in reachable:
            continue
        reachable.add(name)
        if name in returns:
            continue
        action = selected[name]
        for target in outcome_map[(name, action)]:
            queue.append(target)
    if reachable != set(states):
        raise AssertionError(
            f"certificate contains {len(set(states) - reachable)} "
            "unreachable states"
        )

    return {
        "context_option_verified": True,
        "states": len(states),
        "actions": checked_actions,
        "returns": len(returns),
        "root": root_name,
        "root_credit": credits[root_name],
        "reserve": reserve,
        "root_visible_runs": root_runs,
        "zero_flip_acyclic": True,
        "published_option_replayed": any(
            action.startswith("option:") for action in selected.values()
        ),
    }


def read_published_case(path: Path, name: str) -> PublishedCase:
    cases = parse_certificate(read_certificate(path).decode("ascii"))
    matches = [case for case in cases if case.name == name]
    if len(matches) != 1:
        raise ValueError(f"published leaf {name!r} not found uniquely")
    return matches[0]


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("certificate", type=Path)
    parser.add_argument("--published-certificate", type=Path, required=True)
    parser.add_argument("--leaf", required=True)
    parser.add_argument("--singleton", type=int, required=True)
    parser.add_argument("--block", type=int, required=True)
    parser.add_argument("--flip-cost", type=int, required=True)
    parser.add_argument("--scale", type=int, default=64)
    parser.add_argument("--credit-cap", type=int, default=1_000_000)
    parser.add_argument("--reserve", type=int, required=True)
    args = parser.parse_args()
    published = read_published_case(args.published_certificate, args.leaf)
    report = verify(
        args.certificate,
        singleton=args.singleton,
        block=args.block,
        flip_cost=args.flip_cost,
        scale=args.scale,
        credit_cap=args.credit_cap,
        reserve=args.reserve,
        published=published,
    )
    print(json.dumps(report, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())