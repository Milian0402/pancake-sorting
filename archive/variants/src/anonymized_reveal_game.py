#!/usr/bin/env python3
"""Reference reveal-game search with endpoint anonymization.

This is the parity-then-perturb language upgrade identified by the archived
18/11 certificate analysis. It keeps the established reveal-game solver and
adds one sound zero-flip action: forget one labelled end of a block while
retaining the block itself. Anonymous ends are independent unknown values.

The implementation is intentionally layered over ``reveal_game`` so the
existing search stays unchanged. Running this module installs the anonymous
transition semantics and then delegates to the ordinary CLI. The compiled
``reveal_core`` does not understand this language yet; this module is the
reference specification for that later port.
"""

from __future__ import annotations

from typing import Iterable, Optional

import reveal_game as rg
from cyclic_cases import (
    ANON,
    Case,
    Edge,
    Token,
    analyze,
    anonymize_endpoint,
    canonical,
    case_key,
    edge,
    graph_components,
    is_singleton_token,
    token_ids,
    validate,
)


def encode_endpoint_argument(token_index: int, side: int) -> int:
    if token_index < 0 or side not in (0, 1):
        raise ValueError("invalid endpoint action")
    return 2 * token_index + side


def decode_endpoint_argument(argument: int) -> tuple[int, int]:
    if argument < 0:
        raise ValueError("invalid endpoint action")
    return divmod(argument, 2)


def is_singleton(token: Token) -> bool:
    return is_singleton_token(token)


def collapse_pair(
    left: tuple[int, int], right: tuple[int, int], weights: rg.Weights
) -> tuple[tuple[int, int], int]:
    drop = weights.merge_drop(is_singleton_token(left), is_singleton_token(right))
    return (left[0], right[1]), drop


def endpoint_capacity(
    case_tokens: Iterable[Token], edges: frozenset[Edge]
) -> dict[int, int]:
    capacity: dict[int, int] = {}
    for token in case_tokens:
        if token is None:
            continue
        a, b = token
        if is_singleton_token(token):
            capacity[a] = 2
            continue
        if a != ANON:
            capacity[a] = 1
        if b != ANON:
            capacity[b] = 1
    for a, b in edges:
        capacity[a] -= 1
        capacity[b] -= 1
    return capacity


def _has_room(endpoint: int, capacity: dict[int, int]) -> bool:
    return endpoint == ANON or capacity.get(endpoint, 0) > 0


def _joining_edge(left: int, right: int) -> Optional[Edge]:
    if left == ANON or right == ANON:
        return None
    return edge(left, right)


def spanning_closure(
    case_tokens: list[Token], edges: frozenset[Edge], new_edge: Edge
) -> Optional[bool]:
    """Classify a named edge addition without treating hidden ends as covered."""
    probe = Case(tuple(case_tokens), edges, False)
    try:
        validate(probe)
    except ValueError:
        return False
    components, cycles = graph_components(probe, new_edge)
    if cycles == 0:
        return None
    if any(token is not None and ANON in token for token in case_tokens):
        return False
    if cycles == 1 and len(components) == 1:
        return True
    return False


def merged_closure(
    merged_tokens: list[Token], edges: frozenset[Edge]
) -> Optional[bool]:
    """Classify the graph after an unknown junction is absorbed internally."""
    compact = tuple(token for token in merged_tokens if token is not None)
    probe = Case(compact, edges, False)
    try:
        token_of, capacity, used, _ = analyze(probe)
    except ValueError:
        return False
    if any(used[node] > capacity[node] for node in token_of):
        return False
    components, cycles = graph_components(probe)
    if cycles == 0:
        return None
    if (
        cycles == 1
        and len(components) == 1
        and not any(ANON in token for token in compact)
    ):
        return True
    return False


def flip_action(case: Case, cut: int, weights: rg.Weights) -> Optional[rg.Action]:
    """Prefix flip with adversarial junction branches for anonymous ends."""
    objects = list(case.tokens)
    count = len(objects)
    if cut < 1 or cut > count:
        raise ValueError("cut outside the object list")
    top = objects[0]
    assert top is not None

    reversed_prefix: list[Token] = [
        None if item is None else (item[1], item[0])
        for item in reversed(objects[:cut])
    ]
    suffix = objects[cut:]
    if reversed_prefix + suffix == objects and not any(
        item is not None and ANON in item for item in objects[:cut]
    ):
        return None

    landing = (top[1], top[0])
    landing_low = landing[1]
    below = suffix[0] if suffix else None
    prefix_head = reversed_prefix[:-1]
    capacity = endpoint_capacity(case.tokens, case.edges)

    branches: list[
        tuple[list[Token], frozenset[Edge], int, str, bool]
    ] = []

    def junction_with_token(
        target: tuple[int, int], kept_suffix: list[Token], tag: str
    ) -> None:
        meet = target[0]
        joining = _joining_edge(landing_low, meet)
        merged, drop = collapse_pair(landing, target, weights)
        merged_tokens = prefix_head + [merged, *kept_suffix]
        if joining is not None and joining in case.edges:
            branches.append(
                (merged_tokens, case.edges - {joining}, drop, tag, False)
            )
            return
        if not (_has_room(landing_low, capacity) and _has_room(meet, capacity)):
            return
        if joining is None:
            # The anonymous junction becomes internal to the merged block. It
            # can close the named cycle once both anonymous meeting ends have
            # disappeared; otherwise it remains an ordinary unknown merge.
            closure = merged_closure(merged_tokens, case.edges)
            if closure is True:
                branches.append((merged_tokens, case.edges, drop, tag + "c", True))
            elif closure is None:
                branches.append((merged_tokens, case.edges, drop, tag, False))
            return
        closure = spanning_closure(objects, case.edges, joining)
        if closure is True:
            branches.append((merged_tokens, case.edges, drop, tag + "c", True))
        elif closure is None:
            branches.append((merged_tokens, case.edges, drop, tag, False))

    if not suffix:
        branches.append((reversed_prefix, case.edges, 0, "w", False))
    elif below is None:
        branches.append((reversed_prefix + suffix, case.edges, 0, "n", False))
        if _has_room(landing_low, capacity):
            single, pair = rg.fresh_ids(case, 2)
            for shape, label in (
                ((single, single), "xs"),
                ((single, pair), "xb"),
            ):
                merged, drop = collapse_pair(landing, shape, weights)
                branches.append(
                    (
                        prefix_head + [merged, None, *suffix[1:]],
                        case.edges,
                        drop,
                        label,
                        False,
                    )
                )
        if len(suffix) >= 2:
            after_gap = suffix[1]
            assert after_gap is not None, "adjacent gaps cannot occur"
            junction_with_token(after_gap, list(suffix[2:]), "e")
    else:
        joining = _joining_edge(landing_low, below[0])
        if joining is None or joining not in case.edges:
            branches.append((reversed_prefix + suffix, case.edges, 0, "n", False))
        junction_with_token(below, list(suffix[1:]), "m")

    outcomes: list[rg.Outcome] = []
    for tokens, edges, drop, tag, closed in branches:
        if case.cycle or closed:
            outcomes.append(rg._finish_cycle(tokens, edges, drop, tag))
        else:
            outcomes.extend(
                rg._resolve_reveals(
                    tokens,
                    edges,
                    weights,
                    drop,
                    tag,
                    max(token_ids(case.tokens), default=-1) + 3,
                )
            )
    return rg._dedupe_action(
        "flip", cut, 1, weights.flip_charge(), outcomes
    )


def anonymize_action(
    case: Case, token_index: int, side: int, weights: rg.Weights
) -> rg.Action:
    child = anonymize_endpoint(case, token_index, side)
    argument = encode_endpoint_argument(token_index, side)
    outcome = rg.Outcome(child, 0, "a")
    return rg._dedupe_action(
        "anonymize", argument, 0, weights.micro_charge(), [outcome]
    )


def enumerate_actions(
    case: Case, weights: rg.Weights, token_cap: int
) -> list[rg.Action]:
    if rg.is_sink(case):
        return []
    count = rg.token_count(case)
    actions: list[rg.Action] = []
    if count > token_cap:
        for index, token in enumerate(case.tokens):
            if index > 0 and token is not None:
                actions.append(rg.forget_action(case, index, weights))
        return actions
    if not case.cycle:
        for endpoint in rg.free_endpoints(case):
            action = rg.observe_action(case, endpoint, weights)
            if action.outcomes:
                actions.append(action)
        for index, token in enumerate(case.tokens):
            if index > 0 and token is not None:
                actions.append(rg.forget_action(case, index, weights))
            if token is None or is_singleton_token(token):
                continue
            for side, endpoint in enumerate(token):
                if endpoint != ANON:
                    actions.append(anonymize_action(case, index, side, weights))
    for cut in range(1, len(case.tokens) + 1):
        action = flip_action(case, cut, weights)
        if action is not None and action.outcomes:
            actions.append(action)
    return actions


def install() -> None:
    """Install the anonymous reference semantics into ``reveal_game``."""
    rg.is_singleton = is_singleton
    rg.collapse_pair = collapse_pair
    rg.endpoint_capacity = endpoint_capacity
    rg.spanning_closure = spanning_closure
    rg.flip_action = flip_action
    rg.enumerate_actions = enumerate_actions


def main() -> int:
    install()
    return rg.main()


if __name__ == "__main__":
    raise SystemExit(main())
