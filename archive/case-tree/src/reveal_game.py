#!/usr/bin/env python3
"""Generate and solve the reveal game of GAME_PROOF.md.

States are the canonical cyclic cases of ``cyclic_cases``. Actions are single
prefix flips at object boundaries, endpoint observations (the existing
expansion disjunction), and forced forgets above the token cap. Flip outcomes
resolve exactly one new junction and then the reveal cascade at the top, so
that strong matching is preserved on every branch: fresh tokens always denote
maximal runs and every surviving object boundary is non-extending.

The solver computes minimal feasible credits by energy-game lifting:

    mu(state) = min over actions, max over outcomes of (mu(target) - weight),

clamped below at zero, with the single-token cycle state fixed at the terminal
correction credit ``4c``. A state whose measure exceeds the credit cap is
infeasible at these caps. If both roots stay finite, the reachable policy
closure is a certificate for ``f(n) <= (A/c) n + O(1)``.

This module is the searcher side. ``verify_reveal_game.py`` re-derives every
outcome set independently and must not share transition code with this file.
"""

from __future__ import annotations

import argparse
import json
from collections import defaultdict, deque
from dataclasses import dataclass
from pathlib import Path
from typing import Iterable, Optional

from cyclic_cases import (
    Case,
    Edge,
    Token,
    canonical,
    case_key,
    edge,
    format_edges,
    format_tokens,
    free_endpoints,
    graph_components,
    is_terminal,
    roots,
    token_ids,
    validate,
    _expand_at,
)


@dataclass(frozen=True)
class Weights:
    """Raw potential weights plus the internal micro-unit scale.

    All drops, costs, and credits are integers in micro-units: one flip costs
    ``flip_cost * scale`` and every observation or forget costs one micro-unit.
    Micro-costs only subtract from the potential pool, so a feasible game still
    proves the raw ratio, and they make every zero-flip cycle strictly
    negative, which is what forces concrete plays to terminate."""

    singleton: int
    block: int
    flip_cost: int
    scale: int = 64

    def validate(self) -> None:
        if self.singleton <= 0 or self.block <= 0 or self.flip_cost <= 0:
            raise ValueError("weights must be positive")
        if self.block > 2 * self.singleton:
            raise ValueError("envelope needs block weight <= 2 * singleton weight")
        if self.scale < 2:
            raise ValueError("scale must leave room under the micro-cost")

    def merge_drop(self, left_singleton: bool, right_singleton: bool) -> int:
        if left_singleton and right_singleton:
            return (2 * self.singleton - self.block) * self.scale
        if left_singleton or right_singleton:
            return self.singleton * self.scale
        return self.block * self.scale

    def flip_charge(self) -> int:
        return self.flip_cost * self.scale

    def micro_charge(self) -> int:
        return 8

    def terminal_credit(self) -> int:
        return 4 * self.flip_charge()


@dataclass(frozen=True)
class Outcome:
    """One adversarial branch of an action: successor case and its drop."""

    case: Case
    drop: int
    tag: str


@dataclass(frozen=True)
class Action:
    kind: str  # "flip" | "observe" | "forget"
    argument: int
    flips: int
    cost: int
    outcomes: tuple[Outcome, ...]

    def label(self) -> str:
        return f"{self.kind}:{self.argument}"


def fresh_ids(case: Case, count: int) -> list[int]:
    used = token_ids(case.tokens)
    start = max(used) + 1 if used else 0
    return [start + offset for offset in range(count)]


def is_singleton(token: Token) -> bool:
    assert token is not None
    return token[0] == token[1]


def collapse_pair(
    left: tuple[int, int],
    right: tuple[int, int],
    weights: Weights,
) -> tuple[tuple[int, int], int]:
    """Merge two positionally adjacent tokens meeting at left[1] and right[0]."""
    drop = weights.merge_drop(is_singleton(left), is_singleton(right))
    return (left[0], right[1]), drop


def spanning_closure(case_tokens: list[Token], edges: frozenset[Edge], new_edge: Edge) -> Optional[bool]:
    """Classify the cycle created by ``new_edge``: None if none, True if
    spanning (legal), False if partial (impossible in C_n)."""
    probe = Case(tuple(case_tokens), edges, False)
    try:
        validate(probe)
    except ValueError:
        return False
    components, cycles = graph_components(probe, new_edge)
    if cycles == 0:
        return None
    if cycles == 1 and len(components) == 1:
        return True
    return False


def endpoint_capacity(case_tokens: Iterable[Token], edges: frozenset[Edge]) -> dict[int, int]:
    capacity: dict[int, int] = {}
    for token in case_tokens:
        if token is None:
            continue
        a, b = token
        if a == b:
            capacity[a] = 2
        else:
            capacity[a] = 1
            capacity[b] = 1
    for a, b in edges:
        capacity[a] -= 1
        capacity[b] -= 1
    return capacity


def _resolve_reveals(
    tokens: list[Token],
    edges: frozenset[Edge],
    weights: Weights,
    drop: int,
    tag: str,
    next_fresh: int,
) -> list[Outcome]:
    """Branch the top of the stack until a token is on top."""
    if tokens and tokens[0] is not None:
        return [_finish(tokens, edges, drop, tag)]

    outcomes: list[Outcome] = []
    rest = tokens[1:]

    # The leading gap is empty; the next object is a token or nothing remains.
    if rest:
        outcomes.extend(
            _resolve_reveals(list(rest), edges, weights, drop, tag + "e", next_fresh)
        )

    # The top of the gap is a fresh maximal singleton or block; the remainder
    # of the gap stays behind the fresh token and may itself be empty.
    single = next_fresh
    pair = next_fresh + 1
    singleton_top: list[Token] = [(single, single), None, *rest]
    block_top: list[Token] = [(single, pair), None, *rest]
    outcomes.append(_finish(singleton_top, edges, drop, tag + "s"))
    outcomes.append(_finish(block_top, edges, drop, tag + "b"))
    return outcomes


def _finish(tokens: list[Token], edges: frozenset[Edge], drop: int, tag: str) -> Outcome:
    kept = [token for token in tokens if token is not None]
    keep_ids = set(token_ids(kept))
    trimmed = frozenset(
        pair for pair in edges if pair[0] in keep_ids and pair[1] in keep_ids
    )
    return Outcome(canonical(Case(tuple(tokens), trimmed, False)), drop, tag)


def _finish_cycle(tokens: list[Token], edges: frozenset[Edge], drop: int, tag: str) -> Outcome:
    kept = tuple(token for token in tokens if token is not None)
    return Outcome(canonical(Case(kept, edges, True)), drop, tag)


def flip_action(case: Case, cut: int, weights: Weights) -> Optional[Action]:
    """The single-flip action reversing the first ``cut`` objects."""
    objects = list(case.tokens)
    count = len(objects)
    if cut < 1 or cut > count:
        raise ValueError("cut outside the object list")
    top = objects[0]
    assert top is not None

    reversed_prefix: list[Token] = [
        None if item is None else (item[1], item[0]) for item in reversed(objects[:cut])
    ]
    suffix = objects[cut:]
    if reversed_prefix + suffix == objects:
        return None

    landing = (top[1], top[0])  # the old top token, reversed
    landing_low = landing[1]  # the old top endpoint now faces downward
    below = suffix[0] if suffix else None
    prefix_head = reversed_prefix[:-1]  # everything above the landing token
    capacity = endpoint_capacity(case.tokens, case.edges)

    # Branch entries: (tokens, edges, drop, tag, closed_spanning_cycle).
    branches: list[tuple[list[Token], frozenset[Edge], int, str, bool]] = []

    def junction_with_token(
        target: tuple[int, int], kept_suffix: list[Token], tag: str
    ) -> None:
        """Branches for the landing endpoint meeting a token directly (either
        immediately below the cut, or below an empty gap)."""
        meet = target[0]
        joining = edge(landing_low, meet)
        merged, drop = collapse_pair(landing, target, weights)
        merged_tokens = prefix_head + [merged, *kept_suffix]
        if joining in case.edges:
            branches.append((merged_tokens, case.edges - {joining}, drop, tag, False))
            return
        if capacity[landing_low] > 0 and capacity[meet] > 0:
            closure = spanning_closure(objects, case.edges, joining)
            if closure is True:
                branches.append((merged_tokens, case.edges, drop, tag + "c", True))
            elif closure is None:
                branches.append((merged_tokens, case.edges, drop, tag, False))

    if not suffix:
        branches.append((reversed_prefix, case.edges, 0, "w", False))
    elif below is None:
        # The old top faces a gap. If the gap is nonempty, its run either does
        # not extend the landing endpoint or extends it by a fresh maximal
        # singleton or block confined to the gap (strong matching forbids a
        # run from crossing the gap's lower boundary). If the gap is empty,
        # the junction really touches the next token below it.
        branches.append((reversed_prefix + suffix, case.edges, 0, "n", False))
        if capacity[landing_low] > 0:
            single, pair = fresh_ids(case, 2)
            for shape, label in (((single, single), "xs"), ((single, pair), "xb")):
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
        # A forced merge on a declared edge is deterministic; the no-merge
        # branch exists only when the adjacency is genuinely unknown.
        if edge(landing_low, below[0]) not in case.edges:
            branches.append((reversed_prefix + suffix, case.edges, 0, "n", False))
        junction_with_token(below, list(suffix[1:]), "m")

    outcomes: list[Outcome] = []
    for tokens, edges, drop, tag, closed in branches:
        if case.cycle or closed:
            # A spanning-cycle state has no gaps and no unknown adjacencies,
            # and a spanning closure forces every gap empty: both stay
            # cycle-marked and deterministic.
            outcomes.append(_finish_cycle(tokens, edges, drop, tag))
        else:
            outcomes.extend(
                _resolve_reveals(
                    tokens, edges, weights, drop, tag,
                    max(token_ids(case.tokens), default=-1) + 3,
                )
            )
    return _dedupe_action("flip", cut, 1, weights.flip_charge(), outcomes)


def observe_action(case: Case, endpoint: int, weights: Weights) -> Action:
    children = _expand_at(case, endpoint)
    outcomes = tuple(Outcome(child, 0, "o") for child in children)
    return _dedupe_action("observe", endpoint, 0, weights.micro_charge(), list(outcomes))


def forget_action(case: Case, index: int, weights: Weights) -> Action:
    tokens = list(case.tokens)
    if index <= 0 or index >= len(tokens) or tokens[index] is None:
        raise ValueError("can only forget a non-top token")
    dropped = tokens[index]
    assert dropped is not None
    tokens[index] = None
    drop_ids = {dropped[0], dropped[1]}
    kept_edges = frozenset(
        pair for pair in case.edges if pair[0] not in drop_ids and pair[1] not in drop_ids
    )
    outcome = Outcome(canonical(Case(tuple(tokens), kept_edges, False)), 0, "f")
    return _dedupe_action("forget", index, 0, weights.micro_charge(), [outcome])


def _dedupe_action(
    kind: str, argument: int, flips: int, cost: int, outcomes: list[Outcome]
) -> Action:
    unique: dict[tuple, Outcome] = {}
    for outcome in outcomes:
        key = case_key(outcome.case)
        existing = unique.get(key)
        # The adversary picks the branch, so a duplicate successor keeps its
        # worst (smallest) drop.
        if existing is None or outcome.drop < existing.drop:
            unique[key] = outcome
    ordered = tuple(sorted(unique.values(), key=lambda item: case_key(item.case)))
    return Action(kind, argument, flips, cost, ordered)


def token_count(case: Case) -> int:
    return sum(1 for token in case.tokens if token is not None)


def has_gap(case: Case) -> bool:
    return any(token is None for token in case.tokens)


def is_sink(case: Case) -> bool:
    """A single tracked run and no gaps: the whole stack is one cyclic run,
    hence a rotation of the identity or its reverse, finishable in at most
    four concrete flips whether or not the wrap edge was ever declared."""
    return token_count(case) == 1 and not has_gap(case)


def enumerate_actions(case: Case, weights: Weights, token_cap: int) -> list[Action]:
    if is_sink(case):
        return []
    count = token_count(case)
    actions: list[Action] = []
    if count > token_cap:
        for index, token in enumerate(case.tokens):
            if index > 0 and token is not None:
                actions.append(forget_action(case, index, weights))
        return actions
    if not case.cycle:
        for endpoint in free_endpoints(case):
            action = observe_action(case, endpoint, weights)
            if action.outcomes:
                actions.append(action)
        for index, token in enumerate(case.tokens):
            if index > 0 and token is not None:
                actions.append(forget_action(case, index, weights))
    for cut in range(1, len(case.tokens) + 1):
        action = flip_action(case, cut, weights)
        if action is not None and action.outcomes:
            actions.append(action)
    return actions


@dataclass
class Game:
    weights: Weights
    token_cap: int
    states: dict[str, Case]
    actions: dict[str, list[Action]]
    ids: dict[tuple, str]

    def state_id(self, case: Case) -> str:
        return self.ids[case_key(case)]


def generate(weights: Weights, token_cap: int, state_cap: int) -> Game:
    weights.validate()
    ids: dict[tuple, str] = {}
    states: dict[str, Case] = {}
    actions: dict[str, list[Action]] = {}
    queue: deque[Case] = deque()

    def intern(case: Case) -> str:
        key = case_key(case)
        known = ids.get(key)
        if known is not None:
            return known
        name = f"s{len(ids)}"
        ids[key] = name
        states[name] = case
        queue.append(case)
        return name

    for root in roots():
        intern(root)

    while queue:
        if len(ids) > state_cap:
            raise RuntimeError(f"state cap {state_cap} exceeded")
        case = queue.popleft()
        name = ids[case_key(case)]
        available = enumerate_actions(case, weights, token_cap)
        # Share one Case instance per state across every outcome that lands
        # there; the duplicate canonical copies dominate memory otherwise.
        shared: list[Action] = []
        for action in available:
            outcomes = tuple(
                Outcome(states[intern(outcome.case)], outcome.drop, outcome.tag)
                for outcome in action.outcomes
            )
            shared.append(
                Action(action.kind, action.argument, action.flips, action.cost, outcomes)
            )
        actions[name] = shared
    return Game(weights, token_cap, states, actions, ids)


TOP = None


def solve(game: Game, credit_cap: int) -> tuple[dict[str, Optional[int]], dict[str, str]]:
    """Energy-game lifting. Returns measures (None is infeasible/top) and the
    argmin policy for feasible states.

    Runs in two phases. Phase one drops the micro-costs: all weights are then
    multiples of the scale, so lifting converges in few rounds, and because
    raising costs can only shrink feasibility, any state that diverges there
    is divergent for the real game too. Phase two restores the micro-costs,
    starts from the phase-one measures (a pointwise lower bound of the least
    fixpoint), and lifts with a budget matched to the credit cap. The inner
    loop runs on integer-indexed arrays."""
    order = sorted(game.states, key=lambda item: int(item[1:]))
    index_of = {name: position for position, name in enumerate(order)}
    count = len(order)
    TOP_VALUE = credit_cap + 1

    sink_flags = [is_sink(game.states[name]) for name in order]
    start = [
        game.weights.terminal_credit() if sink_flags[position] else 0
        for position in range(count)
    ]

    compiled_actions: list[list[tuple[int, list[tuple[int, int]]]]] = []
    incoming: list[set[int]] = [set() for _ in range(count)]
    for position, name in enumerate(order):
        flat: list[tuple[int, list[tuple[int, int]]]] = []
        for action in game.actions[name]:
            edges = [
                (index_of[game.state_id(outcome.case)], outcome.drop)
                for outcome in action.outcomes
            ]
            flat.append((action.cost, edges))
            for target, _drop in edges:
                incoming[target].add(position)
        compiled_actions.append(flat)

    measure_array = list(start)

    def run_phase(drop_micro: bool, lift_limit: int) -> None:
        scale = game.weights.scale
        compiled: list[list[list[tuple[int, int]]]] = []
        for flat in compiled_actions:
            entries: list[list[tuple[int, int]]] = []
            for cost, edges in flat:
                charge = 0 if (drop_micro and cost < scale) else cost
                entries.append([(target, drop - charge) for target, drop in edges])
            compiled.append(entries)

        lift_counts = [0] * count
        pending = deque(range(count))
        queued = [True] * count
        while pending:
            position = pending.popleft()
            queued[position] = False
            if sink_flags[position]:
                continue
            current = measure_array[position]
            if current > credit_cap:
                continue
            best = -1
            for edges in compiled[position]:
                worst = 0
                for target, weight in edges:
                    value = measure_array[target]
                    if value > credit_cap:
                        worst = -1
                        break
                    need = value - weight
                    if need > worst:
                        worst = need
                if worst >= 0 and (best < 0 or worst < best):
                    best = worst
            if best < 0 or best > credit_cap:
                new_value = TOP_VALUE
            else:
                new_value = best
            if new_value > current:
                lift_counts[position] += 1
                if lift_counts[position] > lift_limit:
                    new_value = TOP_VALUE
                measure_array[position] = new_value
                for parent in incoming[position]:
                    if not queued[parent]:
                        pending.append(parent)
                        queued[parent] = True

    run_phase(True, 4 * count + 64)
    run_phase(False, credit_cap + 4 * count + 64)

    measure: dict[str, Optional[int]] = {
        name: (None if measure_array[position] > credit_cap else measure_array[position])
        for position, name in enumerate(order)
    }

    def action_requirement(name: str, action: Action) -> Optional[int]:
        worst = 0
        for outcome in action.outcomes:
            target = measure[game.state_id(outcome.case)]
            if target is None:
                return None
            weight = outcome.drop - action.cost
            worst = max(worst, target - weight)
        return worst

    policy: dict[str, str] = {}
    for name, available in game.actions.items():
        current = measure[name]
        if current is None or is_sink(game.states[name]):
            continue
        chosen: Optional[tuple[int, int, str]] = None
        for action in available:
            requirement = action_requirement(name, action)
            if requirement is None or requirement > current:
                continue
            rank = (0 if action.flips else 1, requirement, action.label())
            if chosen is None or rank < chosen:
                chosen = rank
                policy[name] = action.label()
    return measure, policy


def reachable_under_policy(game: Game, policy: dict[str, str]) -> set[str]:
    seen: set[str] = set()
    queue = deque(game.state_id(root) for root in roots())
    while queue:
        name = queue.popleft()
        if name in seen:
            continue
        seen.add(name)
        if is_sink(game.states[name]):
            continue
        label = policy.get(name)
        if label is None:
            continue
        for action in game.actions[name]:
            if action.label() != label:
                continue
            for outcome in action.outcomes:
                queue.append(game.state_id(outcome.case))
    return seen


def write_certificate(
    path: Path,
    game: Game,
    measure: dict[str, Optional[int]],
    policy: dict[str, str],
    reachable: set[str],
) -> dict[str, object]:
    rows = 0
    with path.open("w") as handle:
        handle.write(
            "state\ttokens\tedges\tmarker\tcredit\taction\t"
            "outcome_index\ttarget\tdrop\tcost\ttag\n"
        )
        for name in sorted(reachable, key=lambda item: int(item[1:])):
            case = game.states[name]
            credit = measure[name]
            assert credit is not None
            marker = "cycle" if case.cycle else ""
            if is_sink(case):
                handle.write(
                    f"{name}\t{format_tokens(case.tokens)}\t{format_edges(case.edges)}\t"
                    f"{marker}\t{credit}\tterminal\t0\t-\t0\t0\t-\n"
                )
                rows += 1
                continue
            label = policy[name]
            for action in game.actions[name]:
                if action.label() != label:
                    continue
                for index, outcome in enumerate(action.outcomes):
                    target = game.state_id(outcome.case)
                    handle.write(
                        f"{name}\t{format_tokens(case.tokens)}\t{format_edges(case.edges)}\t"
                        f"{marker}\t{credit}\t{label}\t{index}\t{target}\t"
                        f"{outcome.drop}\t{action.cost}\t{outcome.tag}\n"
                    )
                    rows += 1
    return {"rows": rows, "states": len(reachable)}


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--singleton", type=int, required=True)
    parser.add_argument("--block", type=int, required=True)
    parser.add_argument("--flip-cost", type=int, required=True)
    parser.add_argument("--token-cap", type=int, default=4)
    parser.add_argument("--state-cap", type=int, default=2_000_000)
    parser.add_argument("--credit-cap", type=int, default=64,
                        help="cap on credits, measured in flips of debt")
    parser.add_argument("--certificate")
    args = parser.parse_args()

    weights = Weights(args.singleton, args.block, args.flip_cost)
    game = generate(weights, args.token_cap, args.state_cap)
    measure, policy = solve(game, args.credit_cap * weights.flip_charge())

    root_ids = [game.state_id(root) for root in roots()]
    feasible = all(measure[name] is not None for name in root_ids)
    summary: dict[str, object] = {
        "singleton": weights.singleton,
        "block": weights.block,
        "flip_cost": weights.flip_cost,
        "ratio": f"{weights.singleton}/{weights.flip_cost}",
        "token_cap": args.token_cap,
        "credit_cap": args.credit_cap,
        "states": len(game.states),
        "feasible": feasible,
        "root_credits": {name: measure[name] for name in root_ids},
        "infeasible_states": sum(1 for value in measure.values() if value is None),
    }
    if feasible and args.certificate:
        reachable = reachable_under_policy(game, policy)
        if any(measure[name] is None for name in reachable):
            raise RuntimeError("policy closure reaches an infeasible state")
        summary["certificate"] = write_certificate(
            Path(args.certificate), game, measure, policy, reachable
        )
    print(json.dumps(summary, sort_keys=True))
    return 0 if feasible else 1


if __name__ == "__main__":
    raise SystemExit(main())
