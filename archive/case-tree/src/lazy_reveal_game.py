#!/usr/bin/env python3
"""Lazy on-the-fly solving of the reveal game for large token caps.

The full-game solver prices every reachable abstract state, but a closed
certificate only ever uses the policy's reachable closure, which is a few
percent of the space. This solver maintains an explored fringe with two
progress measures:

- ``high``: pessimistic, unexplored successors count as infeasible. If the
  roots are finite under ``high``, the explored closure already contains a
  complete certificate: a feasible ``high`` policy never steps outside it.
- ``low``: optimistic, unexplored successors count as free. If the roots
  exceed the cap under ``low``, the full game is infeasible (a genuine no-go,
  since ``low`` is a pointwise lower bound of the true measure).

Between the two verdicts, the solver expands unexplored states where the
optimistic policy actually walks, in breadth-first order from the roots, and
re-lifts incrementally. Termination on feasible instances comes from the
certificate check; on infeasible instances from the exploration budget, in
which case the verdict is only "no certificate within budget".

The output certificate format and downstream verification are identical to
the eager solver's.
"""

from __future__ import annotations

import argparse
import json
import time
from collections import deque
from pathlib import Path
from typing import Optional

from cyclic_cases import Case, case_key, roots
from reveal_game import (
    Action,
    Weights,
    enumerate_actions,
    is_sink,
    write_certificate,
    Game,
)


class LazySolver:
    def __init__(self, weights: Weights, token_cap: int, credit_cap: int) -> None:
        weights.validate()
        self.weights = weights
        self.token_cap = token_cap
        self.credit_cap = credit_cap
        self.top = credit_cap + 1
        self.cases: list[Case] = []
        self.ids: dict[tuple, int] = {}
        self.actions: list[Optional[list[tuple[int, int, list[tuple[int, int]]]]]] = []
        self.raw_actions: list[Optional[list[Action]]] = []
        self.sink: list[bool] = []
        self.high: list[int] = []
        self.low: list[int] = []
        self.incoming: list[set[int]] = []
        self.root_ids = [self.intern(root) for root in roots()]

    def intern(self, case: Case) -> int:
        key = case_key(case)
        known = self.ids.get(key)
        if known is not None:
            return known
        index = len(self.cases)
        self.ids[key] = index
        self.cases.append(case)
        self.actions.append(None)
        self.raw_actions.append(None)
        sink = is_sink(case)
        self.sink.append(sink)
        terminal = self.weights.terminal_credit()
        self.high.append(terminal if sink else self.top)
        self.low.append(terminal if sink else 0)
        self.incoming.append(set())
        return index

    def explored(self, index: int) -> bool:
        return self.sink[index] or self.actions[index] is not None

    def expand(self, index: int) -> None:
        if self.explored(index):
            return
        case = self.cases[index]
        available = enumerate_actions(case, self.weights, self.token_cap)
        compiled = []
        for action in available:
            edges = []
            for outcome in action.outcomes:
                target = self.intern(outcome.case)
                edges.append((target, outcome.drop - action.cost))
                self.incoming[target].add(index)
            compiled.append((action.cost, action.flips, edges))
        self.actions[index] = compiled
        self.raw_actions[index] = available
        # A fresh unexplored state was optimistically free in ``low`` and
        # blocked in ``high``; its own estimate starts optimistic.
        self.high[index] = self.top if not self.sink[index] else self.high[index]

    def lift_low(self, seeds: list[int]) -> None:
        """Incremental optimistic lifting; unexplored targets count as free.
        Monotone across expansions, so seeding with touched states suffices."""
        pending = deque(seeds)
        queued = set(seeds)
        budget = 64 * (len(self.cases) + 64)
        rounds = 0
        while pending and rounds < budget:
            rounds += 1
            index = pending.popleft()
            queued.discard(index)
            if self.sink[index]:
                continue
            compiled = self.actions[index]
            if compiled is None:
                continue
            best = -1
            for _cost, _flips, edges in compiled:
                worst = 0
                for target, weight in edges:
                    if self.actions[target] is None and not self.sink[target]:
                        value = 0
                    else:
                        value = self.low[target]
                    if value > self.credit_cap:
                        worst = -1
                        break
                    need = value - weight
                    if need > worst:
                        worst = need
                if worst >= 0 and (best < 0 or worst < best):
                    best = worst
            new_value = self.top if best < 0 or best > self.credit_cap else best
            if new_value > self.low[index]:
                self.low[index] = new_value
                for parent in self.incoming[index]:
                    if parent not in queued:
                        pending.append(parent)
                        queued.add(parent)

    def solve_high(self, micro_free: bool = False) -> None:
        """Recompute the pessimistic measure from scratch over the explored
        region, treating unexplored successors as infeasible. Least-fixpoint
        lifting starts every explored non-sink at zero. With ``micro_free``
        the micro-costs are waived: that is a sound screen, because restoring
        them only shrinks feasibility, and it converges in few rounds since
        all weights are then scale multiples."""
        count = len(self.cases)
        for index in range(count):
            if self.sink[index]:
                self.high[index] = self.weights.terminal_credit()
            elif self.actions[index] is None:
                self.high[index] = self.top
            else:
                self.high[index] = 0
        scale = self.weights.scale
        phases = (True,) if micro_free else (True, False)
        for drop_micro in phases:
            pending = deque(range(count))
            queued = [True] * count
            budget = (self.credit_cap + 8 * count + 64) if not drop_micro else (
                8 * count + 64
            )
            lift_counts = [0] * count
            while pending:
                index = pending.popleft()
                queued[index] = False
                if self.sink[index]:
                    continue
                compiled = self.actions[index]
                if compiled is None:
                    continue
                current = self.high[index]
                if current > self.credit_cap:
                    continue
                best = -1
                for cost, _flips, edges in compiled:
                    charge_delta = cost if (drop_micro and cost < scale) else 0
                    worst = 0
                    for target, weight in edges:
                        value = self.high[target]
                        if value > self.credit_cap:
                            worst = -1
                            break
                        need = value - (weight + charge_delta)
                        if need > worst:
                            worst = need
                    if worst >= 0 and (best < 0 or worst < best):
                        best = worst
                new_value = self.top if best < 0 or best > self.credit_cap else best
                if new_value > current:
                    lift_counts[index] += 1
                    if lift_counts[index] > budget:
                        new_value = self.top
                    self.high[index] = new_value
                    for parent in self.incoming[index]:
                        if not queued[parent]:
                            pending.append(parent)
                            queued[parent] = True

    def frontier_under_low(self, limit: int) -> list[int]:
        """Unexplored states reached by walking optimal-low actions from the
        roots, in breadth-first order."""
        found: list[int] = []
        seen: set[int] = set()
        queue = deque(self.root_ids)
        while queue and len(found) < limit:
            index = queue.popleft()
            if index in seen:
                continue
            seen.add(index)
            if self.sink[index]:
                continue
            compiled = self.actions[index]
            if compiled is None:
                found.append(index)
                continue
            best_value = None
            best_edges = None
            for _cost, _flips, edges in compiled:
                worst = 0
                for target, weight in edges:
                    value = (
                        0
                        if (self.actions[target] is None and not self.sink[target])
                        else self.low[target]
                    )
                    if value > self.credit_cap:
                        worst = -1
                        break
                    need = value - weight
                    if need > worst:
                        worst = need
                if worst < 0:
                    continue
                if best_value is None or worst < best_value:
                    best_value = worst
                    best_edges = edges
            if best_edges is None:
                continue
            for target, _weight in best_edges:
                if target not in seen:
                    queue.append(target)
        return found

    def any_unexplored(self, limit: int) -> list[int]:
        found = []
        for index in range(len(self.cases)):
            if not self.explored(index):
                found.append(index)
                if len(found) >= limit:
                    break
        return found

    def feasible_high(self) -> bool:
        return all(self.high[root] <= self.credit_cap for root in self.root_ids)

    def infeasible_low(self) -> bool:
        return any(self.low[root] > self.credit_cap for root in self.root_ids)

    def seed_certificate(self, path: Path) -> int:
        """Pre-explore the states of an existing certificate (any weights,
        same case language). Strategies deform continuously as ratios
        tighten, so an easier ratio's closure is a strong warm start."""
        from cyclic_cases import canonical, Case

        def parse_tokens(text):
            return tuple(
                None if item == "g" else tuple(map(int, item.split(",")))
                for item in text.split(";")
            )

        def parse_edges(text):
            if not text:
                return frozenset()
            out = []
            for item in text.split(","):
                x, y = map(int, item.split("-"))
                out.append((min(x, y), max(x, y)))
            return frozenset(out)

        seeded = 0
        with path.open() as handle:
            header = handle.readline().rstrip("\n").split("\t")
            for line in handle:
                row = dict(zip(header, line.rstrip("\n").split("\t")))
                case = canonical(
                    Case(
                        parse_tokens(row["tokens"]),
                        parse_edges(row["edges"]),
                        row["marker"] == "cycle",
                    )
                )
                index = self.intern(case)
                if not self.explored(index):
                    self.expand(index)
                    seeded += 1
        self.lift_low(list(range(len(self.cases))))
        return seeded

    def run(self, explore_budget: int, batch: int) -> str:
        import sys, time as time_module
        started = time_module.time()
        rounds = 0
        while True:
            rounds += 1
            if rounds % 16 == 0:
                print(
                    f"progress rounds={rounds} explored={len(self.cases)} "
                    f"low={[self.low[r] for r in self.root_ids]} "
                    f"high={[self.high[r] for r in self.root_ids]} "
                    f"elapsed={time_module.time()-started:.0f}s",
                    file=sys.stderr,
                    flush=True,
                )
            frontier = self.frontier_under_low(batch)
            if not frontier:
                frontier = self.any_unexplored(batch)
            if not frontier:
                self.solve_high()
                return "feasible" if self.feasible_high() else "infeasible"
            for index in frontier:
                self.expand(index)
            touched = set(frontier)
            for index in frontier:
                touched.update(self.incoming[index])
            self.lift_low(sorted(touched))
            if self.infeasible_low():
                return "infeasible"
            if rounds % 4 == 0 or len(self.cases) > explore_budget:
                self.solve_high(micro_free=True)
                if self.feasible_high():
                    self.solve_high()
                    if self.feasible_high():
                        return "feasible"
                if len(self.cases) > explore_budget:
                    return "budget"

    def as_game(self) -> tuple[Game, dict[str, Optional[int]], dict[str, str]]:
        """Package the explored region for certificate writing."""
        names = [f"s{index}" for index in range(len(self.cases))]
        states = {names[index]: case for index, case in enumerate(self.cases)}
        ids = {case_key(case): names[index] for index, case in enumerate(self.cases)}
        actions_map = {}
        for index in range(len(self.cases)):
            raw = self.raw_actions[index]
            actions_map[names[index]] = raw if raw is not None else []
        game = Game(self.weights, self.token_cap, states, actions_map, ids)
        measure = {
            names[index]: (None if self.high[index] > self.credit_cap else self.high[index])
            for index in range(len(self.cases))
        }
        policy: dict[str, str] = {}
        for index in range(len(self.cases)):
            if self.sink[index] or measure[names[index]] is None:
                continue
            raw = self.raw_actions[index]
            compiled = self.actions[index]
            if raw is None or compiled is None:
                continue
            chosen = None
            for action, (_cost, _flips, edges) in zip(raw, compiled):
                worst = 0
                for target, weight in edges:
                    value = self.high[target]
                    if self.actions[target] is None and not self.sink[target]:
                        value = self.top
                    if value > self.credit_cap:
                        worst = -1
                        break
                    need = value - weight
                    if need > worst:
                        worst = need
                if worst < 0 or worst > (measure[names[index]] or 0):
                    continue
                rank = (0 if action.flips else 1, worst, action.label())
                if chosen is None or rank < chosen[0]:
                    chosen = (rank, action.label())
            if chosen is not None:
                policy[names[index]] = chosen[1]
        return game, measure, policy


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--singleton", type=int, required=True)
    parser.add_argument("--block", type=int, required=True)
    parser.add_argument("--flip-cost", type=int, required=True)
    parser.add_argument("--token-cap", type=int, required=True)
    parser.add_argument("--credit-cap", type=int, default=64,
                        help="cap on credits, measured in flips of debt")
    parser.add_argument("--explore-budget", type=int, default=2_000_000)
    parser.add_argument("--batch", type=int, default=4096)
    parser.add_argument("--certificate")
    parser.add_argument("--seed", help="existing certificate TSV to pre-explore")
    args = parser.parse_args()

    weights = Weights(args.singleton, args.block, args.flip_cost)
    solver = LazySolver(weights, args.token_cap, args.credit_cap * weights.flip_charge())
    begin = time.time()
    if args.seed:
        seeded = solver.seed_certificate(Path(args.seed))
        print(f"seeded {seeded} states", flush=True)
    verdict = solver.run(args.explore_budget, args.batch)
    solver.solve_high()
    summary = {
        "verdict": verdict,
        "ratio": f"{args.singleton}/{args.flip_cost}",
        "block": args.block,
        "token_cap": args.token_cap,
        "explored_states": len(solver.cases),
        "seconds": round(time.time() - begin, 1),
        "root_high": [solver.high[root] for root in solver.root_ids],
        "root_low": [solver.low[root] for root in solver.root_ids],
    }
    if verdict == "feasible" and args.certificate:
        from reveal_game import reachable_under_policy

        game, measure, policy = solver.as_game()
        reachable = reachable_under_policy(game, policy)
        if any(measure[name] is None for name in reachable):
            raise RuntimeError("high policy closure reaches an unpriced state")
        summary["certificate"] = write_certificate(
            Path(args.certificate), game, measure, policy, reachable
        )
    print(json.dumps(summary, sort_keys=True))
    return 0 if verdict == "feasible" else 1


if __name__ == "__main__":
    raise SystemExit(main())
