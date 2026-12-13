#!/usr/bin/env python3
"""Search complete paying context options for exact leaves of the 18/11 tree.

The audited outer tree already supplies universal induction. This program asks
only for a reusable local option: start at one exact leaf, make real run-count
progress, pay the executed flips, and return to the unchanged control with one
common constant reserve.

The published macro is compiled into one atomic adversarial option. Its normal
branch executes the full archived sequence; every unexpected branch exits at
the exact primitive step where it appears, with unused flip costs refunded in
the summary weight. The independent verifier expands this summary back into
primitive flips before accepting it.

Whole-token forgetting is disabled. Therefore any state with fewer visible run
tokens than the root certifies an actual merge rather than a bookkeeping loss.
Observation and endpoint anonymization remain zero-cost logical actions and the
selected policy must have an acyclic zero-flip subgraph.
"""

from __future__ import annotations

import argparse
import json
import sys
from collections import deque
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))

import anonymized_reveal_game as anonymous  # noqa: E402

anonymous.install()

from context_control_assault import (  # noqa: E402
    CONTROL_WEIGHTS,
    CleanWeights,
    NoTerminatingPolicy,
    SearchConfig,
    read_published_cases,
    select_terminating_policy,
    translate_published_leaf,
)
from cyclic_cases import (  # noqa: E402
    case_key,
    format_edges,
    format_tokens,
)
from lazy_reveal_game import LazySolver  # noqa: E402
from one_shot_record_assault import coefficient, run_control_checks  # noqa: E402
from reveal_game import Action, Outcome, is_sink  # noqa: E402
from verify_context_option import verify as verify_option  # noqa: E402
from verify_published_certificate import Case as PublishedCase  # noqa: E402

DEFAULT_TARGET = (1799, 2395, 1100)
DEFAULT_LEAF = "8-1b-e-b"


def visible_runs(case) -> int:
    return sum(token is not None for token in case.tokens)


def published_cut(state: str) -> int:
    if state.count("|") != 1:
        raise ValueError("published nonfinal state needs exactly one cut")
    cut = len(state.split("|", 1)[0].split())
    if cut < 1:
        raise ValueError("published cut has an empty prefix")
    return cut


def compile_published_option(
    published: PublishedCase,
    weights: CleanWeights,
) -> Action:
    """Compile the archived leaf macro into one conservative outer action."""
    total_flips = len(published.states) - 1
    flip_charge = weights.flip_charge()
    accumulated_drop = 0
    summaries: dict[tuple, Outcome] = {}

    def register(case, effective_drop: int, tag: str) -> None:
        key = case_key(case)
        previous = summaries.get(key)
        if previous is None or effective_drop < previous.drop:
            summaries[key] = Outcome(case, effective_drop, tag)

    for step, (current_text, expected_text) in enumerate(
        zip(published.states, published.states[1:]), 1
    ):
        current = translate_published_leaf(current_text)
        expected = translate_published_leaf(expected_text)
        actions = [
            action
            for action in anonymous.enumerate_actions(
                current, weights, token_cap=64
            )
            if action.kind == "flip"
            and action.argument == published_cut(current_text)
        ]
        if len(actions) != 1:
            raise AssertionError(
                f"{published.name}, flip {step}: scripted cut is not unique"
            )
        action = actions[0]
        expected_key = case_key(expected)
        matching = [
            outcome
            for outcome in action.outcomes
            if case_key(outcome.case) == expected_key
        ]
        if len(matching) != 1:
            raise AssertionError(
                f"{published.name}, flip {step}: scripted successor absent"
            )
        for outcome in action.outcomes:
            if case_key(outcome.case) == expected_key:
                continue
            register(
                outcome.case,
                accumulated_drop
                + outcome.drop
                + (total_flips - step) * flip_charge,
                f"off-script-{step}:{outcome.tag}",
            )
        accumulated_drop += matching[0].drop

    register(
        translate_published_leaf(published.states[-1]),
        accumulated_drop,
        "published-exit",
    )
    return Action(
        "option",
        0,
        total_flips,
        total_flips * flip_charge,
        tuple(summaries[key] for key in sorted(summaries, key=repr)),
    )


class ControlOptionSolver(LazySolver):
    """Clean lazy solver with fixed-reserve progress returns."""

    def __init__(
        self,
        weights: CleanWeights,
        token_cap: int,
        credit_cap: int,
        root_visible_runs: int,
        reserve: int,
    ) -> None:
        self.root_visible_runs = root_visible_runs
        self.reserve = reserve
        self.root_credit_cap = reserve
        self.option_actions: dict[tuple, Action] = {}
        self.preferred_labels: dict[int, str] = {}
        super().__init__(weights, token_cap, credit_cap)

    def intern(self, case) -> int:
        index = super().intern(case)
        if is_sink(case) or visible_runs(case) < self.root_visible_runs:
            self.sink[index] = True
            self.high[index] = self.reserve
            self.low[index] = self.reserve
        return index

    def install_option(self, root_case, action: Action) -> None:
        self.option_actions[case_key(root_case)] = action
        root = self.intern(root_case)
        self.preferred_labels[root] = action.label()

    def expand(self, index: int) -> None:
        if self.explored(index):
            return
        case = self.cases[index]
        available = [
            action
            for action in anonymous.enumerate_actions(
                case, self.weights, self.token_cap
            )
            if action.kind != "forget"
        ]
        option = self.option_actions.get(case_key(case))
        if option is not None:
            available.insert(0, option)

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
        self.high[index] = self.top if not self.sink[index] else self.high[index]

    def feasible_high(self) -> bool:
        return all(
            self.high[root] <= self.root_credit_cap for root in self.root_ids
        )

    def infeasible_low(self) -> bool:
        return any(
            self.low[root] > self.root_credit_cap for root in self.root_ids
        )

    def frontier_under_low(self, limit: int) -> list[int]:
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
            raw = self.raw_actions[index]
            assert raw is not None

            scored = []
            for action, (_cost, _flips, edges) in zip(raw, compiled):
                worst = 0
                for target, weight in edges:
                    value = (
                        0
                        if self.actions[target] is None and not self.sink[target]
                        else self.low[target]
                    )
                    if value > self.credit_cap:
                        worst = -1
                        break
                    worst = max(worst, value - weight)
                if worst >= 0:
                    scored.append((action.label(), worst, edges))

            preferred = self.preferred_labels.get(index)
            selected = next(
                (entry for entry in scored if entry[0] == preferred), None
            )
            if selected is None and scored:
                selected = min(scored, key=lambda entry: (entry[1], entry[0]))
            if selected is None:
                continue
            for target, _weight in selected[2]:
                if target not in seen:
                    queue.append(target)
        return found


def make_option_solver(
    published: PublishedCase,
    config: SearchConfig,
) -> tuple[ControlOptionSolver, object, Action]:
    root_case = translate_published_leaf(published.states[0])
    weights = config.weights()
    assert isinstance(weights, CleanWeights)
    reserve = config.credit_cap_flips * weights.flip_charge()
    solver = ControlOptionSolver(
        weights,
        config.token_cap,
        reserve,
        visible_runs(root_case),
        reserve,
    )
    root = solver.intern(root_case)
    solver.root_ids = [root]
    option = compile_published_option(published, weights)
    solver.install_option(root_case, option)
    return solver, root_case, option


def _sink_names(solver: ControlOptionSolver) -> set[str]:
    return {
        f"s{index}" for index, sink in enumerate(solver.sink) if sink
    }


def _reachable(
    solver: ControlOptionSolver,
    game,
    policy: dict[str, str],
    sinks: set[str],
) -> set[str]:
    root = f"s{solver.root_ids[0]}"
    seen: set[str] = set()
    queue = deque([root])
    while queue:
        name = queue.popleft()
        if name in seen:
            continue
        seen.add(name)
        if name in sinks:
            continue
        label = policy.get(name)
        if label is None:
            raise AssertionError(f"{name}: reachable state has no option action")
        selected = [
            action for action in game.actions[name] if action.label() == label
        ]
        if len(selected) != 1:
            raise AssertionError(f"{name}: selected option action is ambiguous")
        for outcome in selected[0].outcomes:
            queue.append(game.state_id(outcome.case))
    return seen


def write_option_certificate(
    path: Path,
    game,
    measure: dict[str, int | None],
    policy: dict[str, str],
    reachable: set[str],
    sinks: set[str],
) -> None:
    with path.open("w", encoding="utf-8") as handle:
        handle.write(
            "state\ttokens\tedges\tmarker\tcredit\taction\t"
            "outcome_index\ttarget\tdrop\tcost\ttag\n"
        )
        for name in sorted(reachable, key=lambda value: int(value[1:])):
            case = game.states[name]
            credit = measure[name]
            assert credit is not None
            marker = "cycle" if case.cycle else ""
            prefix = (
                f"{name}\t{format_tokens(case.tokens)}\t"
                f"{format_edges(case.edges)}\t{marker}\t{credit}\t"
            )
            if name in sinks:
                handle.write(prefix + "return\t0\t-\t0\t0\t-\n")
                continue
            label = policy[name]
            action = next(
                action
                for action in game.actions[name]
                if action.label() == label
            )
            for outcome_index, outcome in enumerate(action.outcomes):
                target = game.state_id(outcome.case)
                handle.write(
                    prefix
                    + f"{label}\t{outcome_index}\t{target}\t"
                    + f"{outcome.drop}\t{action.cost}\t{outcome.tag}\n"
                )


def materialize_option(
    solver: ControlOptionSolver,
    published: PublishedCase,
    config: SearchConfig,
    output: Path,
) -> dict[str, object]:
    game, measure, _greedy = solver.as_game()
    sinks = _sink_names(solver)
    sink_keys = {case_key(game.states[name]) for name in sinks}
    policy, rank = select_terminating_policy(
        game,
        measure,
        [f"s{solver.root_ids[0]}"],
        sink_test=lambda case: case_key(case) in sink_keys,
    )
    reachable = _reachable(solver, game, policy, sinks)
    write_option_certificate(
        output, game, measure, policy, reachable, sinks
    )
    verification = verify_option(
        output,
        singleton=config.singleton,
        block=config.block,
        flip_cost=config.flip_cost,
        scale=config.weights().scale,
        credit_cap=solver.credit_cap,
        reserve=solver.reserve,
        published=published,
    )
    return {
        "certificate": str(output),
        "verification": verification,
        "states": len(reachable),
        "zero_flip_rank": {
            name: rank[name] for name in sorted(reachable) if name in rank
        },
    }


def run_one(
    published: PublishedCase,
    config: SearchConfig,
    output: Path,
) -> dict[str, object]:
    solver, _root_case, option = make_option_solver(published, config)
    verdict = solver.run(config.explore_budget, config.batch)
    solver.solve_high()
    report: dict[str, object] = {
        "leaf": published.name,
        "weights": [config.singleton, config.block, config.flip_cost],
        "coefficient": str(config.ratio),
        "verdict": verdict,
        "explored_states": len(solver.cases),
        "root_high": solver.high[solver.root_ids[0]],
        "root_low": solver.low[solver.root_ids[0]],
        "reserve": solver.reserve,
        "published_option": {
            "flips": option.flips,
            "outcomes": len(option.outcomes),
            "cost": option.cost,
        },
    }
    if verdict == "feasible" and solver.feasible_high():
        try:
            report["option"] = materialize_option(
                solver, published, config, output
            )
        except NoTerminatingPolicy as error:
            report["verdict"] = "zero_flip_cycle"
            report["unranked_roots"] = list(error.missing_roots)
    return report


def config_from_args(args, weights, budget) -> SearchConfig:
    return SearchConfig(
        *weights,
        token_cap=args.token_cap,
        credit_cap_flips=args.credit_cap_flips,
        explore_budget=budget,
        batch=args.batch,
    )


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--leaf", action="append", default=[])
    parser.add_argument("--singleton", type=int, default=DEFAULT_TARGET[0])
    parser.add_argument("--block", type=int, default=DEFAULT_TARGET[1])
    parser.add_argument("--flip-cost", type=int, default=DEFAULT_TARGET[2])
    parser.add_argument("--token-cap", type=int, default=12)
    parser.add_argument("--credit-cap-flips", type=int, default=64)
    parser.add_argument("--parity-explore-budget", type=int, default=250_000)
    parser.add_argument("--target-explore-budget", type=int, default=2_000_000)
    parser.add_argument("--batch", type=int, default=2048)
    parser.add_argument(
        "--output-dir",
        type=Path,
        default=ROOT / "data" / "context_options",
    )
    parser.add_argument("--skip-control-checks", action="store_true")
    parser.add_argument("--skip-parity", action="store_true")
    args = parser.parse_args()

    if not args.skip_control_checks:
        run_control_checks()
    names = list(dict.fromkeys(args.leaf or [DEFAULT_LEAF]))
    published = read_published_cases()
    missing = [name for name in names if name not in published]
    if missing:
        parser.error(f"unknown published leaves: {missing}")
    args.output_dir.mkdir(parents=True, exist_ok=True)

    target_weights = (args.singleton, args.block, args.flip_cost)
    target_ratio = coefficient(*target_weights)
    all_reports = []
    overall = "closed"
    for name in names:
        case = published[name]
        leaf_dir = args.output_dir / name
        leaf_dir.mkdir(parents=True, exist_ok=True)
        parity = None
        if not args.skip_parity:
            parity = run_one(
                case,
                config_from_args(
                    args, CONTROL_WEIGHTS, args.parity_explore_budget
                ),
                leaf_dir / "control_18_11.tsv",
            )
            if parity["verdict"] != "feasible":
                overall = "control_parity_not_reached"
                all_reports.append(
                    {"leaf": name, "control": parity, "target": None}
                )
                continue
        target = run_one(
            case,
            config_from_args(
                args, target_weights, args.target_explore_budget
            ),
            leaf_dir / "target.tsv",
        )
        if target["verdict"] != "feasible" and overall == "closed":
            overall = "unresolved"
        all_reports.append(
            {"leaf": name, "control": parity, "target": target}
        )

    report = {
        "verdict": overall,
        "target": {
            "weights": list(target_weights),
            "coefficient": str(target_ratio),
            "beats_18_11": target_ratio < Fraction(18, 11),
        },
        "leaves": all_reports,
        "meaning": (
            "Each feasible leaf result is a bounded-reserve, independently "
            "verified progress option that can replace that leaf in the "
            "audited outer control. A new general bound requires every leaf "
            "failing the target weights to close."
        ),
    }
    rendered = json.dumps(report, indent=2, sort_keys=True)
    (args.output_dir / "report.json").write_text(
        rendered + "\n", encoding="utf-8"
    )
    print(rendered)
    return 0 if overall == "closed" else 1


if __name__ == "__main__":
    raise SystemExit(main())