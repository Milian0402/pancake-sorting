#!/usr/bin/env python3
"""Drive endpoint-aware policy search from exact failures of the 18/11 control.

The published tree remains the universal control. This program does not start
from the generic reveal-game roots. It translates only selected published leaf
states, installs endpoint-anonymization semantics, and asks whether one closed
policy covers every selected leaf.

The run is parity-first. Unless explicitly disabled, the selected roots must
first close at the published weights (18,24,11). A lower target is attempted
only after parity. Search output is not trusted: feasible policies are replayed
by the independent anonymous verifier and then analyzed under clean recurrent
cycle accounting, where zero-flip termination is checked separately.
"""

from __future__ import annotations

import argparse
import csv
import json
import sys
from collections import deque
from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path
from typing import Callable, Sequence

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))

import anonymized_reveal_game as anonymous  # noqa: E402

# Install before importing lazy_reveal_game: it imports enumerate_actions by
# value, so import order is part of the reference implementation contract.
anonymous.install()

from cyclic_cases import (  # noqa: E402
    ANON,
    Case as SymbolicCase,
    canonical,
    edge,
)
from lazy_reveal_game import LazySolver  # noqa: E402
from one_shot_record_assault import coefficient, run_control_checks  # noqa: E402
from record_cycle_model import parse_certificate as parse_policy_certificate  # noqa: E402
from record_cycle_optimize import analyze_policy, report_json  # noqa: E402
from reveal_game import Weights, is_sink, write_certificate  # noqa: E402
from verify_anonymized_reveal_game import verify as verify_anonymous  # noqa: E402
from verify_published_certificate import (  # noqa: E402
    Case as PublishedCase,
    parse_certificate,
    read_certificate,
)

CONTROL_WEIGHTS = (18, 24, 11)
DEFAULT_LEAF = "8-1b-e-b"


class CleanWeights(Weights):
    """Reveal-game weights with symbolic bookkeeping priced at exactly zero.

    Physical reversals retain the ordinary scaled charge. Observation,
    whole-token forgetting, and endpoint anonymization are logical actions and
    are paid by a separate termination certificate rather than by perturbing
    the flip potential. This is the accounting used by the recurrent-cycle
    verifier and is essential at the zero-slack 18/11 control.
    """

    def micro_charge(self) -> int:
        return 0


class NoTerminatingPolicy(RuntimeError):
    """The energy-feasible region has no policy without a zero-flip stall."""

    def __init__(self, missing_roots: Sequence[str]) -> None:
        self.missing_roots = tuple(missing_roots)
        super().__init__(
            "no clean terminating policy for roots: "
            + ", ".join(self.missing_roots)
        )


@dataclass(frozen=True)
class SearchConfig:
    singleton: int
    block: int
    flip_cost: int
    token_cap: int
    credit_cap_flips: int
    explore_budget: int
    batch: int

    @property
    def ratio(self) -> Fraction:
        return coefficient(self.singleton, self.block, self.flip_cost)

    def weights(self) -> Weights:
        weights = CleanWeights(self.singleton, self.block, self.flip_cost)
        weights.validate()
        return weights


@dataclass(frozen=True)
class PolicyRun:
    verdict: str
    states: int
    root_high: tuple[int, ...]
    root_low: tuple[int, ...]
    certificate: str | None
    verifier: dict[str, object] | None
    cycle_report: dict[str, object] | None


def _state_objects(state: str) -> list[str]:
    return state.replace("|", " ").split()


def _exposed_left(obj: str) -> str | None:
    return obj[0] if obj and obj[0].isupper() else None


def _exposed_right(obj: str) -> str | None:
    return obj[-1] if obj and obj[-1].isupper() else None


def translate_published_leaf(state: str) -> SymbolicCase:
    """Translate one fully refined published leaf into endpoint-aware tokens.

    Missing block ends become independent ``ANON`` occurrences. Consecutive
    published letters declare target adjacencies, except when the two letters
    are already the exposed ends of the same block object.
    """
    objects = _state_objects(state)
    letter_ids: dict[str, int] = {}
    next_id = 0
    tokens = []
    block_end_pairs: set[tuple[str, str]] = set()

    def id_for(letter: str) -> int:
        nonlocal next_id
        if letter not in letter_ids:
            letter_ids[letter] = next_id
            next_id += 1
        return letter_ids[letter]

    for obj in objects:
        if obj == "_":
            tokens.append(None)
            continue
        if "*" in obj:
            raise ValueError(
                "the induction-marker leaf is not a physical context root"
            )
        letters = [character for character in obj if character.isupper()]
        if "~" not in obj:
            if len(letters) != 1 or len(obj) != 1:
                raise ValueError(f"unsupported singleton object {obj!r}")
            endpoint = id_for(letters[0])
            tokens.append((endpoint, endpoint))
            continue

        left_letter = _exposed_left(obj)
        right_letter = _exposed_right(obj)
        left = ANON if left_letter is None else id_for(left_letter)
        right = ANON if right_letter is None else id_for(right_letter)
        tokens.append((left, right))
        if left_letter is not None and right_letter is not None:
            block_end_pairs.add(tuple(sorted((left_letter, right_letter))))

    declared = set()
    for letter, endpoint in letter_ids.items():
        successor = chr(ord(letter) + 1)
        if successor not in letter_ids:
            continue
        pair = tuple(sorted((letter, successor)))
        if pair in block_end_pairs:
            continue
        declared.add(edge(endpoint, letter_ids[successor]))
    return canonical(SymbolicCase(tuple(tokens), frozenset(declared), False))


def read_published_cases() -> dict[str, PublishedCase]:
    path = ROOT.parent / "case-tree" / "data" / "published_18_11_certificate.txt.gz"
    cases = parse_certificate(read_certificate(path).decode("ascii"))
    return {case.name: case for case in cases}


def leaf_names_from_results(path: Path, statuses: set[str]) -> list[str]:
    names: list[str] = []
    with path.open(newline="", encoding="utf-8") as handle:
        reader = csv.DictReader(handle, delimiter="\t")
        if reader.fieldnames is None or not {"name", "status"}.issubset(
            reader.fieldnames
        ):
            raise ValueError(
                f"unexpected one-shot result header: {reader.fieldnames}"
            )
        for row in reader:
            if row["status"] in statuses:
                names.append(row["name"])
    return names


def selected_leaf_names(
    explicit: Sequence[str],
    results: Path | None,
    statuses: set[str],
) -> list[str]:
    names = list(explicit)
    if results is not None:
        names.extend(leaf_names_from_results(results, statuses))
    if not names:
        names.append(DEFAULT_LEAF)
    return list(dict.fromkeys(names))


def make_solver(roots: Sequence[SymbolicCase], config: SearchConfig) -> LazySolver:
    weights = config.weights()
    solver = LazySolver(
        weights,
        config.token_cap,
        config.credit_cap_flips * weights.flip_charge(),
    )

    # LazySolver creates the two generic universal roots in its constructor.
    # This assault is deliberately leaf-scoped, so retire those roots before
    # installing the exact control failures as the only entry states.
    old_roots = tuple(solver.root_ids)
    terminal = weights.terminal_credit()
    for root in old_roots:
        solver.sink[root] = True
        solver.high[root] = terminal
        solver.low[root] = terminal

    custom_roots = []
    for root_case in roots:
        root = solver.intern(root_case)
        if root in old_roots:
            solver.sink[root] = is_sink(root_case)
            solver.high[root] = terminal if solver.sink[root] else solver.top
            solver.low[root] = terminal if solver.sink[root] else 0
        custom_roots.append(root)
    solver.root_ids = custom_roots
    return solver


def _action_targets(game, action) -> tuple[str, ...]:
    return tuple(game.state_id(outcome.case) for outcome in action.outcomes)


def _required_credit(game, measure, action) -> int | None:
    """Return the least source credit for one action, or None if it exits.

    ``measure`` is the clean high solution. An action is admissible at a state
    precisely when this value does not exceed that state's retained credit.
    """
    worst = 0
    for outcome in action.outcomes:
        target = game.state_id(outcome.case)
        target_credit = measure.get(target)
        if target_credit is None:
            return None
        need = target_credit - (outcome.drop - action.cost)
        worst = max(worst, need)
    return max(0, worst)


def select_terminating_policy(
    game,
    measure: dict[str, int | None],
    roots: Sequence[str],
    *,
    sink_test: Callable[[object], bool] = is_sink,
) -> tuple[dict[str, str], dict[str, int]]:
    """Choose an energy-feasible policy with no all-bookkeeping cycle.

    Clean accounting prices only physical reversals, so ordinary energy-game
    lifting may certify a zero-cost observation loop. We solve the resulting
    adversarial Buchi condition directly. At the outer fixed point a state is
    retained only if it can choose an admissible action whose every outcome
    remains retained. Inside that set, rank zero consists of sinks and states
    that can take a physical flip; higher layers use a zero-flip action whose
    every outcome has lower rank. Therefore every infinite selected play takes
    physical flips infinitely often, and every finite zero-flip stretch is
    certified by a strictly decreasing integer rank.
    """
    finite = {name for name, value in measure.items() if value is not None}
    sinks = {name for name in finite if sink_test(game.states[name])}

    admissible: dict[str, list[tuple[object, tuple[str, ...], int]]] = {}
    for name in sorted(finite - sinks):
        source_credit = measure[name]
        assert source_credit is not None
        options = []
        for action in game.actions[name]:
            need = _required_credit(game, measure, action)
            if need is None or need > source_credit:
                continue
            options.append((action, _action_targets(game, action), need))
        admissible[name] = options

    candidate = set(finite)
    final_rank: dict[str, int] = {}
    while True:
        rank = {name: 0 for name in sinks if name in candidate}

        # A physical action resets the bookkeeping rank. It is usable only if
        # every adversarial successor remains inside the current winning set.
        for name in sorted(candidate - sinks):
            if any(
                action.flips and set(targets) <= candidate
                for action, targets, _need in admissible.get(name, [])
            ):
                rank[name] = 0

        changed = True
        while changed:
            changed = False
            for name in sorted(candidate - rank.keys()):
                choices = [
                    targets
                    for action, targets, _need in admissible.get(name, [])
                    if not action.flips
                    and all(target in rank for target in targets)
                ]
                if not choices:
                    continue
                rank[name] = 1 + min(
                    max((rank[target] for target in targets), default=-1)
                    for targets in choices
                )
                changed = True

        winning = set(rank)
        if winning == candidate:
            final_rank = rank
            break
        candidate = winning

    missing = [root for root in roots if root not in final_rank]
    if missing:
        raise NoTerminatingPolicy(missing)

    policy: dict[str, str] = {}
    for name in sorted(candidate - sinks):
        state_rank = final_rank[name]
        if state_rank == 0:
            choices = [
                (need, len(targets), action.label(), action)
                for action, targets, need in admissible.get(name, [])
                if action.flips and set(targets) <= candidate
            ]
        else:
            choices = [
                (
                    max((final_rank[target] for target in targets), default=-1),
                    need,
                    action.label(),
                    action,
                )
                for action, targets, need in admissible.get(name, [])
                if not action.flips
                and all(
                    target in final_rank
                    and final_rank[target] < state_rank
                    for target in targets
                )
            ]
        if not choices:
            raise AssertionError(
                f"{name}: rank {state_rank} has no witness action"
            )
        policy[name] = min(choices, key=lambda item: item[:-1])[-1].label()

    return policy, final_rank


def reachable_from_custom_roots(
    solver: LazySolver,
    game,
    policy: dict[str, str],
) -> set[str]:
    names = [f"s{root}" for root in solver.root_ids]
    seen: set[str] = set()
    queue = deque(names)
    while queue:
        name = queue.popleft()
        if name in seen:
            continue
        seen.add(name)
        case = game.states[name]
        if is_sink(case):
            continue
        label = policy.get(name)
        if label is None:
            raise AssertionError(f"{name}: reachable open state lacks a policy")
        selected = [
            action for action in game.actions[name] if action.label() == label
        ]
        if len(selected) != 1:
            raise AssertionError(
                f"{name}: policy action {label!r} is not unique"
            )
        for outcome in selected[0].outcomes:
            queue.append(game.state_id(outcome.case))
    return seen


def materialize_policy(
    solver: LazySolver,
    config: SearchConfig,
    output_dir: Path,
    label: str,
) -> tuple[str, dict[str, object], dict[str, object]]:
    game, measure, _greedy_policy = solver.as_game()
    root_names = [f"s{root}" for root in solver.root_ids]
    policy, zero_flip_rank = select_terminating_policy(
        game, measure, root_names
    )
    reachable = reachable_from_custom_roots(solver, game, policy)
    certificate = output_dir / f"{label}.tsv"
    write_certificate(certificate, game, measure, policy, reachable)

    weights = config.weights()
    required_roots = [solver.cases[root] for root in solver.root_ids]
    verification = verify_anonymous(
        certificate,
        config.singleton,
        config.block,
        config.flip_cost,
        weights.scale,
        solver.credit_cap,
        clean=True,
        required_roots=required_roots,
    )

    vertices, edges = parse_policy_certificate(
        certificate,
        singleton=config.singleton,
        block=config.block,
        flip_cost=config.flip_cost,
        scale=weights.scale,
    )
    analysis = analyze_policy(
        vertices,
        edges,
        singleton=config.singleton,
        block=config.block,
        flip_cost=config.flip_cost,
    )
    cycles = report_json(
        vertices,
        edges,
        analysis,
        singleton=config.singleton,
        block=config.block,
        flip_cost=config.flip_cost,
    )
    cycles["selected_zero_flip_rank"] = {
        name: zero_flip_rank[name]
        for name in sorted(reachable)
        if name in zero_flip_rank
    }
    (output_dir / f"{label}.cycles.json").write_text(
        json.dumps(cycles, indent=2, sort_keys=True) + "\n",
        encoding="utf-8",
    )
    return str(certificate), verification, cycles


def run_policy(
    roots: Sequence[SymbolicCase],
    config: SearchConfig,
    output_dir: Path,
    label: str,
) -> PolicyRun:
    solver = make_solver(roots, config)
    verdict = solver.run(config.explore_budget, config.batch)
    solver.solve_high()

    certificate = None
    verification = None
    cycles = None
    if verdict == "feasible" and solver.feasible_high():
        try:
            certificate, verification, cycles = materialize_policy(
                solver, config, output_dir, label
            )
        except NoTerminatingPolicy as error:
            verdict = "zero_flip_cycle"
            cycles = {
                "termination": {
                    "zero_flip_acyclic": False,
                    "unranked_roots": list(error.missing_roots),
                }
            }
        else:
            zero_flip_ok = bool(
                cycles.get("termination", {}).get(
                    "zero_flip_acyclic", False
                )
            )
            if not zero_flip_ok:
                verdict = "zero_flip_cycle"
    elif verdict == "feasible":
        verdict = "inconsistent_feasible_verdict"

    return PolicyRun(
        verdict=verdict,
        states=len(solver.cases),
        root_high=tuple(solver.high[root] for root in solver.root_ids),
        root_low=tuple(solver.low[root] for root in solver.root_ids),
        certificate=certificate,
        verifier=verification,
        cycle_report=cycles,
    )


def run_to_json(run: PolicyRun) -> dict[str, object]:
    return {
        "verdict": run.verdict,
        "states": run.states,
        "root_high": list(run.root_high),
        "root_low": list(run.root_low),
        "certificate": run.certificate,
        "independent_verifier": run.verifier,
        "cycle_report": run.cycle_report,
    }


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--leaf", action="append", default=[])
    parser.add_argument("--one-shot-results", type=Path)
    parser.add_argument(
        "--statuses",
        default="holds,resource_limit",
        help="comma-separated statuses selected from --one-shot-results",
    )
    parser.add_argument("--singleton", type=int, default=13)
    parser.add_argument("--block", type=int, default=18)
    parser.add_argument("--flip-cost", type=int, default=8)
    parser.add_argument("--token-cap", type=int, default=12)
    parser.add_argument("--credit-cap-flips", type=int, default=64)
    parser.add_argument("--parity-explore-budget", type=int, default=250_000)
    parser.add_argument("--target-explore-budget", type=int, default=2_000_000)
    parser.add_argument("--batch", type=int, default=2048)
    parser.add_argument(
        "--output-dir",
        type=Path,
        default=ROOT / "data" / "context_control",
    )
    parser.add_argument("--skip-control-checks", action="store_true")
    parser.add_argument("--skip-parity", action="store_true")
    args = parser.parse_args()

    if not args.skip_control_checks:
        run_control_checks()

    statuses = {item for item in args.statuses.split(",") if item}
    names = selected_leaf_names(args.leaf, args.one_shot_results, statuses)
    published = read_published_cases()
    missing = [name for name in names if name not in published]
    if missing:
        parser.error(f"unknown published leaves: {missing}")

    roots = [
        translate_published_leaf(published[name].states[0]) for name in names
    ]
    args.output_dir.mkdir(parents=True, exist_ok=True)

    parity_run = None
    if not args.skip_parity:
        parity_config = SearchConfig(
            *CONTROL_WEIGHTS,
            token_cap=args.token_cap,
            credit_cap_flips=args.credit_cap_flips,
            explore_budget=args.parity_explore_budget,
            batch=args.batch,
        )
        parity_run = run_policy(
            roots,
            parity_config,
            args.output_dir,
            "control_18_11",
        )
        if parity_run.verdict != "feasible":
            report = {
                "leaves": names,
                "control": run_to_json(parity_run),
                "target": None,
                "verdict": "control_parity_not_reached",
                "meaning": (
                    "The endpoint-aware controller did not yet reproduce the "
                    "published control on these roots. No lower-ratio result "
                    "was attempted or inferred."
                ),
            }
            rendered = json.dumps(report, indent=2, sort_keys=True)
            (args.output_dir / "report.json").write_text(
                rendered + "\n", encoding="utf-8"
            )
            print(rendered)
            return 1

    target_config = SearchConfig(
        args.singleton,
        args.block,
        args.flip_cost,
        token_cap=args.token_cap,
        credit_cap_flips=args.credit_cap_flips,
        explore_budget=args.target_explore_budget,
        batch=args.batch,
    )
    target_run = run_policy(
        roots,
        target_config,
        args.output_dir,
        "target",
    )

    if target_run.verdict == "feasible":
        verdict = "leaf_context_policy_closed"
    elif target_run.verdict == "infeasible":
        verdict = "context_language_refuted_at_cap"
    else:
        verdict = "context_frontier_unresolved"

    report = {
        "leaves": names,
        "control": None if parity_run is None else run_to_json(parity_run),
        "target": {
            "weights": [args.singleton, args.block, args.flip_cost],
            "coefficient": str(target_config.ratio),
            "beats_18_11": target_config.ratio < Fraction(18, 11),
            **run_to_json(target_run),
        },
        "verdict": verdict,
        "accounting": (
            "physical flips are priced by the target potential; observe, "
            "forget, and anonymize actions cost zero and require a separate "
            "zero-flip termination certificate"
        ),
        "scope": (
            "A closed result covers only the selected control leaves. It "
            "becomes a new general bound only after the resulting options are "
            "substituted into every corresponding leaf of the verified tree."
        ),
    }
    rendered = json.dumps(report, indent=2, sort_keys=True)
    (args.output_dir / "report.json").write_text(
        rendered + "\n", encoding="utf-8"
    )
    print(rendered)
    return 0 if target_run.verdict == "feasible" else 1


if __name__ == "__main__":
    raise SystemExit(main())