#!/usr/bin/env python3
"""Cross-check endpoint-anonymized symbolic actions on a bounded frontier.

The searcher and certificate verifier intentionally implement anonymous flip
junctions separately. This tool walks a reachable state frontier and requires
exact successor and drop agreement for every generated action. The concrete
checker in ``xval_anonymized_reveal_game.py`` covers the separate question of
whether these symbolic successors over-approximate all small concrete stacks.
"""

from __future__ import annotations

import argparse
import json
from collections import Counter, deque

import anonymized_reveal_game as ar
import reveal_game as rg
import verify_anonymized_reveal_game as av
from cyclic_cases import Case, _expand_at, case_key, roots


def outcome_map(outcomes) -> dict[tuple, int]:
    return {case_key(outcome.case): outcome.drop for outcome in outcomes}


def derived_map(
    case: Case, action: rg.Action, weights: rg.Weights
) -> dict[tuple, int]:
    if action.kind == "flip":
        derived = av.derive_flip(
            case,
            action.argument,
            weights.singleton,
            weights.block,
            weights.scale,
        )
        if derived is None:
            raise AssertionError("enumerated flip is a symbolic no-op")
    elif action.kind == "observe":
        derived = {
            case_key(child): (child, 0)
            for child in _expand_at(case, action.argument)
        }
    elif action.kind == "forget":
        derived = av.derive_forget(case, action.argument)
    elif action.kind == "anonymize":
        derived = av.derive_forget(case, -action.argument - 1)
    else:
        raise AssertionError(f"unknown action kind {action.kind}")
    return {key: value[1] for key, value in derived.items()}


def check(
    weights: rg.Weights,
    token_cap: int,
    depth: int,
    state_cap: int,
) -> dict[str, object]:
    queue = deque((root, 0) for root in roots())
    seen = {case_key(root): root for root in roots()}
    action_counts: Counter[str] = Counter()
    comparisons = 0

    while queue:
        case, level = queue.popleft()
        actions = ar.enumerate_actions(case, weights, token_cap)
        for action in actions:
            expected_cost = (
                weights.flip_charge()
                if action.kind == "flip"
                else weights.micro_charge()
            )
            if action.cost != expected_cost:
                raise AssertionError(
                    f"{action.label()}: cost {action.cost}, "
                    f"expected {expected_cost}"
                )
            generated = outcome_map(action.outcomes)
            independent = derived_map(case, action, weights)
            if generated != independent:
                missing = sorted(set(independent) - set(generated))
                extra = sorted(set(generated) - set(independent))
                wrong_drop = sum(
                    generated[key] != independent[key]
                    for key in set(generated) & set(independent)
                )
                raise AssertionError(
                    f"{action.label()} mismatch: "
                    f"missing={len(missing)} extra={len(extra)} "
                    f"wrong_drop={wrong_drop}"
                )
            comparisons += 1
            action_counts[action.kind] += 1

            if level >= depth or len(seen) >= state_cap:
                continue
            for outcome in action.outcomes:
                key = case_key(outcome.case)
                if key in seen:
                    continue
                seen[key] = outcome.case
                queue.append((outcome.case, level + 1))
                if len(seen) >= state_cap:
                    break

    return {
        "states": len(seen),
        "actions_compared": comparisons,
        "action_counts": dict(sorted(action_counts.items())),
        "max_depth": depth,
        "state_cap": state_cap,
    }


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--singleton", type=int, default=5)
    parser.add_argument("--block", type=int, default=6)
    parser.add_argument("--flip-cost", type=int, default=3)
    parser.add_argument("--scale", type=int, default=64)
    parser.add_argument("--token-cap", type=int, default=4)
    parser.add_argument("--depth", type=int, default=4)
    parser.add_argument("--state-cap", type=int, default=5_000)
    args = parser.parse_args()

    weights = rg.Weights(
        args.singleton,
        args.block,
        args.flip_cost,
        args.scale,
    )
    weights.validate()
    report = check(weights, args.token_cap, args.depth, args.state_cap)
    print(json.dumps(report, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
