#!/usr/bin/env python3
"""Descend the ratio ladder for the reveal game at a fixed token cap.

For each target ratio ``A/c`` in descending order, try several block weights
``B``; the ratio is closed as soon as one ``B`` yields a feasible game. Stop
after ``--patience`` consecutive ratios close nowhere. Feasible solves are
fast; infeasible ones pay the divergence-detection cost, so descending order
does the cheap work first and the frontier is crossed only patience times.

Writes one JSON line per attempt, and for every newly closed ratio optionally
emits the certificate for the best (first feasible) weights.
"""

from __future__ import annotations

import argparse
import json
import time
from pathlib import Path

from reveal_game import Weights, generate, reachable_under_policy, roots, solve, write_certificate

LADDER: list[tuple[int, int]] = [
    (3, 1),
    (8, 3),
    (5, 2),
    (12, 5),
    (7, 3),
    (9, 4),
    (11, 5),
    (13, 6),
    (15, 7),
    (17, 8),
    (19, 9),
    (21, 10),
    (25, 12),
    (31, 15),
    (41, 20),
    (61, 30),
    (13, 7),
    (9, 5),
    (7, 4),
    (12, 7),
    (5, 3),
    (23, 14),
    (18, 11),
    (13, 8),
    (8, 5),
]


def block_choices(singleton: int) -> list[int]:
    raw = {
        singleton,
        (4 * singleton) // 3,
        (3 * singleton) // 2,
        (7 * singleton) // 4,
        2 * singleton - 1,
        2 * singleton,
    }
    return sorted(value for value in raw if 0 < value <= 2 * singleton)


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--token-cap", type=int, required=True)
    parser.add_argument("--credit-cap", type=int, default=64)
    parser.add_argument("--state-cap", type=int, default=5_000_000)
    parser.add_argument("--patience", type=int, default=2)
    parser.add_argument("--log", required=True)
    parser.add_argument("--certificate-dir")
    args = parser.parse_args()

    log_path = Path(args.log)
    misses = 0
    with log_path.open("a") as log:
        for singleton, flip_cost in LADDER:
            ratio = singleton / flip_cost
            closed_with: int | None = None
            for block in block_choices(singleton):
                weights = Weights(singleton, block, flip_cost)
                begin = time.time()
                game = generate(weights, args.token_cap, args.state_cap)
                generated = time.time()
                measure, policy = solve(game, args.credit_cap * weights.flip_charge())
                root_ids = [game.state_id(root) for root in roots()]
                feasible = all(measure[name] is not None for name in root_ids)
                record = {
                    "singleton": singleton,
                    "block": block,
                    "flip_cost": flip_cost,
                    "ratio": round(ratio, 5),
                    "token_cap": args.token_cap,
                    "states": len(game.states),
                    "feasible": feasible,
                    "root_credits": {name: measure[name] for name in root_ids},
                    "generate_seconds": round(generated - begin, 1),
                    "solve_seconds": round(time.time() - generated, 1),
                }
                log.write(json.dumps(record, sort_keys=True) + "\n")
                log.flush()
                print(json.dumps(record, sort_keys=True), flush=True)
                if feasible:
                    closed_with = block
                    if args.certificate_dir:
                        reachable = reachable_under_policy(game, policy)
                        target = (
                            Path(args.certificate_dir)
                            / f"reveal_{singleton}_{flip_cost}_cap{args.token_cap}.tsv"
                        )
                        write_certificate(target, game, measure, policy, reachable)
                    break
            if closed_with is None:
                misses += 1
                if misses >= args.patience:
                    print(
                        json.dumps(
                            {"stopped": True, "after_ratio": round(ratio, 5)}
                        ),
                        flush=True,
                    )
                    break
            else:
                misses = 0
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
