#!/usr/bin/env python3
"""Cross-validate the compiled reveal-game core against the Python semantics.

Drives ``./reveal_core xval`` over every state of a full Python-generated
game and requires the action sets to match exactly: same actions, same
outcome case keys, same drops, same costs. Any mismatch prints both sides
and fails. This is contract item 2 of reveal_core_spec.md.
"""

from __future__ import annotations

import argparse
import subprocess
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

from cyclic_cases import Case, canonical, case_key, format_edges, format_tokens
import reveal_game as rg


def case_text(case: Case) -> str:
    return (
        f"{format_tokens(case.tokens)}|{format_edges(case.edges)}|"
        f"{'cycle' if case.cycle else ''}"
    )


def parse_core_case(text: str) -> Case:
    tokens_text, edges_text, marker = text.split("|")
    tokens = tuple(
        None if item == "g" else tuple(map(int, item.split(",")))
        for item in tokens_text.split(";")
    )
    edges = frozenset(
        (min(a, b), max(a, b))
        for a, b in (
            map(int, item.split("-")) for item in edges_text.split(",") if item
        )
    )
    return canonical(Case(tokens, edges, marker == "cycle"))


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--binary", default="./reveal_core")
    parser.add_argument("--singleton", type=int, default=9)
    parser.add_argument("--block", type=int, default=12)
    parser.add_argument("--flip-cost", type=int, default=5)
    parser.add_argument("--token-cap", type=int, default=3)
    parser.add_argument("--limit", type=int, default=0, help="0 = all states")
    args = parser.parse_args()

    weights = rg.Weights(args.singleton, args.block, args.flip_cost)
    game = rg.generate(weights, args.token_cap, 5_000_000)
    process = subprocess.Popen(
        [args.binary, "xval"],
        stdin=subprocess.PIPE,
        stdout=subprocess.PIPE,
        text=True,
        bufsize=1,
    )
    assert process.stdin and process.stdout

    checked = 0
    mismatches = 0
    for name, case in game.states.items():
        if args.limit and checked >= args.limit:
            break
        process.stdin.write(
            f"enum {weights.singleton} {weights.block} {weights.flip_cost} "
            f"{args.token_cap} {case_text(case)}\n"
        )
        process.stdin.flush()
        header = process.stdout.readline().strip()
        if not header.startswith("ACTIONS"):
            raise RuntimeError(f"protocol error on {name}: {header}")
        count = int(header.split()[1])
        core_actions: dict[str, tuple[int, dict[tuple, int]]] = {}
        for _ in range(count):
            line = process.stdout.readline().strip()
            parts = line.split(" ")
            label = parts[0]
            cost = int(parts[1])
            outcomes: dict[tuple, int] = {}
            for chunk in parts[2:]:
                text, drop = chunk.rsplit("=", 1)
                outcomes[case_key(parse_core_case(text))] = int(drop)
            core_actions[label] = (cost, outcomes)
        end = process.stdout.readline().strip()
        if end != "END":
            raise RuntimeError(f"protocol error on {name}: {end}")

        python_actions: dict[str, tuple[int, dict[tuple, int]]] = {}
        for action in game.actions[name]:
            outcomes = {
                case_key(outcome.case): outcome.drop for outcome in action.outcomes
            }
            python_actions[action.label()] = (action.cost, outcomes)

        if core_actions != python_actions:
            mismatches += 1
            print(f"MISMATCH at {name}: {case_text(case)}")
            only_core = set(core_actions) - set(python_actions)
            only_python = set(python_actions) - set(core_actions)
            if only_core:
                print("  actions only in core:", sorted(only_core))
            if only_python:
                print("  actions only in python:", sorted(only_python))
            for label in sorted(set(core_actions) & set(python_actions)):
                if core_actions[label] != python_actions[label]:
                    print(f"  differs on {label}:")
                    print(f"    core:   {core_actions[label]}")
                    print(f"    python: {python_actions[label]}")
            if mismatches >= 5:
                break
        checked += 1

    process.stdin.write("quit\n")
    process.stdin.flush()
    process.wait()
    print(f"checked {checked} states, mismatches {mismatches}")
    return 0 if mismatches == 0 else 1


if __name__ == "__main__":
    raise SystemExit(main())
