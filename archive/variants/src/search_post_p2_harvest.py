#!/usr/bin/env python3
"""Search post-macro continuations for every near-record deficient leaf.

This is a discovery audit, not a proof. It treats each underscore as one opaque
object and searches only cuts at symbolic object boundaries. Positive rows must
later pass the independent gap/attachment verifier before use in a theorem.
"""
from __future__ import annotations

import argparse
import csv
import gzip
import json
import re
from collections import Counter, deque
from dataclasses import dataclass
from pathlib import Path
from typing import Iterable

HEADING = re.compile(r"^\(([^)]+)\)$")
SCORE = re.compile(
    r"^b:\s*(-?\d+)\s+s:\s*(-?\d+)\s+f:\s*(\d+)\s+score:\s*(-?\d+)/11$"
)
SINGLETON_WEIGHT = 1799
BLOCK_WEIGHT = 2395
FLIP_COST = 1100


@dataclass(frozen=True, slots=True)
class Case:
    name: str
    states: tuple[str, ...]
    delta_blocks: int
    delta_singletons: int
    flips: int

    @property
    def target_score(self) -> int:
        return (
            BLOCK_WEIGHT * self.delta_blocks
            + SINGLETON_WEIGHT * self.delta_singletons
            + FLIP_COST * self.flips
        )


@dataclass(frozen=True, slots=True)
class SearchResult:
    cuts: tuple[int, ...]
    gain: int
    final: tuple[str, ...]
    explored: int


def parse_certificate(text: str) -> tuple[Case, ...]:
    lines = text.splitlines()
    cases: list[Case] = []
    index = 0
    while index < len(lines):
        if not lines[index].strip():
            index += 1
            continue
        heading = HEADING.fullmatch(lines[index].strip())
        if heading is None:
            raise ValueError(f"line {index + 1}: malformed heading")
        name = heading.group(1)
        index += 1
        states: list[str] = []
        while index < len(lines) and SCORE.fullmatch(lines[index].strip()) is None:
            states.append(lines[index].rstrip())
            index += 1
        if index >= len(lines):
            raise ValueError(f"{name}: missing score line")
        match = SCORE.fullmatch(lines[index].strip())
        assert match is not None
        delta_blocks, delta_singletons, flips, _published_score = map(
            int, match.groups()
        )
        index += 1
        if len(states) != flips + 1:
            raise ValueError(f"{name}: state count does not match flips")
        cases.append(
            Case(
                name,
                tuple(states),
                delta_blocks,
                delta_singletons,
                flips,
            )
        )
    return tuple(cases)


def objects(state: str) -> tuple[str, ...]:
    return tuple(state.replace("|", " ").split())


def endpoint(token: str, side: int) -> str:
    if token == "_":
        return ""
    sequence: Iterable[str] = token if side == 0 else reversed(token)
    for character in sequence:
        if character.isupper():
            return character
    return ""


def target_adjacent(left: str, right: str) -> bool:
    return bool(left and right and abs(ord(left) - ord(right)) == 1)


def reverse_object(token: str) -> str:
    return token if token == "_" else token[::-1]


def contract(state: Iterable[str]) -> tuple[str, ...]:
    collapsed: list[str] = []
    for token in state:
        if token != "_" and collapsed and collapsed[-1] != "_":
            left = collapsed[-1]
            if target_adjacent(endpoint(left, 1), endpoint(token, 0)):
                collapsed[-1] = left + "~" + token
                continue
        collapsed.append(token)
    return tuple(collapsed)


def flip(state: tuple[str, ...], cut: int) -> tuple[str, ...]:
    if cut < 1 or cut > len(state):
        raise ValueError("cut outside symbolic state")
    return contract(
        [reverse_object(token) for token in reversed(state[:cut])] + list(state[cut:])
    )


def run_counts(state: tuple[str, ...]) -> tuple[int, int]:
    singletons = blocks = 0
    for token in state:
        if token == "_":
            continue
        if "~" in token:
            blocks += 1
        else:
            singletons += 1
    return singletons, blocks


def continuation_gain(initial: tuple[str, ...], final: tuple[str, ...], depth: int) -> int:
    initial_singletons, initial_blocks = run_counts(initial)
    final_singletons, final_blocks = run_counts(final)
    return (
        SINGLETON_WEIGHT * (initial_singletons - final_singletons)
        + BLOCK_WEIGHT * (initial_blocks - final_blocks)
        - FLIP_COST * depth
    )


def shortest_paying_continuation(
    initial: tuple[str, ...], debt: int, maximum_depth: int
) -> SearchResult | None:
    start = contract(initial)
    queue = deque([(start, ())])
    seen = {start: 0}
    explored = 0
    while queue:
        state, cuts = queue.popleft()
        explored += 1
        if cuts:
            gain = continuation_gain(start, state, len(cuts))
            if gain >= debt:
                return SearchResult(cuts, gain, state, explored)
        if len(cuts) == maximum_depth:
            continue
        for cut in range(1, len(state) + 1):
            following = flip(state, cut)
            if following == state:
                continue
            depth = len(cuts) + 1
            if seen.get(following, maximum_depth + 1) <= depth:
                continue
            seen[following] = depth
            queue.append((following, cuts + (cut,)))
    return None


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument(
        "--certificate",
        type=Path,
        default=Path(__file__).resolve().parents[2] / "case-tree" / "data" / "published_18_11_certificate.txt.gz",
    )
    parser.add_argument("--maximum-depth", type=int, default=8)
    parser.add_argument("--results", type=Path, required=True)
    parser.add_argument("--summary", type=Path, required=True)
    args = parser.parse_args()

    with gzip.open(args.certificate, "rt", encoding="ascii") as handle:
        cases = parse_certificate(handle.read())
    deficient = tuple(case for case in cases if case.target_score > 0)
    if len(cases) != 2296 or len(deficient) != 308:
        raise AssertionError((len(cases), len(deficient)))

    rows: list[dict[str, object]] = []
    depth_counts: Counter[int] = Counter()
    debt_counts: Counter[int] = Counter()
    unresolved: list[str] = []
    minimum_margin: int | None = None
    for index, case in enumerate(deficient, 1):
        debt = case.target_score
        debt_counts[debt] += 1
        result = shortest_paying_continuation(
            objects(case.states[-1]), debt, args.maximum_depth
        )
        if result is None:
            unresolved.append(case.name)
            rows.append(
                {
                    "case": case.name,
                    "debt": debt,
                    "status": "unresolved",
                    "depth": "",
                    "cuts": "",
                    "continuation_gain": "",
                    "net_margin": "",
                    "explored": "",
                    "initial_state": case.states[-1],
                    "final_objects": "",
                }
            )
        else:
            margin = result.gain - debt
            minimum_margin = margin if minimum_margin is None else min(minimum_margin, margin)
            depth_counts[len(result.cuts)] += 1
            rows.append(
                {
                    "case": case.name,
                    "debt": debt,
                    "status": "candidate",
                    "depth": len(result.cuts),
                    "cuts": ",".join(map(str, result.cuts)),
                    "continuation_gain": result.gain,
                    "net_margin": margin,
                    "explored": result.explored,
                    "initial_state": case.states[-1],
                    "final_objects": " ".join(result.final),
                }
            )
        if index % 25 == 0:
            print(
                f"processed={index} candidates={index-len(unresolved)} "
                f"unresolved={len(unresolved)}",
                flush=True,
            )

    args.results.parent.mkdir(parents=True, exist_ok=True)
    with args.results.open("w", newline="", encoding="utf-8") as handle:
        writer = csv.DictWriter(
            handle,
            fieldnames=list(rows[0]),
            delimiter="\t",
            lineterminator="\n",
        )
        writer.writeheader()
        writer.writerows(rows)

    summary = {
        "status": "discovery-only",
        "proof_warning": (
            "Opaque-gap paths are candidates only. Every positive row still needs "
            "complete gap, attachment, successor and physical replay verification."
        ),
        "weights": {
            "singleton": SINGLETON_WEIGHT,
            "block": BLOCK_WEIGHT,
            "flip": FLIP_COST,
        },
        "maximum_depth": args.maximum_depth,
        "published_cases": len(cases),
        "deficient_cases": len(deficient),
        "candidate_cases": len(deficient) - len(unresolved),
        "unresolved_cases": len(unresolved),
        "debt_counts": {str(key): value for key, value in sorted(debt_counts.items())},
        "depth_counts": {str(key): value for key, value in sorted(depth_counts.items())},
        "minimum_candidate_net_margin": minimum_margin,
        "unresolved_names": unresolved,
    }
    args.summary.write_text(json.dumps(summary, indent=2, sort_keys=True) + "\n")
    print(json.dumps(summary, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
