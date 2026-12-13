#!/usr/bin/env python3
"""Search fixed committed-bond continuations for all near-record deficient exits.

This is a discovery/search program. A positive row is a concrete finite proof
witness once independently replayed. Negative rows are only called exact when
the proof-derived setup frontier is exhausted.

For a normalized exit with t tracked committed components and incoming debt d,
a word with m contracting flips and s noncontracting setup flips has

    gain <= m * (B-C) - s*C <= (t-1)*(B-C) - s*C.

Hence every paying word satisfies

    s <= floor(((t-1)*(B-C)-d)/C).

The search uses 0-1 shortest paths in setup-flip count. A contraction has cost
zero and a noncontracting reversal has cost one. The symbolic objects are
committed components; underscores are opaque gaps. Physical lifting is a
separate theorem supplied by the committed-bond branch.
"""
from __future__ import annotations

import argparse
import gzip
import heapq
import json
import re
import time
from collections import defaultdict
from dataclasses import dataclass
from functools import lru_cache
from pathlib import Path

A = 1799
B = 2395
C = 1100

HEADING = re.compile(r"^\(([^)]+)\)$")
SCORE = re.compile(
    r"^b:\s*(-?\d+)\s+s:\s*(-?\d+)\s+f:\s*(\d+)\s+score:\s*(-?\d+)/11$"
)

State = tuple[str, ...]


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
            B * self.delta_blocks
            + A * self.delta_singletons
            + C * self.flips
        )


def parse_cases(text: str) -> tuple[Case, ...]:
    lines = text.splitlines()
    rows: list[Case] = []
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
            raise ValueError(f"{name}: missing score")
        score = SCORE.fullmatch(lines[index].strip())
        assert score is not None
        delta_b, delta_s, flips, _ = map(int, score.groups())
        index += 1
        if len(states) != flips + 1:
            raise ValueError(f"{name}: state/flip mismatch")
        rows.append(Case(name, tuple(states), delta_b, delta_s, flips))
    return tuple(rows)


def objects(text: str) -> State:
    return tuple(text.replace("|", " ").split())


def endpoint(token: str, *, left: bool) -> str:
    if token == "_":
        return ""
    # A leading or trailing tilde is an anonymous exposed block end.  Scanning
    # inward for the first named letter would incorrectly make ``~A`` expose A
    # on both sides and can invent target-bond contractions.  Concatenated
    # tokens retain their true exposed endpoints at the two string boundaries.
    character = token[0] if left else token[-1]
    return character if character.isupper() else ""


def target_adjacent(left: str, right: str) -> bool:
    return bool(left and right and abs(ord(left) - ord(right)) == 1)


def reverse_object(token: str) -> str:
    return token if token == "_" else token[::-1]


def mergeable(left: str, right: str) -> bool:
    return (
        left != "_"
        and right != "_"
        and target_adjacent(
            endpoint(left, left=False),
            endpoint(right, left=True),
        )
    )


def merge(left: str, right: str) -> str:
    if not mergeable(left, right):
        raise ValueError("attempted a non-target merge")
    return left + "~" + right


def normalize(state: State) -> State:
    result: list[str] = []
    for token in state:
        if result and mergeable(result[-1], token):
            result[-1] = merge(result[-1], token)
        else:
            result.append(token)
    normalized = tuple(result)
    # A path forest cannot make two contractions at one physical boundary.
    # If the scan exposed a second contraction, retain fail-closed behavior.
    for left, right in zip(normalized, normalized[1:]):
        if mergeable(left, right):
            raise AssertionError("normalization left an adjacent declared edge")
    return normalized


def advance(state: State, cut: int) -> tuple[State, int]:
    if not 1 <= cut <= len(state):
        raise ValueError(f"cut {cut} outside state of size {len(state)}")
    following = (
        tuple(reverse_object(token) for token in reversed(state[:cut]))
        + state[cut:]
    )
    contractions = 0
    if cut < len(following) and mergeable(following[cut - 1], following[cut]):
        following = (
            following[: cut - 1]
            + (merge(following[cut - 1], following[cut]),)
            + following[cut + 1 :]
        )
        contractions = 1
    return following, contractions


@lru_cache(maxsize=None)
def token_count(state: State) -> int:
    return sum(token != "_" for token in state)


@lru_cache(maxsize=None)
def potential(state: State) -> int:
    total = 0
    for token in state:
        if token == "_":
            continue
        letters = sum(character.isupper() for character in token)
        total += A if letters == 1 and "~" not in token else B
    return total


def setup_bound(state: State, debt: int) -> int:
    maximum_contractions = token_count(state) - 1
    numerator = maximum_contractions * (B - C) - debt
    return max(0, numerator // C)


def reconstruct(
    parent: dict[State, tuple[State | None, int]],
    state: State,
) -> tuple[int, ...]:
    cuts: list[int] = []
    while parent[state][0] is not None:
        previous, cut = parent[state]
        assert previous is not None
        cuts.append(cut)
        state = previous
    cuts.reverse()
    return tuple(cuts)


def search(
    initial: State,
    debt: int,
    *,
    state_cap: int,
    seconds_cap: float,
) -> dict[str, object]:
    start = normalize(initial)
    p0 = potential(start)
    t0 = token_count(start)
    maximum_setup = setup_bound(start, debt)

    best_setup: dict[State, int] = {start: 0}
    parent: dict[State, tuple[State | None, int]] = {start: (None, 0)}
    queue: list[tuple[int, int, int, State]] = []
    serial = 0
    heapq.heappush(queue, (0, 0, serial, start))
    best_gain = -(10**30)
    best_state = start
    started = time.monotonic()
    expanded = 0

    while queue:
        setup, _negative_gain, _serial, state = heapq.heappop(queue)
        if best_setup.get(state) != setup:
            continue
        contractions = t0 - token_count(state)
        flips = setup + contractions
        gain = p0 - potential(state) - C * flips
        if flips and gain > best_gain:
            best_gain = gain
            best_state = state
        if flips and gain >= debt:
            cuts = reconstruct(parent, state)
            return {
                "status": "paying",
                "cuts": list(cuts),
                "depth": len(cuts),
                "setup_flips": setup,
                "contractions": contractions,
                "gain": gain,
                "net_margin": gain - debt,
                "final_objects": list(state),
                "states": len(best_setup),
                "expanded": expanded,
                "maximum_setup": maximum_setup,
                "seconds": time.monotonic() - started,
            }

        # Even a richest possible merge at every remaining contraction cannot
        # rescue this state. Extra setup reversals only decrease the gain.
        remaining_contractions = token_count(state) - 1
        if gain + remaining_contractions * (B - C) < debt:
            continue

        expanded += 1
        if expanded % 10000 == 0 and time.monotonic() - started > seconds_cap:
            break
        for cut in range(1, len(state) + 1):
            following, contracted = advance(state, cut)
            if following == state:
                continue
            following_setup = setup + (0 if contracted else 1)
            if following_setup > maximum_setup:
                continue
            previous_setup = best_setup.get(following)
            if previous_setup is not None and previous_setup <= following_setup:
                continue
            following_contractions = t0 - token_count(following)
            following_flips = following_setup + following_contractions
            following_gain = (
                p0 - potential(following) - C * following_flips
            )
            best_setup[following] = following_setup
            parent[following] = (state, cut)
            serial += 1
            heapq.heappush(
                queue,
                (
                    following_setup,
                    -following_gain,
                    serial,
                    following,
                ),
            )
            if len(best_setup) >= state_cap:
                queue.clear()
                break

    exhausted = not queue and len(best_setup) < state_cap
    cuts = reconstruct(parent, best_state) if best_state != start else ()
    return {
        "status": "refuted" if exhausted else "resource_limit",
        "best_gain": best_gain,
        "best_cuts": list(cuts),
        "best_final_objects": list(best_state),
        "states": len(best_setup),
        "expanded": expanded,
        "maximum_setup": maximum_setup,
        "seconds": time.monotonic() - started,
    }


def build_groups(certificate: Path) -> tuple[tuple[State, int, tuple[str, ...]], ...]:
    with gzip.open(certificate, "rt", encoding="ascii") as handle:
        cases = parse_cases(handle.read())
    deficient = tuple(case for case in cases if case.target_score > 0)
    if len(cases) != 2296 or len(deficient) != 308:
        raise AssertionError((len(cases), len(deficient)))
    grouped: dict[tuple[State, int], list[str]] = defaultdict(list)
    for case in deficient:
        grouped[(normalize(objects(case.states[-1])), case.target_score)].append(
            case.name
        )
    return tuple(
        (state, debt, tuple(sorted(names)))
        for (state, debt), names in sorted(
            grouped.items(),
            key=lambda item: (item[0][1], item[0][0], item[1]),
        )
    )


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument(
        "--certificate",
        type=Path,
        default=Path("data/published_18_11_certificate.txt.gz"),
    )
    parser.add_argument("--shard-index", type=int, default=0)
    parser.add_argument("--shard-count", type=int, default=1)
    parser.add_argument("--state-cap", type=int, default=3_000_000)
    parser.add_argument("--seconds-cap", type=float, default=2400.0)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument(
        "--require-all-paying",
        action="store_true",
        help="exit nonzero unless every selected group has a paying witness",
    )
    args = parser.parse_args()
    if not 0 <= args.shard_index < args.shard_count:
        raise ValueError("invalid shard")

    groups = build_groups(args.certificate)
    selected = [
        (index, state, debt, names)
        for index, (state, debt, names) in enumerate(groups)
        if index % args.shard_count == args.shard_index
    ]
    rows: list[dict[str, object]] = []
    for ordinal, (index, state, debt, names) in enumerate(selected, 1):
        result = search(
            state,
            debt,
            state_cap=args.state_cap,
            seconds_cap=args.seconds_cap,
        )
        row = {
            "group_index": index,
            "leaves": list(names),
            "leaf_count": len(names),
            "debt": debt,
            "initial_objects": list(state),
            **result,
        }
        rows.append(row)
        print(
            json.dumps(
                {
                    "progress": f"{ordinal}/{len(selected)}",
                    "group_index": index,
                    "leaf_count": len(names),
                    "status": result["status"],
                    "states": result["states"],
                    "gain": result.get("gain", result.get("best_gain")),
                    "seconds": round(float(result["seconds"]), 3),
                },
                sort_keys=True,
            ),
            flush=True,
        )

    summary = {
        "schema": "post-p2-exact-closure-search-v1",
        "weights": {"singleton": A, "block": B, "flip": C},
        "total_groups": len(groups),
        "shard_index": args.shard_index,
        "shard_count": args.shard_count,
        "selected_groups": len(selected),
        "selected_leaves": sum(len(names) for _, _, _, names in selected),
        "paying_groups": sum(row["status"] == "paying" for row in rows),
        "refuted_groups": sum(row["status"] == "refuted" for row in rows),
        "resource_limited_groups": sum(
            row["status"] == "resource_limit" for row in rows
        ),
        "paying_leaves": sum(
            int(row["leaf_count"])
            for row in rows
            if row["status"] == "paying"
        ),
        "rows": rows,
    }
    summary["complete"] = summary["paying_groups"] == summary["selected_groups"]
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(
        json.dumps(summary, indent=2, sort_keys=True) + "\n",
        encoding="utf-8",
    )
    print(json.dumps({key: value for key, value in summary.items() if key != "rows"}, indent=2, sort_keys=True))
    if args.require_all_paying and not summary["complete"]:
        print(
            "exact closure gate failed: "
            f"paying={summary['paying_groups']} "
            f"refuted={summary['refuted_groups']} "
            f"resource_limited={summary['resource_limited_groups']}",
            flush=True,
        )
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
