#!/usr/bin/env python3
"""Exact bounded audit of record-critical P2 cells just below 18/11.

Use the integer weights

    (A, B, C) = (1799, 2395, 1100).

The resulting coefficient is 1799/1100 = 18/11 - 1/1100. Every published P1
macro remains exactly paying because 5A-B=6C. A published P2 macro misses by
11 units because A+2B=6C-11. The record assault is therefore reduced to
replacing P2 behavior while leaving the universally covering control tree
unchanged.

This file checks the six already verified five-flip P2 replacements and runs a
complete target-relevant search through depth eight on three sibling cells.
The search is exact within the published object-boundary, no-block-splitting
leaf calculus. Its negative verdict is deliberately named
``holds_through_depth`` rather than ``holds``.
"""

from __future__ import annotations

import argparse
import csv
import json
from dataclasses import asdict, dataclass
from fractions import Fraction
from pathlib import Path
from typing import Iterable

from verify_published_certificate import pinned_starts

ROOT = Path(__file__).resolve().parents[1]
TARGET = (1799, 2395, 1100)
CONTROL = (18, 24, 11)

READY = {
    "3-1a-p": (8, 7, 2, 9, 3),
    "3-1b-p": (6, 5, 2, 9, 5),
    "8-1b-q": (9, 8, 2, 7, 5),
    "8-1c-q": (7, 6, 2, 5, 3),
    "9-1b-o": (6, 5, 2, 9, 5),
    "9-1b-r": (6, 11, 5, 5, 6),
}

COMPARATORS = ("3-1a-q", "8-1b-p", "9-1b-p")


@dataclass(frozen=True)
class Replay:
    delta_singletons: int
    delta_blocks: int
    flips: int
    gain: int
    final_state: tuple[str, ...]


@dataclass(frozen=True)
class SearchResult:
    name: str
    state: str
    A: int
    B: int
    C: int
    status: str
    depth_limit: int
    depth: int | None
    cuts: tuple[int, ...]
    delta_singletons: int | None
    delta_blocks: int | None
    gain: int | None
    distinct_states: int
    generated_edges: int
    frontier_history: tuple[tuple[int, int, int], ...]
    note: str


def parse_state(text: str) -> tuple[str, ...]:
    return tuple(text.replace("|", " ").split())


def reverse_object(obj: str) -> str:
    return obj if obj == "_" else obj[::-1]


def object_type(obj: str) -> int:
    if obj == "_":
        return 0
    return 1 if "~" not in obj and len(obj) == 1 else 2


def left_label(obj: str) -> str:
    return obj[0] if obj and obj[0].isupper() else ""


def right_label(obj: str) -> str:
    return obj[-1] if obj and obj[-1].isupper() else ""


def target_adjacent(left: str, right: str) -> bool:
    return bool(left and right and abs(ord(left) - ord(right)) == 1)


def counts(state: Iterable[str]) -> tuple[int, int]:
    singletons = blocks = 0
    for obj in state:
        kind = object_type(obj)
        singletons += kind == 1
        blocks += kind == 2
    return singletons, blocks


def apply_move(state: tuple[str, ...], cut: int) -> tuple[str, ...]:
    if not 1 <= cut <= len(state):
        raise ValueError(f"cut {cut} outside state of size {len(state)}")
    result = tuple(reverse_object(obj) for obj in reversed(state[:cut])) + state[cut:]
    if cut < len(result):
        left, right = result[cut - 1], result[cut]
        if (
            left != "_"
            and right != "_"
            and target_adjacent(right_label(left), left_label(right))
        ):
            # This is the published leaf calculus: interior labels remain in
            # the object string, while only the two outer labels are exposed
            # to subsequent moves. Retaining them makes this search independent
            # of the endpoint-only quotient used by the verifier.
            result = result[: cut - 1] + (left + "~" + right,) + result[cut + 1 :]
    return result


def replay(
    text: str,
    cuts: Iterable[int],
    weights: tuple[int, int, int] = TARGET,
) -> Replay:
    A, B, C = weights
    state = parse_state(text)
    start_s, start_b = counts(state)
    path = tuple(cuts)
    for cut in path:
        state = apply_move(state, cut)
    final_s, final_b = counts(state)
    delta_s = final_s - start_s
    delta_b = final_b - start_b
    gain = A * (-delta_s) + B * (-delta_b) - C * len(path)
    return Replay(delta_s, delta_b, len(path), gain, state)


def maximum_future_net(weights: tuple[int, int, int]) -> int:
    A, B, C = weights
    # One collapsed prefix reversal creates at most one merge. These are the
    # three possible potential drops for that merge.
    return max(2 * A - B, A, B) - C


def exact_search(
    name: str,
    text: str,
    *,
    max_depth: int = 8,
    weights: tuple[int, int, int] = TARGET,
) -> SearchResult:
    A, B, C = weights
    start = parse_state(text)
    start_s, start_b = counts(start)
    start_potential = A * start_s + B * start_b
    max_net = maximum_future_net(weights)

    frontier: dict[tuple[str, ...], tuple[int, ...]] = {start: ()}
    best_depth = {start: 0}
    generated = 0
    history: list[tuple[int, int, int]] = []

    for depth in range(1, max_depth + 1):
        following: dict[tuple[str, ...], tuple[int, ...]] = {}
        best_gain = -(10**30)
        remaining = max_depth - depth
        for state, path in sorted(frontier.items()):
            for cut in range(1, len(state) + 1):
                if cut == 1 and reverse_object(state[0]) == state[0]:
                    continue
                child = apply_move(state, cut)
                if child == state:
                    continue
                generated += 1
                child_s, child_b = counts(child)
                gain = (
                    start_potential
                    - A * child_s
                    - B * child_b
                    - C * depth
                )
                best_gain = max(best_gain, gain)
                child_path = path + (cut,)
                if gain >= 0:
                    certificate = replay(text, child_path, weights)
                    if certificate.gain != gain:
                        raise AssertionError("search/replay gain disagreement")
                    return SearchResult(
                        name=name,
                        state=text,
                        A=A,
                        B=B,
                        C=C,
                        status="cracked",
                        depth_limit=max_depth,
                        depth=depth,
                        cuts=child_path,
                        delta_singletons=certificate.delta_singletons,
                        delta_blocks=certificate.delta_blocks,
                        gain=gain,
                        distinct_states=len(best_depth),
                        generated_edges=generated,
                        frontier_history=tuple(history),
                        note="complete target-relevant search found a paying macro",
                    )

                # Safe pruning. Even if every remaining flip makes the richest
                # possible merge, the path cannot reach nonnegative gain.
                if gain + remaining * max_net < 0:
                    continue
                if best_depth.get(child, 10**9) <= depth:
                    continue
                best_depth[child] = depth
                following.setdefault(child, child_path)

        frontier = following
        history.append((depth, len(frontier), best_gain))
        if not frontier:
            break

    return SearchResult(
        name=name,
        state=text,
        A=A,
        B=B,
        C=C,
        status="holds_through_depth",
        depth_limit=max_depth,
        depth=None,
        cuts=(),
        delta_singletons=None,
        delta_blocks=None,
        gain=None,
        distinct_states=len(best_depth),
        generated_edges=generated,
        frontier_history=tuple(history),
        note=(
            "no paying macro exists through the stated depth in the fixed "
            "object-boundary, no-splitting leaf calculus"
        ),
    )


def audit(max_depth: int = 8) -> list[SearchResult]:
    A, B, C = TARGET
    if Fraction(A, C) != Fraction(18, 11) - Fraction(1, 1100):
        raise AssertionError("target coefficient arithmetic changed")
    if 5 * A - B != 6 * C:
        raise AssertionError("target must preserve P1 exactly")
    if A + 2 * B != 6 * C - 11:
        raise AssertionError("target P2 deficit changed")

    rows: list[SearchResult] = []
    starts = pinned_starts(*READY, *COMPARATORS)
    for name, cuts in READY.items():
        state = starts[name]
        result = replay(state, cuts)
        if (result.delta_singletons, result.delta_blocks, result.flips) != (-1, -2, 5):
            raise AssertionError((name, result))
        if result.gain != 1089:
            raise AssertionError((name, result.gain))
        rows.append(
            SearchResult(
                name=name,
                state=state,
                A=A,
                B=B,
                C=C,
                status="cracked",
                depth_limit=max_depth,
                depth=result.flips,
                cuts=tuple(cuts),
                delta_singletons=result.delta_singletons,
                delta_blocks=result.delta_blocks,
                gain=result.gain,
                distinct_states=0,
                generated_edges=0,
                frontier_history=(),
                note="previously verified five-flip P2 replacement",
            )
        )
    for name in COMPARATORS:
        rows.append(exact_search(name, starts[name], max_depth=max_depth))
    return rows


def cuts_text(cuts: tuple[int, ...]) -> str:
    return ",".join(map(str, cuts)) if cuts else "-"


def history_text(history: tuple[tuple[int, int, int], ...]) -> str:
    return ";".join(f"{depth}:{states}:{gain}" for depth, states, gain in history)


def write_tsv(rows: list[SearchResult], path: Path) -> None:
    fields = [
        "name",
        "state",
        "A",
        "B",
        "C",
        "status",
        "depth_limit",
        "depth",
        "cuts",
        "delta_singletons",
        "delta_blocks",
        "gain",
        "distinct_states",
        "generated_edges",
        "frontier_history",
        "note",
    ]
    with path.open("w", newline="", encoding="utf-8") as handle:
        writer = csv.DictWriter(
            handle,
            delimiter="\t",
            fieldnames=fields,
            lineterminator="\n",
        )
        writer.writeheader()
        for row in rows:
            raw = asdict(row)
            raw["cuts"] = cuts_text(row.cuts)
            raw["frontier_history"] = history_text(row.frontier_history)
            writer.writerow(raw)


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--max-depth", type=int, default=8)
    parser.add_argument(
        "--output",
        type=Path,
        default=ROOT / "data" / "near_record_p2_probe.tsv",
    )
    parser.add_argument("--json", type=Path)
    args = parser.parse_args()

    rows = audit(args.max_depth)
    args.output.parent.mkdir(parents=True, exist_ok=True)
    write_tsv(rows, args.output)
    report = {
        "target": list(TARGET),
        "coefficient": str(Fraction(TARGET[0], TARGET[2])),
        "record_gap": str(Fraction(18, 11) - Fraction(TARGET[0], TARGET[2])),
        "rows": [asdict(row) for row in rows],
    }
    if args.json is not None:
        args.json.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(json.dumps(report, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
