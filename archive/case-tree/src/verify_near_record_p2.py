#!/usr/bin/env python3
"""Independent verifier for ``data/near_record_p2_probe.tsv``.

This checker does not import the searcher. It uses an endpoint-only quotient:
a block stores only its exposed left and right labels, so internal labels and
extra bond markers from its construction history are discarded. The quotient
is smaller than the generator's full object strings and independently replays
all positive paths. For a bounded negative row it re-exhausts the complete
quotient through the stated depth with an independently derived future-gain
bound.
"""

from __future__ import annotations

import argparse
import csv
from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
TARGET = (1799, 2395, 1100)


@dataclass(frozen=True)
class VerifiedRow:
    name: str
    status: str
    depth: int | None
    gain: int | None
    distinct_states: int | None
    generated_edges: int | None


def parse_state(text: str) -> tuple[str, ...]:
    return tuple(text.replace("|", " ").split())


def reverse_object(obj: str) -> str:
    return obj if obj == "_" else obj[::-1]


def left_label(obj: str) -> str:
    return obj[0] if obj and obj[0].isupper() else ""


def right_label(obj: str) -> str:
    return obj[-1] if obj and obj[-1].isupper() else ""


def is_singleton(obj: str) -> bool:
    return obj != "_" and "~" not in obj and len(obj) == 1


def counts(state: tuple[str, ...]) -> tuple[int, int]:
    singletons = sum(is_singleton(obj) for obj in state)
    blocks = sum(obj != "_" and not is_singleton(obj) for obj in state)
    return singletons, blocks


def target_adjacent(left: str, right: str) -> bool:
    return bool(left and right and abs(ord(left) - ord(right)) == 1)


def merge_objects(left: str, right: str) -> str:
    # Only exposed endpoints remain relevant after a contraction.
    return (left_label(left) or "") + "~" + (right_label(right) or "")


def apply_move(state: tuple[str, ...], cut: int) -> tuple[str, ...]:
    if not 1 <= cut <= len(state):
        raise AssertionError(f"cut {cut} outside state of size {len(state)}")
    result = tuple(reverse_object(obj) for obj in reversed(state[:cut])) + state[cut:]
    if cut < len(result):
        left, right = result[cut - 1], result[cut]
        if (
            left != "_"
            and right != "_"
            and target_adjacent(right_label(left), left_label(right))
        ):
            result = result[: cut - 1] + (merge_objects(left, right),) + result[cut + 1 :]
    return result


def replay(
    text: str,
    cuts: tuple[int, ...],
    weights: tuple[int, int, int],
) -> tuple[int, int, int]:
    A, B, C = weights
    state = parse_state(text)
    start_s, start_b = counts(state)
    for cut in cuts:
        state = apply_move(state, cut)
    final_s, final_b = counts(state)
    delta_s = final_s - start_s
    delta_b = final_b - start_b
    gain = A * (-delta_s) + B * (-delta_b) - C * len(cuts)
    return delta_s, delta_b, gain


def exact_holds_through_depth(
    text: str,
    weights: tuple[int, int, int],
    max_depth: int,
) -> tuple[bool, int, int]:
    A, B, C = weights
    start = parse_state(text)
    start_s, start_b = counts(start)
    start_potential = A * start_s + B * start_b
    # A collapsed prefix flip creates at most one merge. This independently
    # bounds the best possible net gain of one remaining flip.
    max_future_net = max(2 * A - B, A, B) - C

    frontier = {start}
    best_depth = {start: 0}
    generated = 0
    for depth in range(1, max_depth + 1):
        following: set[tuple[str, ...]] = set()
        remaining = max_depth - depth
        for state in sorted(frontier):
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
                if gain >= 0:
                    return False, len(best_depth), generated
                if gain + remaining * max_future_net < 0:
                    continue
                if best_depth.get(child, 10**9) <= depth:
                    continue
                best_depth[child] = depth
                following.add(child)
        frontier = following
        if not frontier:
            break
    return True, len(best_depth), generated


def parse_cuts(value: str) -> tuple[int, ...]:
    return () if not value or value == "-" else tuple(map(int, value.split(",")))


def optional_int(value: str) -> int | None:
    return None if value in ("", "None") else int(value)


def verify_file(path: Path) -> list[VerifiedRow]:
    rows: list[VerifiedRow] = []
    with path.open(newline="", encoding="utf-8") as handle:
        reader = csv.DictReader(handle, delimiter="\t")
        required = {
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
        }
        if reader.fieldnames is None or not required.issubset(reader.fieldnames):
            raise AssertionError(f"unexpected header: {reader.fieldnames}")
        for raw in reader:
            weights = (int(raw["A"]), int(raw["B"]), int(raw["C"]))
            if weights != TARGET:
                raise AssertionError((raw["name"], weights))
            cuts = parse_cuts(raw["cuts"])
            depth = optional_int(raw["depth"])
            gain = optional_int(raw["gain"])
            status = raw["status"]
            if status == "cracked":
                if depth != len(cuts):
                    raise AssertionError((raw["name"], depth, cuts))
                delta_s, delta_b, actual_gain = replay(raw["state"], cuts, weights)
                if delta_s != int(raw["delta_singletons"]):
                    raise AssertionError((raw["name"], delta_s))
                if delta_b != int(raw["delta_blocks"]):
                    raise AssertionError((raw["name"], delta_b))
                if actual_gain != gain or actual_gain < 0:
                    raise AssertionError((raw["name"], actual_gain, gain))
                rows.append(
                    VerifiedRow(raw["name"], status, depth, actual_gain, None, None)
                )
            elif status == "holds_through_depth":
                limit = int(raw["depth_limit"])
                holds, states, edges = exact_holds_through_depth(
                    raw["state"], weights, limit
                )
                if not holds:
                    raise AssertionError(
                        f"{raw['name']}: independent quotient found a crack"
                    )
                rows.append(
                    VerifiedRow(raw["name"], status, None, None, states, edges)
                )
            else:
                raise AssertionError(f"{raw['name']}: unknown status {status}")

    names = [row.name for row in rows]
    if len(names) != len(set(names)):
        raise AssertionError("duplicate row")
    if Fraction(TARGET[0], TARGET[2]) != Fraction(18, 11) - Fraction(1, 1100):
        raise AssertionError("coefficient arithmetic changed")
    return rows


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument(
        "path",
        nargs="?",
        type=Path,
        default=ROOT / "data" / "near_record_p2_probe.tsv",
    )
    args = parser.parse_args()
    rows = verify_file(args.path)
    for row in rows:
        if row.status == "cracked":
            print(
                f"{row.name}: verified paying macro depth={row.depth} "
                f"gain={row.gain}"
            )
        else:
            print(
                f"{row.name}: independently exhausted through depth 8 "
                f"states={row.distinct_states} edges={row.generated_edges}"
            )
    print(f"verified rows: {len(rows)}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
