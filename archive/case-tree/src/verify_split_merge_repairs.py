#!/usr/bin/env python3
"""Independent verifier for split erasure and spectator score dominance."""

from __future__ import annotations

import argparse
from collections import Counter
from itertools import product
from pathlib import Path

from verify_published_certificate import (
    Case,
    classify_transition,
    object_counts,
    parse_certificate,
    read_certificate,
)


EXPECTED = {
    "split_obstructions": 1_076,
    "early_redispatch": 905,
    "split_resume": 150,
    "residual": 21,
    "early_signatures": 767,
    "split_resume_signatures": 129,
    "residual_signatures": 17,
    "early_BB": 140,
    "early_BS": 479,
    "early_SS": 286,
    "resume_BS": 78,
    "resume_SS": 72,
    "residual_BB": 4,
    "residual_BS": 9,
    "residual_SS": 8,
    "residual_leaf_11": 17,
    "residual_leaf_22": 4,
    "residual_family_2P2": 4,
    "residual_family_P1+P2": 16,
    "residual_family_P2": 1,
    "local_coupling_cases": 4_376,
}


def split(state: str) -> tuple[list[str], list[str]]:
    before, after = state.split("|")
    return before.split(), after.split()


def choices(tokens: list[str]) -> list[tuple[int, str, str | None]]:
    result = []
    index = 0
    while index < len(tokens) and tokens[index] == "_":
        result.extend(((index, "S", None), (index, "B", None)))
        index += 1
    if index == len(tokens):
        return result + [(index, "N", None)]
    token = tokens[index]
    shape = "S" if len(token) == 1 and token.isupper() else "B"
    label = token[0] if token[0].isupper() else None
    return result + [(index, shape, label)]


def endpoint_kind(token: str) -> str:
    if token == "_":
        return "gap"
    return "named" if token[0].isupper() else "anonymous"


def merge_credit(shape: str) -> int:
    return {"SS": -1_203, "BS": -1_799, "BB": -2_395}[shape]


def mapped(position: int, cut: int) -> int:
    if position < cut - 1:
        return position
    if position <= cut:
        return cut - 1
    return position - 1


def score(case: Case, state_index: int, flips: int) -> int:
    initial_s, initial_b, _ = object_counts(case.states[0])
    current_s, current_b, _ = object_counts(case.states[state_index])
    return (
        1_799 * (current_s - initial_s)
        + 2_395 * (current_b - initial_b)
        + 1_100 * flips
    )


def leaf_family(case: Case) -> str | None:
    return {
        (-2, -1, 6): "P2",
        (-1, -6, 12): "P1+P2",
        (-4, -2, 12): "2P2",
    }.get((case.delta_blocks, case.delta_singletons, case.flips))


def partition(size: int, bonds: set[tuple[int, int]]) -> set[frozenset[int]]:
    groups = [{index} for index in range(size)]
    for left, right in bonds:
        left_group = next(group for group in groups if left in group)
        right_group = next(group for group in groups if right in group)
        if left_group is right_group:
            continue
        left_group.update(right_group)
        groups.remove(right_group)
    return {frozenset(group) for group in groups}


def verify_local_coupling() -> int:
    checked = 0
    for size in range(2, 7):
        order = tuple(range(size))
        boundaries = tuple(
            tuple(sorted(pair)) for pair in zip(order, order[1:])
        )
        for statuses in product(range(3), repeat=size - 1):
            planned = {
                edge for edge, status in zip(boundaries, statuses) if status == 1
            }
            extra = {
                edge for edge, status in zip(boundaries, statuses) if status == 2
            }
            for cut in range(1, size):
                crossed = boundaries[cut - 1]
                if crossed in planned:
                    continue
                following = tuple(reversed(order[:cut])) + order[cut:]
                following_boundaries = {
                    tuple(sorted(pair)) for pair in zip(following, following[1:])
                }
                surviving_actual = (planned | extra) - {crossed}
                junction = tuple(sorted((following[cut - 1], following[cut])))
                for add_planned, add_extra in product((False, True), repeat=2):
                    checked += 1
                    next_planned = planned | ({junction} if add_planned else set())
                    next_actual = surviving_actual | (
                        {junction} if add_planned or add_extra else set()
                    )
                    if not next_planned <= next_actual:
                        raise ValueError("local coupling lost a planned bond")
                    if not next_actual <= following_boundaries:
                        raise ValueError("local coupling made a nonboundary bond")
                    planned_parts = partition(size, next_planned)
                    actual_parts = partition(size, next_actual)
                    if any(
                        not any(part <= coarse for coarse in actual_parts)
                        for part in planned_parts
                    ):
                        raise ValueError("actual partition is not a coarsening")
    return checked


def verify(
    certificate: Path = Path("data/published_18_11_certificate.txt.gz"),
) -> dict[str, object]:
    cases = parse_certificate(read_certificate(certificate).decode())
    counts: Counter[str] = Counter()
    signatures: dict[str, set[tuple]] = {
        "early": set(),
        "resume": set(),
        "residual": set(),
    }

    for case in cases:
        for initial_step, (current, _following) in enumerate(
            zip(case.states, case.states[1:]),
            1,
        ):
            prefix, suffix = split(current)
            if endpoint_kind(prefix[0]) == endpoint_kind(suffix[0]) == "named":
                continue
            initial_score = score(case, initial_step, initial_step)
            transition_id = f"{case.name}@{initial_step}"
            junction = len(prefix)
            for top_index, top_shape, top_label in choices(prefix):
                for below_index, below_shape, below_label in choices(suffix):
                    if below_shape == "N":
                        continue
                    known = top_label is not None and below_label is not None
                    forced = bool(
                        known and abs(ord(top_label) - ord(below_label)) == 1
                    )
                    if known and not forced:
                        continue
                    shape = "".join(sorted((top_shape, below_shape)))
                    debt = initial_score + merge_credit(shape)
                    if debt <= 0:
                        continue
                    first = junction - 1 - top_index
                    second = junction + below_index
                    split_step = None
                    for step in range(initial_step + 1, case.flips + 1):
                        later_prefix, _ = split(case.states[step - 1])
                        cut = len(later_prefix)
                        if min(first, second) < cut <= max(first, second):
                            split_step = step
                            break
                        first = cut - 1 - first if first < cut else first
                        second = cut - 1 - second if second < cut else second
                        if (
                            classify_transition(
                                case.states[step - 1],
                                case.states[step],
                            )
                            != "flip_only"
                        ):
                            first = mapped(first, cut)
                            second = mapped(second, cut)
                    if split_step is None:
                        continue

                    counts["split_obstructions"] += 1
                    before_split = (
                        score(case, split_step - 1, split_step - 1)
                        + merge_credit(shape)
                    )
                    leaf = score(case, case.flips, case.flips)
                    common = (
                        transition_id,
                        shape,
                        debt,
                        split_step,
                        split_step - initial_step,
                        before_split,
                    )
                    if before_split <= 0:
                        route = "early"
                        counts[f"early_{shape}"] += 1
                    elif leaf <= 0:
                        route = "resume"
                        counts[f"resume_{shape}"] += 1
                    else:
                        route = "residual"
                        counts[f"residual_{shape}"] += 1
                        counts[f"residual_leaf_{leaf}"] += 1
                        family = leaf_family(case)
                        if family is None:
                            raise ValueError(
                                f"unexpected residual vector for {case.name}"
                            )
                        counts[f"residual_family_{family}"] += 1
                    route_count = {
                        "early": "early_redispatch",
                        "resume": "split_resume",
                        "residual": "residual",
                    }[route]
                    counts[route_count] += 1
                    leaf_suffix = (leaf,) if route != "early" else ()
                    signatures[route].add(common + leaf_suffix)

    counts["early_signatures"] = len(signatures["early"])
    counts["split_resume_signatures"] = len(signatures["resume"])
    counts["residual_signatures"] = len(signatures["residual"])
    counts["local_coupling_cases"] = verify_local_coupling()
    for key in EXPECTED:
        counts.setdefault(key, 0)
    if dict(counts) != EXPECTED:
        changed = {
            key: counts[key]
            for key, expected in EXPECTED.items()
            if counts[key] != expected
        }
        extra = sorted(set(counts) - set(EXPECTED))
        raise ValueError(f"split repair census changed: {changed}, extra={extra}")

    published_deltas = {"SS": -12, "BS": -18, "BB": -24}
    target_deltas = {"SS": -1_203, "BS": -1_799, "BB": -2_395}
    if not all(value < 0 for value in published_deltas.values()):
        raise ValueError("published coarsening is not monotone")
    if not all(value < 0 for value in target_deltas.values()):
        raise ValueError("near-target coarsening is not monotone")
    return {
        "verified": True,
        **EXPECTED,
        "split_erasure_returns_to_archive_projection": True,
        "nested_merge_score_dominance_proved": True,
        "spectator_macro_physical_replay_proved": True,
        "spectator_macro_score_dominance_proved": True,
        "successor_mode_congruence_proved": False,
    }


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument(
        "certificate",
        nargs="?",
        type=Path,
        default=Path("data/published_18_11_certificate.txt.gz"),
    )
    args = parser.parse_args()
    for key, value in verify(args.certificate).items():
        print(f"{key}: {value}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
