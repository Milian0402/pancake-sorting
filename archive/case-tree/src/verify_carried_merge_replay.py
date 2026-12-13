#!/usr/bin/env python3
"""Independent verifier for single carried-merge archive-suffix replay."""

from __future__ import annotations

import argparse
from collections import Counter
from pathlib import Path

from verify_published_certificate import (
    classify_transition,
    object_counts,
    parse_certificate,
    read_certificate,
)


EXPECTED = {
    "target_carry_branches": 15_307,
    "archive_suffix_safe": 14_231,
    "archive_suffix_pays": 14_231,
    "archive_suffix_fails": 0,
    "split_obstructions": 1_076,
    "split_transitions": 607,
    "split_signatures": 913,
    "split_BB": 144,
    "split_BS": 566,
    "split_SS": 366,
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
        result.append((index, "N", None))
        return result
    token = tokens[index]
    shape = "S" if len(token) == 1 and token.isupper() else "B"
    label = token[0] if token[0].isupper() else None
    result.append((index, shape, label))
    return result


def kind(token: str) -> str:
    if token == "_":
        return "gap"
    return "named" if token[0].isupper() else "anonymous"


def contraction_credit(shape: str) -> int:
    return {"SS": -1_203, "BS": -1_799, "BB": -2_395}[shape]


def mapped(position: int, cut: int) -> int:
    if position < cut - 1:
        return position
    if position <= cut:
        return cut - 1
    return position - 1


def verify(
    certificate: Path = Path("data/published_18_11_certificate.txt.gz"),
) -> dict[str, object]:
    cases = parse_certificate(read_certificate(certificate).decode())
    counts: Counter[str] = Counter()
    split_transitions = set()
    split_signatures = set()

    for case in cases:
        initial_s, initial_b, _ = object_counts(case.states[0])
        for initial_step, (current, following) in enumerate(
            zip(case.states, case.states[1:]),
            1,
        ):
            prefix, suffix = split(current)
            if kind(prefix[0]) == kind(suffix[0]) == "named":
                continue
            following_s, following_b, _ = object_counts(following)
            before = (
                1_799 * (following_s - initial_s)
                + 2_395 * (following_b - initial_b)
                + 1_100 * initial_step
            )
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
                    merge_shape = "".join(sorted((top_shape, below_shape)))
                    debt = before + contraction_credit(merge_shape)
                    if debt <= 0:
                        continue
                    counts["target_carry_branches"] += 1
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
                    if split_step is not None:
                        counts["split_obstructions"] += 1
                        counts[f"split_{merge_shape}"] += 1
                        split_transitions.add(transition_id)
                        split_signatures.add(
                            (
                                transition_id,
                                merge_shape,
                                debt,
                                split_step,
                                split_step - initial_step,
                            )
                        )
                        continue
                    counts["archive_suffix_safe"] += 1
                    final = (
                        1_799 * case.delta_singletons
                        + 2_395 * case.delta_blocks
                        + 1_100 * case.flips
                        + contraction_credit(merge_shape)
                    )
                    counts[
                        "archive_suffix_pays"
                        if final <= 0
                        else "archive_suffix_fails"
                    ] += 1

    counts["split_transitions"] = len(split_transitions)
    counts["split_signatures"] = len(split_signatures)
    for key in EXPECTED:
        counts.setdefault(key, 0)
    if dict(counts) != EXPECTED:
        changed = {
            key: counts[key]
            for key, expected in EXPECTED.items()
            if counts[key] != expected
        }
        raise ValueError(f"carried merge replay census changed: {changed}")
    return {
        "verified": True,
        **EXPECTED,
        "nested_accidental_merges_proved": False,
        "spectator_stability_proved": False,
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
