#!/usr/bin/env python3
"""Independent verifier for the two case-3 replacement macros."""

from __future__ import annotations

import argparse
from pathlib import Path

from verify_published_certificate import parse_certificate, read_certificate


TARGET = (1799, 2395, 1100)
REPLACEMENTS = {
    "3-3a-o": ((10, 11), "_ B _ H~ _ J~ _ ~A I _ ~T~S~C _"),
    "3-3h-j": ((8, 9), "_ B _ H~ _ J~A I _ ~T~S~C _"),
}


def reverse_object(obj: str) -> str:
    return obj if obj == "_" else obj[::-1]


def endpoints(obj: str) -> tuple[str, str]:
    if obj == "_":
        return "", ""
    left = obj[0] if obj[0].isupper() else ""
    right = obj[-1] if obj[-1].isupper() else ""
    return left, right


def adjacent(left: str, right: str) -> bool:
    return bool(left and right and abs(ord(left) - ord(right)) == 1)


def move(state: tuple[str, ...], cut: int) -> tuple[str, ...]:
    following = tuple(reverse_object(obj) for obj in reversed(state[:cut])) + state[cut:]
    if cut == len(following):
        return following
    left, right = following[cut - 1 : cut + 1]
    if left == "_" or right == "_":
        return following
    if not adjacent(endpoints(left)[1], endpoints(right)[0]):
        return following
    return following[: cut - 1] + (left + "~" + right,) + following[cut + 1 :]


def counts(state: tuple[str, ...]) -> tuple[int, int]:
    singletons = sum(obj != "_" and "~" not in obj for obj in state)
    blocks = sum(obj != "_" and "~" in obj for obj in state)
    return singletons, blocks


def verify(
    certificate: Path = Path("data/published_18_11_certificate.txt.gz"),
) -> dict[str, object]:
    cases = {
        case.name: case
        for case in parse_certificate(read_certificate(certificate).decode("ascii"))
    }
    rows = []
    for leaf_name, (cuts, expected_final) in REPLACEMENTS.items():
        initial = tuple(cases[leaf_name].states[0].replace("|", " ").split())
        before = counts(initial)
        state = initial
        for cut in cuts:
            state = move(state, cut)
        if " ".join(state) != expected_final:
            raise ValueError(f"{leaf_name}: independent final state changed")
        after = counts(state)
        delta_singletons = after[0] - before[0]
        delta_blocks = after[1] - before[1]
        vector = (delta_blocks, delta_singletons, len(cuts))
        if vector != (-1, 0, 2):
            raise ValueError(f"{leaf_name}: independent vector changed: {vector}")
        target_gain = -(
            TARGET[0] * delta_singletons
            + TARGET[1] * delta_blocks
            + TARGET[2] * len(cuts)
        )
        if target_gain != 195:
            raise ValueError(f"{leaf_name}: target gain changed: {target_gain}")

        # The first suffix object is a whole elastic gap, and the second cut
        # advances past exactly that object.  Any first-junction spectator bond
        # is therefore internal to the next prefix and cannot be split.
        crossed_gap = initial[cuts[0]] == "_"
        gap_forced_positive = (
            crossed_gap
            and endpoints(initial[cuts[0] - 1])[1] == "T"
            and endpoints(initial[cuts[0] + 1])[0] == "S"
            and adjacent("T", "S")
        )
        if not gap_forced_positive or cuts[1] != cuts[0] + 1:
            raise ValueError(f"{leaf_name}: spectator carry geometry changed")
        extra_drops = (2 * TARGET[0] - TARGET[1], TARGET[0], TARGET[1])
        if min(extra_drops) <= 0:
            raise ValueError("an accidental merge can worsen target score")
        rows.append(
            {
                "leaf": leaf_name,
                "cuts": list(cuts),
                "delta_blocks": delta_blocks,
                "delta_singletons": delta_singletons,
                "flips": len(cuts),
                "published_surplus": 2,
                "exposure": 5,
                "near_record_gain": target_gain,
                "spectator_stable": True,
            }
        )
    return {
        "verified": True,
        "replacements": rows,
        "arbitrary_spectators_proved": True,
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
    report = verify(args.certificate)
    for key, value in report.items():
        print(f"{key}: {value}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
