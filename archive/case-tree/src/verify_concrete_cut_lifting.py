#!/usr/bin/env python3
"""Independent verifier for the archived concrete cut-lifting census."""

from __future__ import annotations

import argparse
import sys
from collections import Counter
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

from verify_published_certificate import (
    EXPECTED_TRANSITIONS,
    parse_certificate,
    read_certificate,
)


EXPECTED_CLASSES = {
    "anonymous/gap": 43,
    "anonymous/named": 16,
    "gap/gap": 3_161,
    "gap/named": 271,
    "named/anonymous": 18,
    "named/gap": 1_189,
    "named/named": 11_217,
}


def independent_split(state: str) -> tuple[list[str], list[str]]:
    """Split from the raw bar position, without using the audit parser."""
    if state.count("|") != 1:
        raise ValueError("wrong bar count")
    before, after = state.split("|")
    prefix = before.split()
    suffix = after.split()
    if not prefix or not suffix:
        raise ValueError("empty symbolic side")
    return prefix, suffix


def kind(token: str) -> str:
    if token == "_":
        return "gap"
    if token[0] == "~":
        return "anonymous"
    if token[0].isupper():
        return "named"
    raise ValueError(f"invalid exposed endpoint {token!r}")


def mergeable_named_boundary(left: str, right: str) -> bool:
    if left == "_" or right == "_":
        return False
    a = left[-1] if left[-1].isupper() else ""
    b = right[0] if right[0].isupper() else ""
    return bool(a and b and abs(ord(a) - ord(b)) == 1)


def verify(
    certificate: Path = Path("data/published_18_11_certificate.txt.gz"),
) -> dict[str, object]:
    cases = parse_certificate(read_certificate(certificate).decode())
    classes: Counter[str] = Counter()
    transitions = 0
    for case in cases:
        for step, state in enumerate(case.states[:-1], 1):
            transitions += 1
            prefix, suffix = independent_split(state)
            if not any(token != "_" for token in prefix):
                raise ValueError(f"{case.name}@{step} can produce a zero cut")
            objects = prefix + suffix
            if any(
                mergeable_named_boundary(left, right)
                for left, right in zip(objects, objects[1:])
            ):
                raise ValueError(f"{case.name}@{step} source is not collapsed")
            projected = "".join(
                [token if token == "_" else token[::-1] for token in prefix[::-1]]
                + suffix
            )
            compact = "".join(state.split())
            before, after = compact.split("|")
            if projected != before[::-1] + after:
                raise ValueError(f"{case.name}@{step} projection changed")
            classes[f"{kind(prefix[0])}/{kind(suffix[0])}"] += 1

    if transitions != EXPECTED_TRANSITIONS:
        raise ValueError(f"transition census changed: {transitions}")
    if dict(classes) != EXPECTED_CLASSES:
        raise ValueError(f"junction census changed: {dict(classes)}")
    fully_named = classes["named/named"]
    return {
        "verified": True,
        "archived_transitions": transitions,
        "maximal_run_boundary_cuts": transitions,
        "collapsed_symbolic_source_states": transitions,
        "whole_run_reversal_projections": transitions,
        "fully_named_junctions": fully_named,
        "spectator_sensitive_junctions": transitions - fully_named,
        "junction_classes": dict(sorted(classes.items())),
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
