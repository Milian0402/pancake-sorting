#!/usr/bin/env python3
"""Independent verifier for hidden-endpoint junction accounting."""

from __future__ import annotations

import argparse
from collections import Counter
from pathlib import Path

from verify_published_certificate import (
    object_counts,
    parse_certificate,
    read_certificate,
)


EXPECTED = {
    "sensitive_transitions": 4_698,
    "endpoint_pairs": 35_702,
    "branches": 67_136,
    "no_junction": 2_495,
    "no_merge": 33_008,
    "merge": 31_633,
    "forced_merge": 199,
    "optional_merge": 31_434,
    "merge_BB": 8_874,
    "merge_BS": 15_953,
    "merge_SS": 6_806,
    "published_immediate": 16_397,
    "published_carry": 15_236,
    "published_max_debt": 32,
    "target_immediate": 16_326,
    "target_carry": 15_307,
    "target_max_debt": 3_197,
    "target_carry_transitions": 3_701,
    "target_carry_signatures": 6_112,
}


def raw_split(state: str) -> tuple[list[str], list[str]]:
    before, after = state.split("|")
    return before.split(), after.split()


def raw_endpoint_kind(token: str) -> str:
    if token == "_":
        return "gap"
    return "named" if token[0].isupper() else "anonymous"


def boundary_cases(tokens: list[str]) -> list[tuple[str, str | None, str]]:
    """Independent empty-prefix walk over elastic boundary gaps."""
    cases = []
    index = 0
    while index < len(tokens) and tokens[index] == "_":
        cases.append(("S", None, f"gap-{index}-S"))
        cases.append(("B", None, f"gap-{index}-B"))
        index += 1
    if index == len(tokens):
        cases.append(("N", None, "no-endpoint"))
        return cases
    token = tokens[index]
    shape = "S" if len(token) == 1 and token.isupper() else "B"
    label = token[0] if token[0].isupper() else None
    cases.append((shape, label, f"object-{index}-{shape}-{label or 'anonymous'}"))
    return cases


def contraction_score(kind: str, singleton: int, block: int) -> int:
    if kind == "SS":
        return block - 2 * singleton
    if kind == "BS":
        return -singleton
    if kind == "BB":
        return -block
    raise ValueError(kind)


def verify(
    certificate: Path = Path("data/published_18_11_certificate.txt.gz"),
) -> dict[str, object]:
    cases = parse_certificate(read_certificate(certificate).decode())
    counts: Counter[str] = Counter()
    sensitive: set[str] = set()
    pairs: set[tuple[str, str, str]] = set()
    carry_transitions: set[str] = set()
    carry_signatures: set[tuple[str, str, int]] = set()

    for case in cases:
        initial_s, initial_b, _ = object_counts(case.states[0])
        for step, (current, following) in enumerate(
            zip(case.states, case.states[1:]),
            1,
        ):
            prefix, suffix = raw_split(current)
            if (
                raw_endpoint_kind(prefix[0]) == "named"
                and raw_endpoint_kind(suffix[0]) == "named"
            ):
                continue
            transition_id = f"{case.name}@{step}"
            sensitive.add(transition_id)
            current_s, current_b, _ = object_counts(current)
            following_s, following_b, _ = object_counts(following)
            if (current_s, current_b) != (following_s, following_b):
                raise ValueError(
                    f"{transition_id} hidden junction already changes run counts"
                )
            delta_s = following_s - initial_s
            delta_b = following_b - initial_b
            published_before = 18 * delta_s + 24 * delta_b + 11 * step
            target_before = 1_799 * delta_s + 2_395 * delta_b + 1_100 * step

            for top_shape, top_label, top_id in boundary_cases(prefix):
                if top_shape == "N":
                    raise ValueError(f"{transition_id} has no top endpoint")
                for below_shape, below_label, below_id in boundary_cases(suffix):
                    pairs.add((transition_id, top_id, below_id))
                    if below_shape == "N":
                        counts["no_junction"] += 1
                        counts["branches"] += 1
                        continue
                    known = top_label is not None and below_label is not None
                    forced = bool(
                        known and abs(ord(top_label) - ord(below_label)) == 1
                    )
                    if not forced:
                        counts["no_merge"] += 1
                        counts["branches"] += 1
                    if known and not forced:
                        continue

                    counts["merge"] += 1
                    counts["branches"] += 1
                    counts["forced_merge" if forced else "optional_merge"] += 1
                    kind = "".join(sorted((top_shape, below_shape)))
                    counts[f"merge_{kind}"] += 1
                    published_after = published_before + contraction_score(
                        kind,
                        18,
                        24,
                    )
                    target_after = target_before + contraction_score(
                        kind,
                        1_799,
                        2_395,
                    )
                    if published_after <= 0:
                        counts["published_immediate"] += 1
                    else:
                        counts["published_carry"] += 1
                        counts["published_max_debt"] = max(
                            counts["published_max_debt"],
                            published_after,
                        )
                    if target_after <= 0:
                        counts["target_immediate"] += 1
                    else:
                        counts["target_carry"] += 1
                        counts["target_max_debt"] = max(
                            counts["target_max_debt"],
                            target_after,
                        )
                        carry_transitions.add(transition_id)
                        carry_signatures.add((transition_id, kind, target_after))

    counts["sensitive_transitions"] = len(sensitive)
    counts["endpoint_pairs"] = len(pairs)
    counts["target_carry_transitions"] = len(carry_transitions)
    counts["target_carry_signatures"] = len(carry_signatures)
    if dict(counts) != EXPECTED:
        missing = {
            key: value
            for key, value in EXPECTED.items()
            if counts[key] != value
        }
        raise ValueError(f"spectator junction census changed: {missing}")
    return {
        "verified": True,
        **EXPECTED,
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
    report = verify(args.certificate)
    for key, value in report.items():
        print(f"{key}: {value}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
