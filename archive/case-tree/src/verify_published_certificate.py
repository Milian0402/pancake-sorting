#!/usr/bin/env python3
"""Independently verify the archived 18/11 pancake case certificate.

The historical certificate is a finite list of symbolic cases. Each case gives
one prefix reversal per nonfinal state, followed by one local contraction at the
new boundary. The verifier does not use the original Java search program. It
checks the text grammar, character-level prefix reversals, the four legal
contraction forms, declared singleton/block changes, and the scaled 18/11
potential inequality.

This verifies every supplied leaf macro and its accounting. Exhaustiveness of
the leaf set is a separate case-tree coverage obligation and is not inferred
from a finite file merely because every listed macro succeeds.
"""
from __future__ import annotations

import argparse
import gzip
import hashlib
import json
import re
from collections import Counter
from dataclasses import dataclass
from pathlib import Path

EXPECTED_SHA256 = "2803b31bab51d5748047374bd5944cf6848d9b0f3246da1add2385573c81b982"
EXPECTED_SIZE = 684_247
EXPECTED_LINES = 25_099
EXPECTED_CASES = 2_296
EXPECTED_TRANSITIONS = 15_915
EXPECTED_SECTION_COUNTS = {
    "1": 1,
    "2": 1,
    "3": 954,
    "4": 1,
    "5": 1,
    "6": 1,
    "7": 1,
    "8": 671,
    "9": 665,
}
EXPECTED_EDIT_COUNTS = {
    "flip_only": 6_457,
    "singleton_singleton": 1_763,
    "singleton_block": 4_142,
    "block_block": 3_553,
}
EXPECTED_STAR_CASE = "9-1c-p"

HEADING = re.compile(r"^\(([^)]+)\)$")
SCORE = re.compile(
    r"^b:\s*(-?\d+)\s+s:\s*(-?\d+)\s+f:\s*(\d+)\s+score:\s*(-?\d+)/11$"
)
ALLOWED_STATE = re.compile(r"^[A-Z_~|* ]+$")


@dataclass(frozen=True)
class Case:
    name: str
    states: tuple[str, ...]
    delta_blocks: int
    delta_singletons: int
    flips: int
    score_numerator: int


class CertificateError(ValueError):
    pass


def parse_certificate(text: str) -> list[Case]:
    lines = text.splitlines()
    cases: list[Case] = []
    index = 0
    while index < len(lines):
        if not lines[index].strip():
            index += 1
            continue
        match = HEADING.fullmatch(lines[index].strip())
        if match is None:
            raise CertificateError(f"line {index + 1}: expected case heading")
        name = match.group(1)
        index += 1
        states: list[str] = []
        while index < len(lines) and SCORE.fullmatch(lines[index].strip()) is None:
            state = lines[index].rstrip()
            if not state:
                raise CertificateError(f"line {index + 1}: blank before score in {name}")
            if ALLOWED_STATE.fullmatch(state) is None:
                raise CertificateError(f"line {index + 1}: invalid state alphabet in {name}")
            states.append(state)
            index += 1
        if index == len(lines):
            raise CertificateError(f"{name}: missing score line")
        score = SCORE.fullmatch(lines[index].strip())
        assert score is not None
        delta_blocks, delta_singletons, flips, numerator = map(int, score.groups())
        if len(states) != flips + 1:
            raise CertificateError(
                f"{name}: {len(states)} states for {flips} declared flips"
            )
        cases.append(
            Case(
                name,
                tuple(states),
                delta_blocks,
                delta_singletons,
                flips,
                numerator,
            )
        )
        index += 1
    names = [case.name for case in cases]
    if len(names) != len(set(names)):
        raise CertificateError("duplicate case heading")
    return cases


def compact(state: str, *, keep_bar: bool = True) -> str:
    value = "".join(state.split())
    return value if keep_bar else value.replace("|", "")


def raw_prefix_flip(state: str) -> str:
    value = compact(state)
    if value.count("|") != 1:
        raise CertificateError("nonfinal state must have exactly one cut marker")
    prefix, suffix = value.split("|")
    return prefix[::-1] + suffix


def local_replacement(before: str, after: str) -> tuple[str, str, int]:
    prefix = 0
    while prefix < min(len(before), len(after)) and before[prefix] == after[prefix]:
        prefix += 1
    suffix = 0
    while (
        suffix < min(len(before) - prefix, len(after) - prefix)
        and before[len(before) - 1 - suffix] == after[len(after) - 1 - suffix]
    ):
        suffix += 1
    before_end = len(before) - suffix if suffix else len(before)
    after_end = len(after) - suffix if suffix else len(after)
    return before[prefix:before_end], after[prefix:after_end], prefix


def adjacent_labels(left: str, right: str) -> bool:
    return left.isupper() and right.isupper() and abs(ord(left) - ord(right)) == 1


def classify_transition(current: str, following: str) -> str:
    before = raw_prefix_flip(current)
    after = compact(following, keep_bar=False)
    if "|" in after:
        raise CertificateError("following state unexpectedly contains a cut")
    if before.count("_") != after.count("_"):
        raise CertificateError("a local contraction changed an anonymous gap")
    before_letters = [char for char in before if char.isupper()]
    after_letters = [char for char in after if char.isupper()]
    if len(before_letters) != len(set(before_letters)):
        raise CertificateError("a symbolic state repeats a selected label")
    if len(after_letters) != len(set(after_letters)):
        raise CertificateError("a following state repeats a selected label")

    old, new, position = local_replacement(before, after)
    if old == new == "":
        return "flip_only"
    if old == "" and new == "~":
        if position == 0 or position == len(before):
            raise CertificateError("new block marker has no two endpoints")
        if not adjacent_labels(before[position - 1], before[position]):
            raise CertificateError("singleton-singleton contraction joins non-neighbors")
        return "singleton_singleton"
    if len(old) == 1 and old.isupper() and new == "":
        valid_left = position > 0 and adjacent_labels(before[position - 1], old)
        valid_right = (
            position + 1 < len(before)
            and adjacent_labels(old, before[position + 1])
        )
        if not (valid_left or valid_right):
            raise CertificateError(
                "singleton-block contraction removes a nonboundary label"
            )
        return "singleton_block"
    if (
        len(old) == 3
        and old[0].isupper()
        and old[1].isupper()
        and old[2] == "~"
        and new == ""
        and adjacent_labels(old[0], old[1])
    ):
        return "block_block"
    raise CertificateError(
        f"unrecognized local contraction {old!r} -> {new!r} after {before!r}"
    )


def object_counts(state: str) -> tuple[int, int, int]:
    singletons = 0
    blocks = 0
    stars = 0
    for token in state.replace("|", " ").split():
        if token == "_":
            continue
        stars += token.count("*")
        normalized = token.replace("*", "")
        letters = sum(char.isupper() for char in normalized)
        if letters == 1 and "~" not in normalized:
            singletons += 1
        else:
            blocks += 1
    return singletons, blocks, stars


def verify_case(case: Case) -> tuple[Counter[str], int]:
    for step, state in enumerate(case.states):
        bars = state.count("|")
        expected = 0 if step == len(case.states) - 1 else 1
        if bars != expected:
            raise CertificateError(
                f"{case.name}: state {step} has {bars} cuts, expected {expected}"
            )
        letters = [char for char in state if char.isupper()]
        if len(letters) != len(set(letters)):
            raise CertificateError(
                f"{case.name}: state {step} repeats a selected label"
            )

    edits: Counter[str] = Counter()
    for step, (current, following) in enumerate(
        zip(case.states, case.states[1:]), 1
    ):
        try:
            edits[classify_transition(current, following)] += 1
        except CertificateError as error:
            raise CertificateError(f"{case.name}, flip {step}: {error}") from error

    initial_s, initial_b, initial_stars = object_counts(case.states[0])
    final_s, final_b, final_stars = object_counts(case.states[-1])
    if initial_stars != final_stars:
        raise CertificateError(
            f"{case.name}: a flip created or removed an induction marker"
        )
    actual_delta_b = final_b - initial_b
    actual_delta_s = final_s - initial_s

    if initial_stars:
        if (
            case.name != EXPECTED_STAR_CASE
            or initial_stars != 1
            or case.flips != 0
            or case.delta_blocks != 0
            or case.delta_singletons != -1
        ):
            raise CertificateError(f"{case.name}: unexpected induction discharge")
        # The unique star is the published recursive deletion of one singleton.
        actual_delta_s -= 1
    if (
        actual_delta_b != case.delta_blocks
        or actual_delta_s != case.delta_singletons
    ):
        raise CertificateError(
            f"{case.name}: declared (b,s)=({case.delta_blocks},"
            f"{case.delta_singletons}) but states give "
            f"({actual_delta_b},{actual_delta_s})"
        )

    numerator = (
        24 * case.delta_blocks
        + 18 * case.delta_singletons
        + 11 * case.flips
    )
    if numerator != case.score_numerator:
        raise CertificateError(
            f"{case.name}: score numerator {case.score_numerator}, "
            f"expected {numerator}"
        )
    if numerator > 0:
        raise CertificateError(f"{case.name}: positive deficit {numerator}/11")
    return edits, numerator


def read_certificate(path: Path) -> bytes:
    stored = path.read_bytes()
    if path.suffix == ".gz" or stored.startswith(b"\x1f\x8b"):
        try:
            return gzip.decompress(stored)
        except (gzip.BadGzipFile, EOFError, OSError) as error:
            raise CertificateError(f"{path}: invalid gzip archive") from error
    return stored


def pinned_starts(*names: str) -> dict[str, str]:
    """Look up historical examples by ID only after checking the external file."""
    path = Path(__file__).resolve().parents[1] / "data" / "published_18_11_certificate.txt.gz"
    if not path.is_file():
        raise CertificateError("Run 'make fetch-2009' in the repository root before using archived cases.")
    data = read_certificate(path)
    if hashlib.sha256(data).hexdigest() != EXPECTED_SHA256:
        raise CertificateError("Unexpected SHA-256 for the archived case file")
    starts = {case.name: case.states[0] for case in parse_certificate(data.decode("ascii"))}
    return {name: starts[name] for name in names}


def pinned_start(name: str) -> str:
    return pinned_starts(name)[name]


def verify_file(path: Path) -> dict[str, object]:
    data = read_certificate(path)
    digest = hashlib.sha256(data).hexdigest()
    if digest != EXPECTED_SHA256:
        raise CertificateError(
            f"SHA-256 {digest} does not match the archived certificate"
        )
    if len(data) != EXPECTED_SIZE:
        raise CertificateError(f"file size {len(data)} != {EXPECTED_SIZE}")
    text = data.decode("ascii")
    if len(text.splitlines()) != EXPECTED_LINES:
        raise CertificateError("unexpected line count")
    cases = parse_certificate(text)
    if len(cases) != EXPECTED_CASES:
        raise CertificateError(f"case count {len(cases)} != {EXPECTED_CASES}")

    edits: Counter[str] = Counter()
    scores: Counter[int] = Counter()
    sections: Counter[str] = Counter()
    maximum_flips = 0
    for case in cases:
        case_edits, numerator = verify_case(case)
        edits.update(case_edits)
        scores[numerator] += 1
        sections[case.name.split("-", 1)[0]] += 1
        maximum_flips = max(maximum_flips, case.flips)
    if sum(edits.values()) != EXPECTED_TRANSITIONS:
        raise CertificateError("transition count changed")
    if dict(edits) != EXPECTED_EDIT_COUNTS:
        raise CertificateError(
            f"edit census {dict(edits)} != {EXPECTED_EDIT_COUNTS}"
        )
    if dict(sections) != EXPECTED_SECTION_COUNTS:
        raise CertificateError(
            f"section census {dict(sections)} != {EXPECTED_SECTION_COUNTS}"
        )
    if maximum_flips != 12:
        raise CertificateError(f"maximum macro length {maximum_flips} != 12")

    return {
        "sha256": digest,
        "bytes": len(data),
        "lines": len(text.splitlines()),
        "cases": len(cases),
        "transitions": sum(edits.values()),
        "maximum_macro_flips": maximum_flips,
        "section_counts": dict(sections),
        "transition_classes": dict(edits),
        "score_numerator_counts": {
            str(key): value for key, value in sorted(scores.items())
        },
        "zero_slack_cases": scores[0],
        "strict_surplus_cases": sum(
            value for key, value in scores.items() if key < 0
        ),
        "induction_discharges": 1,
        "all_score_numerators_nonpositive": all(key <= 0 for key in scores),
        "leaf_macros_verified": True,
        "case_tree_coverage_verified": False,
    }


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("certificate", type=Path)
    parser.add_argument("--json-out", type=Path)
    args = parser.parse_args()
    report = verify_file(args.certificate)
    rendered = json.dumps(report, indent=2, sort_keys=True) + "\n"
    if args.json_out:
        args.json_out.write_text(rendered)
    print(rendered, end="")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
