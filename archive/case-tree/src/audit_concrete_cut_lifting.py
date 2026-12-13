#!/usr/bin/env python3
"""Lift every archived symbolic cut to a concrete maximal-run boundary.

The published certificate writes a cut marker between symbolic objects.  A
named object is one maximal target-adjacent run and ``_`` is a possibly empty
sequence of spectator runs.  Expanding a gap changes the physical prefix
length, but never puts the marker inside one of those runs.  Reversing the
concrete prefix therefore reverses the order and orientation of whole runs,
which projects exactly to the certificate's character-level reversal.

This audit checks that statement for every archived transition.  It also
classifies the new junction.  A junction is settled here only when both exposed
endpoints are named.  A leading gap, a gap below the cut, or an anonymous block
endpoint stays spectator-sensitive and is deliberately left to the next audit.
"""

from __future__ import annotations

import argparse
import re
import sys
from dataclasses import dataclass
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

from verify_published_certificate import (
    EXPECTED_TRANSITIONS,
    parse_certificate,
    raw_prefix_flip,
    read_certificate,
)


OBJECT = re.compile(r"^(?:_|~|~?[A-Z](?:~[A-Z])?~?)$")


@dataclass(frozen=True, slots=True)
class CutLiftAudit:
    transition_count: int
    nonempty_prefix_count: int
    collapsed_source_state_count: int
    object_boundary_count: int
    projection_count: int
    fully_named_junction_count: int
    spectator_sensitive_junction_count: int
    leading_gap_count: int
    below_cut_gap_count: int
    anonymous_endpoint_count: int
    junction_classes: tuple[tuple[str, int], ...]
    failures: tuple[tuple, ...]

    @property
    def complete(self) -> bool:
        return (
            not self.failures
            and self.transition_count == EXPECTED_TRANSITIONS
            and self.nonempty_prefix_count == self.transition_count
            and self.collapsed_source_state_count == self.transition_count
            and self.object_boundary_count == self.transition_count
            and self.projection_count == self.transition_count
            and (
                self.fully_named_junction_count
                + self.spectator_sensitive_junction_count
                == self.transition_count
            )
        )


def split_cut(state: str) -> tuple[tuple[str, ...], tuple[str, ...]]:
    """Treat the bar as the object separator that replaces one space."""
    tokens = state.replace("|", " | ").split()
    if tokens.count("|") != 1:
        raise ValueError("state must contain exactly one cut marker")
    marker = tokens.index("|")
    prefix = tuple(tokens[:marker])
    suffix = tuple(tokens[marker + 1 :])
    if not prefix:
        raise ValueError("prefix reversal has an empty prefix")
    if not suffix:
        raise ValueError("cut marker has no symbolic suffix")
    invalid = tuple(token for token in (*prefix, *suffix) if not OBJECT.fullmatch(token))
    if invalid:
        raise ValueError(f"invalid symbolic objects {invalid}")
    return prefix, suffix


def reversed_object(token: str) -> str:
    return token if token == "_" else token[::-1]


def lifted_projection(
    prefix: tuple[str, ...],
    suffix: tuple[str, ...],
) -> str:
    """Project a whole-run concrete prefix reversal back to the archive."""
    flipped = tuple(reversed_object(token) for token in reversed(prefix))
    return "".join((*flipped, *suffix))


def endpoint_kind(token: str) -> str:
    if token == "_":
        return "gap"
    return "named" if token[0].isupper() else "anonymous"


def named_boundary_is_mergeable(left: str, right: str) -> bool:
    if left == "_" or right == "_":
        return False
    left_end = left[-1] if left[-1].isupper() else ""
    right_end = right[0] if right[0].isupper() else ""
    return bool(
        left_end
        and right_end
        and abs(ord(left_end) - ord(right_end)) == 1
    )


def collect_cut_lift_audit(
    certificate: Path = Path("data/published_18_11_certificate.txt.gz"),
) -> CutLiftAudit:
    cases = parse_certificate(read_certificate(certificate).decode())
    transitions = nonempty = collapsed = boundaries = projections = 0
    fully_named = spectator_sensitive = 0
    leading_gaps = below_gaps = anonymous_endpoints = 0
    classes: dict[str, int] = {}
    failures: list[tuple] = []

    for case in cases:
        for step, state in enumerate(case.states[:-1], 1):
            transitions += 1
            try:
                prefix, suffix = split_cut(state)
            except ValueError as error:
                failures.append((case.name, step, "cut grammar", str(error)))
                continue

            # Every prefix contains a named maximal run.  Even if all gaps in
            # it are empty, the physical flip length is therefore positive.
            if any(token != "_" for token in prefix):
                nonempty += 1
            else:
                failures.append((case.name, step, "zero physical prefix"))

            objects = (*prefix, *suffix)
            mergeable = tuple(
                (index, left, right)
                for index, (left, right) in enumerate(zip(objects, objects[1:]))
                if named_boundary_is_mergeable(left, right)
            )
            if not mergeable:
                collapsed += 1
            else:
                failures.append(
                    (case.name, step, "pre-existing named merge", mergeable)
                )

            # Each parsed token is either a whole run or a whole elastic gap.
            # The marker lies between tokens, never inside a concrete run.
            boundaries += 1

            actual = lifted_projection(prefix, suffix)
            expected = raw_prefix_flip(state)
            if actual == expected:
                projections += 1
            else:
                failures.append(
                    (case.name, step, "projection mismatch", expected, actual)
                )

            top_kind = endpoint_kind(prefix[0])
            below_kind = endpoint_kind(suffix[0])
            label = f"{top_kind}/{below_kind}"
            classes[label] = classes.get(label, 0) + 1
            leading_gaps += int(top_kind == "gap")
            below_gaps += int(below_kind == "gap")
            anonymous_endpoints += int(top_kind == "anonymous")
            anonymous_endpoints += int(below_kind == "anonymous")
            if top_kind == below_kind == "named":
                fully_named += 1
            else:
                spectator_sensitive += 1

    return CutLiftAudit(
        transition_count=transitions,
        nonempty_prefix_count=nonempty,
        collapsed_source_state_count=collapsed,
        object_boundary_count=boundaries,
        projection_count=projections,
        fully_named_junction_count=fully_named,
        spectator_sensitive_junction_count=spectator_sensitive,
        leading_gap_count=leading_gaps,
        below_cut_gap_count=below_gaps,
        anonymous_endpoint_count=anonymous_endpoints,
        junction_classes=tuple(sorted(classes.items())),
        failures=tuple(failures),
    )


def render(audit: CutLiftAudit, verbose: bool = False) -> None:
    print(f"archived transitions: {audit.transition_count}")
    print(f"positive physical prefixes: {audit.nonempty_prefix_count}")
    print(f"collapsed symbolic source states: {audit.collapsed_source_state_count}")
    print(f"maximal-run boundary cuts: {audit.object_boundary_count}")
    print(f"whole-run reversal projections: {audit.projection_count}")
    print(f"fully named new junctions: {audit.fully_named_junction_count}")
    print(
        "spectator-sensitive new junctions: "
        f"{audit.spectator_sensitive_junction_count}"
    )
    print(f"leading-gap junctions: {audit.leading_gap_count}")
    print(f"below-cut-gap junctions: {audit.below_cut_gap_count}")
    print(f"anonymous exposed endpoints: {audit.anonymous_endpoint_count}")
    print(
        "junction classes: "
        + ", ".join(f"{label}={count}" for label, count in audit.junction_classes)
    )
    print(f"unresolved cut-lifting obligations: {len(audit.failures)}")
    if verbose:
        for failure in audit.failures:
            print(f"  UNRESOLVED: {failure}")
    print(f"VERDICT: {'CLEAN' if audit.complete else 'INCOMPLETE'}")


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument(
        "certificate",
        nargs="?",
        type=Path,
        default=Path("data/published_18_11_certificate.txt.gz"),
    )
    parser.add_argument("--verbose", action="store_true")
    args = parser.parse_args()
    audit = collect_cut_lift_audit(args.certificate)
    render(audit, args.verbose)
    return 0 if audit.complete else 1


if __name__ == "__main__":
    raise SystemExit(main())
