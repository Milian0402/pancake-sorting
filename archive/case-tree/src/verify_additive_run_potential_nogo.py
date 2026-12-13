#!/usr/bin/env python3
"""Rule out every nonnegative additive exact-run-length potential at 1799/1100.

Let w(k) be the weight of a committed run of exactly k pancakes, with
w(1)=A.  This verifier extracts the affected run ancestry of one archived P1
leaf and both unresolved P2 leaves.  Their elastic block lengths force

    w(2) <= 5A - 6C
    w(2) >= (6C - A)/2.

At A=1799 and flip cost C=1100 these bounds are inconsistent.  The result is
only a no-go for nonnegative additive length potentials.  It does not rule out
history-dependent controller credit or a different physical strategy.
"""

from __future__ import annotations

import argparse
import json
from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path
from typing import Sequence

from verify_published_certificate import (
    Case,
    adjacent_labels,
    parse_certificate,
    read_certificate,
    verify_file,
)

A = 1799
C = 1100
P1_LEAF = "3-1a-c-h"
HARD_LEAVES = ("8-8c-a", "8-8c-n")


@dataclass(frozen=True)
class InitialRun:
    token: str
    kind: str
    exact_length: int | None


def objects(state: str) -> list[str]:
    return state.replace("|", " | ").split()


def initial_run(token: str) -> InitialRun:
    if token == "_" or token == "|":
        raise AssertionError("a gap or cut is not a committed run")
    if "~" not in token:
        return InitialRun(token, "S", 1)
    letters = [char for char in token if char.isupper()]
    exact = (
        2
        if len(letters) == 2 and adjacent_labels(letters[0], letters[1])
        else None
    )
    return InitialRun(token, "B", exact)


def replay_ancestry(case: Case) -> tuple[InitialRun, ...]:
    first = [token for token in objects(case.states[0]) if token != "|"]
    runs: list[InitialRun] = []
    live: list[tuple[int, ...] | None] = []
    for token in first:
        if token == "_":
            live.append(None)
        else:
            live.append((len(runs),))
            runs.append(initial_run(token))

    for state, following in zip(case.states[:-1], case.states[1:]):
        current = objects(state)
        cut = current.index("|")
        current_without_cut = current[:cut] + current[cut + 1 :]
        if len(current_without_cut) != len(live):
            raise AssertionError(f"{case.name}: object replay lost alignment")
        flipped = list(reversed(live[:cut])) + live[cut:]
        after = [token for token in objects(following) if token != "|"]
        if len(after) == len(flipped):
            live = flipped
            continue
        if len(after) != len(flipped) - 1:
            raise AssertionError(f"{case.name}: transition is not one local merge")
        left, right = flipped[cut - 1], flipped[cut]
        if left is None or right is None:
            raise AssertionError(f"{case.name}: transition merged across a gap")
        live = flipped[: cut - 1] + [left + right] + flipped[cut + 1 :]

    affected = sorted(
        (group for group in live if group is not None and len(group) > 1),
        key=lambda group: tuple(runs[index].kind for index in group),
    )
    return tuple(
        InitialRun(
            token="+".join(runs[index].token for index in group),
            kind="".join(runs[index].kind for index in group),
            exact_length=sum(
                runs[index].exact_length or 0 for index in group
            )
            if all(runs[index].exact_length is not None for index in group)
            else None,
        )
        for group in affected
    )


def verify(certificate: Path) -> dict[str, object]:
    archive = verify_file(certificate)
    cases = {
        case.name: case
        for case in parse_certificate(read_certificate(certificate).decode("ascii"))
    }
    p1 = cases[P1_LEAF]
    hard = [cases[name] for name in HARD_LEAVES]
    if (p1.delta_singletons, p1.delta_blocks, p1.flips) != (-5, 1, 6):
        raise AssertionError("P1 accounting vector changed")
    if any(
        (case.delta_singletons, case.delta_blocks, case.flips) != (-1, -2, 6)
        for case in hard
    ):
        raise AssertionError("hard P2 accounting vector changed")

    p1_groups = replay_ancestry(p1)
    hard_groups = [replay_ancestry(case) for case in hard]
    if tuple(group.kind for group in p1_groups) != ("BS", "BSS", "SS"):
        raise AssertionError(f"unexpected P1 merge ancestry: {p1_groups}")
    for name, groups in zip(HARD_LEAVES, hard_groups):
        if tuple(group.kind for group in groups) not in (("BB", "BBS"), ("BB", "SBB")):
            raise AssertionError(f"unexpected {name} merge ancestry: {groups}")
        for group in groups:
            source_tokens = group.token.split("+")
            exact_twos = sum(initial_run(token).exact_length == 2 for token in source_tokens)
            elastic_blocks = sum(
                initial_run(token).kind == "B"
                and initial_run(token).exact_length is None
                for token in source_tokens
            )
            if exact_twos != 1 or elastic_blocks != 1:
                raise AssertionError(
                    f"{name}: each hard merge must contain one exact-2 and one elastic block"
                )

    upper_w2 = 5 * A - 6 * C
    lower_w2 = Fraction(6 * C - A, 2)
    if not lower_w2 > upper_w2:
        raise AssertionError("candidate weights do not trigger the additive no-go")
    if not 11 * A < 18 * C:
        raise AssertionError("eliminated coefficient condition is not violated")

    return {
        "schema": "additive-exact-run-potential-no-go-v1",
        "verdict": "infeasible",
        "scope": "nonnegative potentials Phi=sum w(exact committed run length)",
        "archive_sha256": archive["sha256"],
        "p1_leaf": P1_LEAF,
        "p1_merge_groups": [group.kind for group in p1_groups],
        "hard_leaves": list(HARD_LEAVES),
        "hard_merge_groups": [
            [group.kind for group in groups] for groups in hard_groups
        ],
        "forced_w2_upper": upper_w2,
        "forced_w2_lower": str(lower_w2),
        "infeasible_gap": str(lower_w2 - upper_w2),
        "eliminated_condition": "11*A >= 18*C",
        "candidate_11A": 11 * A,
        "required_18C": 18 * C,
        "excluded_shortcut": True,
        "history_dependent_controller_still_open": True,
    }


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument(
        "--certificate",
        type=Path,
        default=Path("data/published_18_11_certificate.txt.gz"),
    )
    args = parser.parse_args(argv)
    print(json.dumps(verify(args.certificate), indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
