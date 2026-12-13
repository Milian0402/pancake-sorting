#!/usr/bin/env python3
"""Independently verify the complete exact one-return 9-9i policy."""
from __future__ import annotations

import argparse
import json
import tempfile
from pathlib import Path
from typing import Any

from verify_observed_one_return_9_9i_independent import (
    A,
    B,
    C,
    BASE,
    OBSERVATION_COST_MICRO,
    RETURN_DEBT,
    SCALE,
    Case,
    canonical,
    case_matches_row,
    path_slack,
    verify_certificate as verify_observed_certificate,
)

MODE_ORDER = (
    "core-g0-oldE-g0",
    "core-g1-oldE-g0",
    "core-g1-oldE-g1",
    "core-g2-oldE-g0",
    "core-g2-oldE-g1",
    "core-g2-oldE-g2",
    "core-g2-oldE-E",
    "core-g3-oldE-g0",
    "core-g3-oldE-g1",
    "core-g3-oldE-g2",
    "core-g3-oldE-g3",
    "core-g3-oldE-E",
)


def hidden_target_case() -> Case:
    return canonical(
        Case(
            (
                (0, 1),
                None,
                (2, 2),
                (3, 4),
                None,
                (5, 5),
                None,
                (6, 7),
                None,
            ),
            frozenset({(0, 4), (1, 2), (2, 5), (3, 7)}),
        )
    )


def tokens_with_gap_contents(
    base: Case, contents: tuple[tuple[tuple[int, int], ...], ...]
) -> tuple[tuple[int, int] | None, ...]:
    named = (
        base.tokens[0],
        base.tokens[2],
        base.tokens[3],
        base.tokens[5],
        base.tokens[7],
    )
    tokens: list[tuple[int, int] | None] = [named[0]]
    following = ((named[1], named[2]), (named[3],), (named[4],), ())
    for gap_index, after in enumerate(following):
        tokens.append(None)
        for token in contents[gap_index]:
            tokens.extend((token, None))
        tokens.extend(after)
    return tuple(tokens)


def exact_modes() -> tuple[tuple[str, Case], ...]:
    base = hidden_target_case()
    base_edges = set(base.edges)
    rows: list[tuple[str, Case]] = []
    for core_gap in range(4):
        old_e_choices: tuple[int | str, ...] = tuple(range(core_gap + 1))
        if core_gap >= 2:
            old_e_choices += ("new-E",)
        for old_e_choice in old_e_choices:
            next_id = 8
            if old_e_choice == "new-E":
                old_e = 5
            else:
                old_e = next_id
                next_id += 1
            core = (next_id, next_id + 1)
            contents: list[list[tuple[int, int]]] = [[], [], [], []]
            if isinstance(old_e_choice, int):
                contents[old_e_choice].append((old_e, old_e))
            contents[core_gap].append(core)
            case = canonical(
                Case(
                    tokens_with_gap_contents(
                        base, tuple(tuple(items) for items in contents)
                    ),
                    frozenset(base_edges | {(old_e, core[1])}),
                )
            )
            choice = "E" if old_e_choice == "new-E" else f"g{old_e_choice}"
            rows.append((f"core-g{core_gap}-oldE-{choice}", case))
    return tuple(rows)


def verify_certificate(path: Path) -> dict[str, Any]:
    certificate = json.loads(path.read_text(encoding="utf-8"))
    if certificate.get("schema") != "all-exact-one-return-9-9i-v2":
        raise ValueError("unexpected complete exact-return schema")
    if certificate.get("status") != (
        "all exact fine self-returns close after one traversal"
    ):
        raise ValueError("complete exact-return status changed")
    if certificate.get("weights") != {
        "singleton": A,
        "block": B,
        "flip": C,
    }:
        raise ValueError("complete certificate weights changed")
    if certificate.get("scale") != SCALE:
        raise ValueError("complete certificate scale changed")
    if certificate.get("return_debt") != RETURN_DEBT:
        raise ValueError("complete certificate return debt changed")
    if certificate.get("observation_cost_micro") != OBSERVATION_COST_MICRO:
        raise ValueError("complete certificate observation cost changed")
    if tuple(certificate.get("mode_order", ())) != MODE_ORDER:
        raise ValueError("complete certificate mode order changed")

    generated = exact_modes()
    if tuple(name for name, _case in generated) != MODE_ORDER:
        raise AssertionError("independent exact mode order changed")
    if generated[0][1] != BASE:
        raise AssertionError("observed base is not the first exact mode")

    rows = certificate.get("modes")
    if not isinstance(rows, list) or len(rows) != len(MODE_ORDER):
        raise ValueError("complete certificate does not contain twelve modes")

    fixed_slacks: list[int] = []
    fixed_depths: list[int] = []
    fixed_margins: list[int] = []
    observed_summary: dict[str, Any] | None = None

    for (name, case), row in zip(generated, rows):
        if not isinstance(row, dict) or row.get("mode") != name:
            raise ValueError(f"mode row order changed at {name}")
        if not case_matches_row(case, row):
            raise ValueError(f"independent case image changed at {name}")
        action = row.get("action")
        if name == "core-g0-oldE-g0":
            if action != "observe":
                raise ValueError("blocked mode did not use the observation policy")
            policy = row.get("policy")
            if not isinstance(policy, dict):
                raise ValueError("blocked mode is missing its policy")
            with tempfile.TemporaryDirectory() as directory:
                policy_path = Path(directory) / "observed-policy.json"
                policy_path.write_text(
                    json.dumps(policy, indent=2, sort_keys=True) + "\n",
                    encoding="utf-8",
                )
                checked = verify_observed_certificate(policy_path)
            if checked != {
                "verified": True,
                "observation_endpoint": 9,
                "children": 20,
                "terminal_branches": 20,
                "minimum_continuation_slack": 92,
                "maximum_continuation_flips": 8,
                "maximum_observations": 1,
                "minimum_net_margin_micro": 5176,
            }:
                raise ValueError("blocked-mode independent verification changed")
            observed_summary = policy["summary"]
        else:
            if action != "escape":
                raise ValueError(f"fixed mode {name} did not escape directly")
            raw_path = row.get("path")
            if not isinstance(raw_path, list) or not raw_path:
                raise ValueError(f"fixed mode {name} has no path")
            slack = path_slack(case, raw_path)
            if slack < 92 or row.get("slack") != slack:
                raise ValueError(f"fixed mode {name} has slack {slack}")
            margin = SCALE * (slack - RETURN_DEBT)
            if row.get("observations") != 0:
                raise ValueError(f"fixed mode {name} unexpectedly observes")
            if row.get("net_margin_micro") != margin:
                raise ValueError(f"fixed mode {name} margin is wrong")
            fixed_slacks.append(slack)
            fixed_depths.append(len(raw_path))
            fixed_margins.append(margin)

    if observed_summary is None:
        raise ValueError("blocked-mode observation policy was not checked")
    maximum_continuation = max(
        max(fixed_depths),
        int(observed_summary["maximum_continuation_flips"]),
    )
    summary = {
        "mode_count": len(rows),
        "fixed_mode_count": len(fixed_slacks),
        "observed_mode_count": 1,
        "terminal_branch_count": len(fixed_slacks)
        + int(observed_summary["terminal_branch_count"]),
        "minimum_continuation_slack": min(
            min(fixed_slacks),
            int(observed_summary["minimum_continuation_slack"]),
        ),
        "maximum_continuation_slack": max(
            max(fixed_slacks),
            int(observed_summary["maximum_continuation_slack"]),
        ),
        "maximum_continuation_flips": maximum_continuation,
        "maximum_observations": int(observed_summary["maximum_observations"]),
        "maximum_total_flips": 6 + maximum_continuation,
        "minimum_net_margin_micro": min(
            min(fixed_margins),
            int(observed_summary["minimum_net_margin_micro"]),
        ),
    }
    expected = {
        "mode_count": 12,
        "fixed_mode_count": 11,
        "observed_mode_count": 1,
        "terminal_branch_count": 31,
        "minimum_continuation_slack": 92,
        "maximum_continuation_slack": 688,
        "maximum_continuation_flips": 8,
        "maximum_observations": 1,
        "maximum_total_flips": 14,
        "minimum_net_margin_micro": 5176,
    }
    if summary != expected or certificate.get("summary") != expected:
        raise ValueError(f"complete exact-return summary changed: {summary}")

    return {
        "verified": True,
        **summary,
    }


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument(
        "certificate",
        type=Path,
        nargs="?",
        default=Path("data/all_exact_one_return_9_9i_certificate.json"),
    )
    args = parser.parse_args()
    print(json.dumps(verify_certificate(args.certificate), indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
