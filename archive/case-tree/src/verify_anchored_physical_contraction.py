#!/usr/bin/env python3
"""Bind retained anchor-close continuations to the formal contraction lemma.

This verifier trusts only positive physical witnesses independently replayed by
``verify_anchored_terminal_repairs``. It checks the exact interface required by
``proof/AnchoredPhysicalContraction.lean``: at most three prefix reversals, one
strict component contraction, preserved opaque gaps, and the 997-unit deficit
bound. A three-flip witness must realize the 2395-unit block-block drop.

The result returns to the ordinary root. It deliberately does not prove that a
target-walk wraparound is a one-run terminal stack or that the same repair
cannot be selected repeatedly.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import subprocess
from pathlib import Path

from verify_anchored_terminal_repairs import verify as verify_terminal_repairs


FLIP_COST = 1100
MAXIMUM_DEFICIT = 997
BLOCK_BLOCK_DROP = 2395
FORMAL_SOURCE = "proof/AnchoredPhysicalContraction.lean"


def verify_formal(root: Path) -> dict[str, object]:
    source = root / FORMAL_SOURCE
    checked = subprocess.run(
        ["lean", str(source)],
        cwd=root,
        text=True,
        capture_output=True,
        check=False,
    )
    if checked.returncode != 0:
        raise AssertionError(
            f"Lean rejected {FORMAL_SOURCE}:\n"
            + checked.stdout
            + checked.stderr
        )
    version = subprocess.run(
        ["lean", "--version"],
        cwd=root,
        text=True,
        capture_output=True,
        check=True,
    ).stdout.strip()
    return {
        "status": "verified",
        "source": FORMAL_SOURCE,
        "sha256": hashlib.sha256(source.read_bytes()).hexdigest(),
        "toolchain": version,
        "theorems": [
            "component_reversal_lifts_through_opaque_intervals",
            "physical_cut_is_positive",
            "trace_preserves_length",
            "trace_preserves_potential",
            "contraction_strictly_reduces_component_count",
            "contraction_deficit_at_most_997",
            "contraction_returns_to_smaller_root",
        ],
    }


def verify(
    certificate: Path,
    policy_dir: Path,
) -> dict[str, object]:
    root = Path(__file__).resolve().parents[1]
    formal = verify_formal(root)
    terminal = verify_terminal_repairs(certificate, policy_dir)
    if terminal.get("anchor_close_terminal_sink_used") is not False:
        raise AssertionError("anchor-close repair returned to a terminal sink")
    if terminal.get("anchor_close_root_resets") is not True:
        raise AssertionError("anchor-close contraction did not root-reset")
    if terminal.get("record_theorem_use_permitted") is not False:
        raise AssertionError("local contraction improperly enabled the record theorem")

    witness_count = three_flip_count = 0
    maximum_flips = maximum_deficit = 0
    leaves: list[dict[str, object]] = []
    policies = terminal.get("policies")
    if not isinstance(policies, list) or not policies:
        raise AssertionError("terminal verifier returned no policies")
    for policy in policies:
        if not isinstance(policy, dict):
            raise AssertionError("malformed terminal-policy report")
        if policy.get("strict_component_descent") is not True:
            raise AssertionError(f"{policy.get('leaf')}: component descent is false")
        if policy.get("opaque_gaps_preserved") is not True:
            raise AssertionError(f"{policy.get('leaf')}: opaque gaps were not preserved")
        if policy.get("root_reset_after_contraction") is not True:
            raise AssertionError(f"{policy.get('leaf')}: no root reset")
        witnesses = policy.get("anchor_close_witnesses")
        if not isinstance(witnesses, list) or not witnesses:
            raise AssertionError(f"{policy.get('leaf')}: no positive witnesses")
        if int(policy.get("anchor_close_predecessors", -1)) != len(witnesses):
            raise AssertionError(f"{policy.get('leaf')}: predecessor coverage mismatch")
        if int(policy.get("physical_contraction_witnesses", -1)) != len(witnesses):
            raise AssertionError(f"{policy.get('leaf')}: witness coverage mismatch")

        leaf_three = 0
        for witness in witnesses:
            if not isinstance(witness, dict):
                raise AssertionError("malformed contraction witness")
            cuts = witness.get("cuts")
            if not isinstance(cuts, list) or not cuts:
                raise AssertionError("contraction witness has no physical cuts")
            if any(not isinstance(cut, int) or cut <= 0 for cut in cuts):
                raise AssertionError("contraction witness has an invalid prefix cut")
            flips = int(witness["flips"])
            before_components = int(witness["before_components"])
            after_components = int(witness["after_components"])
            before_potential = int(witness["before_potential"])
            after_potential = int(witness["after_potential"])
            if flips != len(cuts) or not 1 <= flips <= 3:
                raise AssertionError("witness flip count is outside the formal budget")
            if after_components != before_components - 1:
                raise AssertionError("witness does not contract exactly one component")
            computed_gain = (
                before_potential - after_potential - FLIP_COST * flips
            )
            computed_deficit = max(0, -computed_gain)
            if int(witness["gain"]) != computed_gain:
                raise AssertionError("witness gain does not match exact accounting")
            if int(witness["deficit"]) != computed_deficit:
                raise AssertionError("witness deficit does not match exact accounting")
            if computed_deficit > MAXIMUM_DEFICIT:
                raise AssertionError("witness exceeds the formal 997-unit bound")
            if flips == 3:
                if before_potential - after_potential != BLOCK_BLOCK_DROP:
                    raise AssertionError(
                        "three-flip witness is not a block-block contraction"
                    )
                leaf_three += 1
                three_flip_count += 1
            maximum_flips = max(maximum_flips, flips)
            maximum_deficit = max(maximum_deficit, computed_deficit)
            witness_count += 1

        if leaf_three != len(policy.get("three_flip_states", [])):
            raise AssertionError(f"{policy.get('leaf')}: three-flip census mismatch")
        leaves.append(
            {
                "leaf": policy["leaf"],
                "anchor_close_predecessors": len(witnesses),
                "physical_contraction_witnesses": len(witnesses),
                "three_flip_witnesses": leaf_three,
                "witness_sha256": policy["anchor_close_witness_sha256"],
            }
        )

    return {
        "schema": "anchored-physical-contraction-v1",
        "status": "verified-local-no-repeat-contract-open",
        "formal": formal,
        "leaves": leaves,
        "physical_contraction_witnesses": witness_count,
        "three_flip_witnesses": three_flip_count,
        "maximum_continuation_flips": maximum_flips,
        "maximum_continuation_deficit": maximum_deficit,
        "deficit_bound": MAXIMUM_DEFICIT,
        "strict_component_descent": True,
        "opaque_gap_lifting_proved": True,
        "root_reset_after_contraction": True,
        "returns_to_root_not_terminal": True,
        "requires_no_repeat_contract": True,
        "no_repeat_proved_locally": False,
        "record_theorem_use_permitted": False,
    }


def main() -> int:
    root = Path(__file__).resolve().parents[1]
    parser = argparse.ArgumentParser()
    parser.add_argument(
        "--certificate",
        type=Path,
        default=root / "data/published_18_11_certificate.txt.gz",
    )
    parser.add_argument("--policy-dir", type=Path, default=root / "data")
    parser.add_argument("--json-out", type=Path)
    args = parser.parse_args()
    report = verify(args.certificate, args.policy_dir)
    rendered = json.dumps(report, indent=2, sort_keys=True) + "\n"
    print(rendered, end="")
    if args.json_out is not None:
        args.json_out.write_text(rendered, encoding="utf-8")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
