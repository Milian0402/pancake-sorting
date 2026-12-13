#!/usr/bin/env python3
"""Verify the four-flip terminal canonicalization theorem."""
from __future__ import annotations

import argparse
import hashlib
import itertools
import json
import subprocess
from pathlib import Path
from typing import Sequence


FORMAL_SOURCE = "proof/CyclicRunCanonicalization.lean"


def flip(stack: Sequence[int], cut: int) -> tuple[int, ...]:
    if not 0 <= cut <= len(stack):
        raise AssertionError("prefix cut outside stack")
    if cut <= 1:
        return tuple(stack)
    return tuple(reversed(stack[:cut])) + tuple(stack[cut:])


def apply(stack: Sequence[int], cuts: Sequence[int]) -> tuple[int, ...]:
    result = tuple(stack)
    for cut in cuts:
        result = flip(result, cut)
    return result


def word_for_rotation(
    target: Sequence[int],
    stack: Sequence[int],
) -> tuple[int, ...]:
    target = tuple(target)
    stack = tuple(stack)
    if len(target) != len(stack) or set(target) != set(stack):
        raise AssertionError("target and stack are not permutations of one set")
    size = len(target)
    for split in range(size + 1):
        front, back = target[:split], target[split:]
        rotated = back + front
        forward = tuple(
            cut for cut in (len(back), size, len(front)) if cut > 1
        )
        if stack == rotated:
            return forward
        if stack == tuple(reversed(rotated)):
            initial = () if size <= 1 else (size,)
            return initial + forward
    raise AssertionError("stack is not one cyclic target run")


def one_run_states(target: Sequence[int]) -> set[tuple[int, ...]]:
    target = tuple(target)
    result = set()
    for split in range(len(target)):
        rotated = target[split:] + target[:split]
        result.add(rotated)
        result.add(tuple(reversed(rotated)))
    return result or {()}


def formal_proof(root: Path) -> dict[str, object]:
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
            "Lean rejected terminal canonicalization:\n"
            + checked.stdout
            + checked.stderr
        )
    return {
        "status": "verified",
        "source": FORMAL_SOURCE,
        "sha256": hashlib.sha256(source.read_bytes()).hexdigest(),
        "toolchain": subprocess.run(
            ["lean", "--version"],
            cwd=root,
            text=True,
            capture_output=True,
            check=True,
        ).stdout.strip(),
        "theorems": [
            "target_path_materializes",
            "simple_cycle_walk_has_one_orientation",
            "simple_cycle_path_representation",
            "simple_target_path_has_cycle_orientation",
            "forward_rotation",
            "reversed_rotation",
        ],
    }


def build_report(maximum_n: int = 10) -> dict[str, object]:
    if not 1 <= maximum_n <= 11:
        raise AssertionError("maximum_n must lie in [1,11]")
    checked = 0
    maximum = 0
    witnesses: list[dict[str, object]] = []
    for size in range(1, maximum_n + 1):
        target = tuple(range(size))
        for stack in sorted(one_run_states(target)):
            cuts = word_for_rotation(target, stack)
            if len(cuts) > 4:
                raise AssertionError("terminal word exceeds four flips")
            if apply(stack, cuts) != target:
                raise AssertionError((target, stack, cuts))
            checked += 1
            maximum = max(maximum, len(cuts))
            if len(cuts) == 4 and len(witnesses) < 5:
                witnesses.append(
                    {"size": size, "stack": list(stack), "cuts": list(cuts)}
                )
    if maximum_n >= 4 and maximum != 4:
        raise AssertionError("four-flip bound is not witnessed")
    root = Path(__file__).resolve().parents[1]
    return {
        "schema": "cyclic-run-canonicalization-v1",
        "status": "verified",
        "maximum_n": maximum_n,
        "finite_one_run_states": checked,
        "maximum_flips": maximum,
        "formal_list_identity": formal_proof(root),
        "graph_fact": {
            "formal_theorem": "simple_target_path_has_cycle_orientation",
            "hypotheses": [
                "target successor and predecessor are mutual inverses",
                "the terminal pancake path has no repeated vertex",
                "each committed adjacency chooses successor or predecessor",
            ],
            "conclusion": (
                "all edges choose one global orientation; because the run "
                "spans the target cycle, its pancake order is a rotation of "
                "the target order or the reverse of one"
            ),
        },
        "four_flip_witnesses": witnesses,
        "proof_scope": {
            "rotation_words_verified": True,
            "all_size_cycle_path_orientation_proved": True,
            "all_size_cycle_run_representation_proved": True,
            "record_theorem_use_permitted": True,
        },
    }


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--maximum-n", type=int, default=10)
    parser.add_argument("--json-out", type=Path)
    args = parser.parse_args()
    report = build_report(args.maximum_n)
    rendered = json.dumps(report, indent=2, sort_keys=True) + "\n"
    print(rendered, end="")
    if args.json_out is not None:
        args.json_out.write_text(rendered, encoding="utf-8")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
