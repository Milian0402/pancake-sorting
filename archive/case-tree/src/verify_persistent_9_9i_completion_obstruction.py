#!/usr/bin/env python3
"""Replay a legal completion defeating the coarse 9-9i mode certificate.

This verifier imports neither the mode constructor nor the gap-end verifier.
It binds the witness to the committed mode and path, then compares the tracked
symbolic partition with the true maximal runs of one completed target cycle.
"""
from __future__ import annotations

import argparse
import csv
import json
from pathlib import Path

MODE_ID = "exact-double-0"
SINGLETON = 1799
BLOCK = 2395
FLIP = 1100
SCALE = 64
TWO_RETURN_DEBT_MICRO = 1408

TOKENS: tuple[tuple[int, int] | None, ...] = (
    (0, 1),
    None,
    (2, 2),
    None,
    (3, 3),
    None,
    (4, 4),
    (5, 6),
    None,
    (7, 7),
    None,
    (8, 9),
    None,
    (10, 11),
    None,
    (12, 13),
    None,
)
DECLARED = frozenset({(0, 6), (1, 4), (2, 9), (3, 11), (4, 7), (5, 13)})
OBJECT_CUTS = (12, 9, 11, 6, 14, 8, 11)
TARGET_CYCLE = (12, 13, 5, 6, 0, 1, 4, 7, 8, 9, 2, 3, 11, 10)
COMPLETION = frozenset({(2, 3), (7, 8), (10, 12)})
EXPECTED_PHYSICAL_CUTS = (10, 7, 10, 6, 14, 6, 13)
EXPECTED_FINAL = (8, 9, 2, 1, 0, 6, 5, 13, 12, 11, 10, 3, 4, 7)
EXPECTED_SYMBOLIC_SLACK = 92
EXPECTED_HIDDEN_INITIAL_DEBIT = 3002
EXPECTED_ACTUAL_SLACK = -2910
EXPECTED_ACTUAL_BATCH_MARGIN_MICRO = -187648


def edge(a: int, b: int) -> tuple[int, int]:
    return (a, b) if a < b else (b, a)


def parse_tokens(text: str) -> tuple[tuple[int, int] | None, ...]:
    result: list[tuple[int, int] | None] = []
    for item in text.split(";"):
        if item == "g":
            result.append(None)
        else:
            left, right = map(int, item.split(","))
            result.append((left, right))
    return tuple(result)


def parse_edges(text: str) -> frozenset[tuple[int, int]]:
    if not text:
        return frozenset()
    return frozenset(edge(*map(int, item.split("-"))) for item in text.split(","))


def check_artifacts(data_dir: Path) -> None:
    with (data_dir / "persistent_9_9i_two_return_modes.tsv").open(
        newline=""
    ) as handle:
        modes = {
            row["id"]: (parse_tokens(row["tokens"]), parse_edges(row["edges"]))
            for row in csv.DictReader(handle, delimiter="\t")
        }
    with (data_dir / "persistent_9_9i_two_return_fixed_paths.tsv").open(
        newline=""
    ) as handle:
        paths = {
            row["id"]: (
                int(row["depth"]),
                tuple(map(int, row["path"].split(","))),
            )
            for row in csv.DictReader(handle, delimiter="\t")
        }
    if modes.get(MODE_ID) != (TOKENS, DECLARED):
        raise AssertionError("counterexample no longer matches the committed mode")
    if paths.get(MODE_ID) != (len(OBJECT_CUTS), OBJECT_CUTS):
        raise AssertionError("counterexample no longer matches the committed path")


def cycle_edges(cycle: tuple[int, ...]) -> frozenset[tuple[int, int]]:
    return frozenset(
        edge(cycle[index], cycle[(index + 1) % len(cycle)])
        for index in range(len(cycle))
    )


def token_edges() -> frozenset[tuple[int, int]]:
    return frozenset(
        edge(token[0], token[1])
        for token in TOKENS
        if token is not None and token[0] != token[1]
    )


def initial_objects() -> tuple[tuple[str, tuple[int, ...]], ...]:
    objects: list[tuple[str, tuple[int, ...]]] = []
    for token in TOKENS:
        if token is None:
            objects.append(("gap", ()))
        elif token[0] == token[1]:
            objects.append(("token", (token[0],)))
        else:
            objects.append(("token", token))
    return tuple(objects)


def reverse_object(
    obj: tuple[str, tuple[int, ...]],
) -> tuple[str, tuple[int, ...]]:
    kind, word = obj
    return kind, tuple(reversed(word))


def object_step(
    state: tuple[tuple[str, tuple[int, ...]], ...], cut: int
) -> tuple[tuple[tuple[str, tuple[int, ...]], ...], int]:
    if not 0 < cut <= len(state):
        raise AssertionError(f"invalid object cut {cut} for {len(state)} objects")
    physical_cut = sum(
        len(word) for kind, word in state[:cut] if kind == "token"
    )
    sequence = tuple(reverse_object(obj) for obj in reversed(state[:cut])) + state[cut:]
    collapsed: list[tuple[str, tuple[int, ...]]] = []
    for kind, word in sequence:
        if kind == "token" and collapsed and collapsed[-1][0] == "token":
            previous = collapsed[-1][1]
            if edge(previous[-1], word[0]) in DECLARED:
                collapsed[-1] = ("token", previous + word)
                continue
        collapsed.append((kind, word))
    return tuple(collapsed), physical_cut


def flatten(state: tuple[tuple[str, tuple[int, ...]], ...]) -> tuple[int, ...]:
    return tuple(
        value for kind, word in state if kind == "token" for value in word
    )


def flip(stack: tuple[int, ...], cut: int) -> tuple[int, ...]:
    return tuple(reversed(stack[:cut])) + stack[cut:]


def maximal_runs(
    stack: tuple[int, ...], target_edges: frozenset[tuple[int, int]]
) -> tuple[tuple[int, ...], ...]:
    result: list[list[int]] = [[stack[0]]]
    for left, right in zip(stack, stack[1:]):
        if edge(left, right) in target_edges:
            result[-1].append(right)
        else:
            result.append([right])
    return tuple(tuple(run) for run in result)


def potential(parts: tuple[tuple[int, ...], ...]) -> int:
    return sum(SINGLETON if len(part) == 1 else BLOCK for part in parts)


def partition_parts(
    state: tuple[tuple[str, tuple[int, ...]], ...]
) -> tuple[tuple[int, ...], ...]:
    return tuple(word for kind, word in state if kind == "token")


def physically_present(
    stack: tuple[int, ...], candidates: frozenset[tuple[int, int]]
) -> frozenset[tuple[int, int]]:
    return frozenset(
        edge(left, right)
        for left, right in zip(stack, stack[1:])
        if edge(left, right) in candidates
    )


def verify(data_dir: Path = Path("data")) -> dict[str, object]:
    check_artifacts(data_dir)

    labels = sorted(
        {value for token in TOKENS if token is not None for value in token}
    )
    if labels != list(range(14)) or sorted(TARGET_CYCLE) != list(range(14)):
        raise AssertionError("witness is not Hamiltonian on labels 0 through 13")
    target_edges = cycle_edges(TARGET_CYCLE)
    required = token_edges() | DECLARED
    if not required <= target_edges or target_edges - required != COMPLETION:
        raise AssertionError("target cycle is not the claimed legal completion")

    objects = initial_objects()
    initial_partition_potential = potential(partition_parts(objects))
    stack = flatten(objects)
    initial_stack = stack
    physical_cuts: list[int] = []
    for object_cut in OBJECT_CUTS:
        objects, physical_cut = object_step(objects, object_cut)
        if physical_cut < 2:
            raise AssertionError("certificate uses an empty or one-pancake reversal")
        physical_cuts.append(physical_cut)
        stack = flip(stack, physical_cut)
        if stack != flatten(objects):
            raise AssertionError("symbolic and physical replay diverged")

    if tuple(physical_cuts) != EXPECTED_PHYSICAL_CUTS or stack != EXPECTED_FINAL:
        raise AssertionError("physical replay changed")

    initial_runs = maximal_runs(initial_stack, target_edges)
    final_runs = maximal_runs(stack, target_edges)
    initial_actual_potential = potential(initial_runs)
    final_partition_potential = potential(partition_parts(objects))
    final_actual_potential = potential(final_runs)
    initial_hidden = physically_present(initial_stack, COMPLETION)
    final_hidden = physically_present(stack, COMPLETION)

    symbolic_slack = (
        initial_partition_potential
        - final_partition_potential
        - FLIP * len(OBJECT_CUTS)
    )
    hidden_initial_debit = initial_partition_potential - initial_actual_potential
    hidden_final_debit = final_partition_potential - final_actual_potential
    actual_slack = (
        initial_actual_potential - final_actual_potential - FLIP * len(OBJECT_CUTS)
    )
    symbolic_batch = SCALE * symbolic_slack - TWO_RETURN_DEBT_MICRO
    actual_batch = SCALE * actual_slack - TWO_RETURN_DEBT_MICRO
    hidden_ss_credit = 2 * SINGLETON - BLOCK
    hidden_sb_credit = SINGLETON

    if symbolic_slack != EXPECTED_SYMBOLIC_SLACK:
        raise AssertionError("symbolic slack changed")
    if initial_hidden != frozenset({(2, 3), (7, 8)}) or final_hidden:
        raise AssertionError("hidden completion bonds changed")
    if hidden_initial_debit != hidden_ss_credit + hidden_sb_credit:
        raise AssertionError("hidden debit is not the expected SS plus SB credit")
    if (
        hidden_initial_debit != EXPECTED_HIDDEN_INITIAL_DEBIT
        or hidden_final_debit != 0
    ):
        raise AssertionError("hidden debit changed")
    if actual_slack != symbolic_slack - hidden_initial_debit + hidden_final_debit:
        raise AssertionError("hidden-bond accounting identity failed")
    if (
        actual_slack != EXPECTED_ACTUAL_SLACK
        or actual_batch != EXPECTED_ACTUAL_BATCH_MARGIN_MICRO
    ):
        raise AssertionError("counterexample margin changed")
    if not symbolic_batch > 0 or not actual_batch < 0:
        raise AssertionError("witness no longer separates symbolic and actual payment")

    return {
        "status": "counterexample",
        "mode_id": MODE_ID,
        "target_cycle": list(TARGET_CYCLE),
        "completion_edges": [list(item) for item in sorted(COMPLETION)],
        "initial_hidden_bonds": [list(item) for item in sorted(initial_hidden)],
        "final_hidden_bonds": [list(item) for item in sorted(final_hidden)],
        "object_cuts": list(OBJECT_CUTS),
        "physical_cuts": physical_cuts,
        "initial_stack": list(initial_stack),
        "final_stack": list(stack),
        "initial_runs": [list(run) for run in initial_runs],
        "final_runs": [list(run) for run in final_runs],
        "initial_partition_potential": initial_partition_potential,
        "initial_actual_potential": initial_actual_potential,
        "final_partition_potential": final_partition_potential,
        "final_actual_potential": final_actual_potential,
        "symbolic_slack": symbolic_slack,
        "hidden_ss_credit": hidden_ss_credit,
        "hidden_sb_credit": hidden_sb_credit,
        "hidden_initial_debit": hidden_initial_debit,
        "hidden_final_debit": hidden_final_debit,
        "actual_slack": actual_slack,
        "two_return_debt_micro": TWO_RETURN_DEBT_MICRO,
        "symbolic_batch_margin_micro": symbolic_batch,
        "actual_batch_margin_micro": actual_batch,
    }


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--data-dir", type=Path, default=Path("data"))
    parser.add_argument("--json-out", type=Path)
    args = parser.parse_args()
    report = verify(args.data_dir)
    rendered = json.dumps(report, indent=2, sort_keys=True) + "\n"
    print(rendered, end="")
    if args.json_out is not None:
        args.json_out.parent.mkdir(parents=True, exist_ok=True)
        args.json_out.write_text(rendered, encoding="utf-8")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
