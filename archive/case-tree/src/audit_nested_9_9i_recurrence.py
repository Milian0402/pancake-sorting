#!/usr/bin/env python3
"""Audit an unbounded 9-9i return family and a guarded replacement.

The archived six-flip action can return to the exact same attachment mode an
arbitrary number of times.  This file gives an explicit recursive family of
such stacks.  It also checks a three-flip boundary action which is available
at every displayed stage and pays at the near-record weights.

The replacement is more general than the example family.  Write the initial
run word as

    P  G  D  Q  M  T  ...

where P and Q are blocks, G and M are nonempty run words, D is a singleton,
and T is a run.  The bottom endpoint of P is the target partner of D, and the
bottom endpoint of G is the target partner of the top endpoint of T.  At least
one of the last run of G and T must be a block.  Reversing the prefixes ending
after P, before D, and before T removes D and then joins G to T.  Every other
run is only transported or reversed.  An accidental merge on the first flip
can only add credit.
"""

from __future__ import annotations

import argparse
import json
from dataclasses import asdict, dataclass

from audit_hidden_target_refinement import (
    canonical_source_roles,
    case_9_roles,
    replay_published_macro,
)
from audit_root_case_classifier import maximal_runs


TARGET = (1799, 2395, 1100)


@dataclass(frozen=True, slots=True)
class GuardedReplacement:
    cuts: tuple[int, int, int]
    first_landing: tuple[int, int]
    planned_landings: tuple[tuple[int, int], tuple[int, int]]
    accidental_first_merge: bool
    gain: int
    final: tuple[int, ...]


@dataclass(frozen=True, slots=True)
class ChainStep:
    stage: int
    archived_cuts: tuple[int, ...]
    archived_gain: int
    fine_return: bool
    guarded_cuts: tuple[int, int, int]
    guarded_gain: int


def adjacent(left: int, right: int, size: int) -> bool:
    return (left - right) % size in (1, size - 1)


def potential(stack: tuple[int, ...]) -> int:
    singleton, block, _ = TARGET
    return sum(
        singleton if len(run) == 1 else block for run in maximal_runs(stack)
    )


def flip(stack: tuple[int, ...], cut: int) -> tuple[int, ...]:
    return tuple(reversed(stack[:cut])) + stack[cut:]


def nested_payload(layer: int, depth: int) -> tuple[int, ...]:
    """Return layers ``layer..depth`` of the explicit recurrence family."""
    if layer > depth:
        return ()
    base = 10 * layer - 6
    return (
        (base + 3, base + 2, base + 8, base + 1, base + 5, base + 4)
        + nested_payload(layer + 1, depth)
        + (base, base + 7, base + 6)
    )


def recurrence_source(depth: int) -> tuple[int, ...]:
    """An exact 9-9i source with ``depth`` successive fine returns."""
    if depth < 1:
        raise ValueError("recurrence depth must be positive")
    size = 10 * depth + 7
    inner = nested_payload(2, depth) if depth >= 2 else ()
    tail = tuple(range(10 * depth + 3, 12, -10))
    stack = (
        (1, 2, 10, 11, 3, size - 1, 0, 7, 6, 12, 5, 9, 8)
        + inner
        + (4, size - 3, size - 2)
        + tail
    )
    if len(stack) != size or set(stack) != set(range(size)):
        raise AssertionError("recursive source is not a permutation")
    return stack


def _run_ends(runs: tuple[tuple[int, ...], ...]) -> tuple[int, ...]:
    total = 0
    ends = []
    for run in runs:
        total += len(run)
        ends.append(total)
    return tuple(ends)


def guarded_replacements(
    stack: tuple[int, ...],
) -> tuple[GuardedReplacement, ...]:
    """Find every instance of the three-boundary replacement guard.

    The search is only a recognizer.  ``replay_guarded_replacement`` below
    rechecks the claimed landings on the concrete pancake word.
    """
    runs = maximal_runs(stack)
    if len(runs) < 6 or len(runs[0]) < 2:
        return ()
    ends = _run_ends(runs)
    size = len(stack)
    found: list[GuardedReplacement] = []
    for d_index in range(2, len(runs) - 2):
        d_run = runs[d_index]
        if len(d_run) != 1 or len(runs[d_index + 1]) < 2:
            continue
        if not adjacent(runs[0][-1], d_run[0], size):
            continue
        g_last = runs[d_index - 1]
        for t_index in range(d_index + 2, len(runs)):
            t_run = runs[t_index]
            if len(g_last) == 1 and len(t_run) == 1:
                continue
            if not adjacent(g_last[-1], t_run[0], size):
                continue
            cuts = (ends[0], ends[d_index - 1], ends[t_index - 1])
            try:
                proof = replay_guarded_replacement(stack, cuts)
            except ValueError:
                continue
            found.append(proof)
    return tuple(sorted(found, key=lambda row: row.cuts))


def replay_guarded_replacement(
    stack: tuple[int, ...], cuts: tuple[int, int, int]
) -> GuardedReplacement:
    """Replay and verify the local three-flip theorem on a concrete stack."""
    runs = maximal_runs(stack)
    ends = _run_ends(runs)
    if cuts[0] not in ends or cuts[1] not in ends or cuts[2] not in ends:
        raise ValueError("all guarded cuts must be initial maximal-run boundaries")
    if not cuts[0] < cuts[1] < cuts[2] < len(stack):
        raise ValueError("guarded cuts must be strictly increasing proper prefixes")

    p_index = ends.index(cuts[0])
    g_index = ends.index(cuts[1])
    t_predecessor = ends.index(cuts[2])
    if p_index != 0 or g_index < 1 or t_predecessor < g_index + 2:
        raise ValueError("cuts do not have the P/G/D/Q/M/T layout")
    p_run = runs[0]
    g_last = runs[g_index]
    d_run = runs[g_index + 1]
    q_run = runs[g_index + 2]
    t_run = runs[t_predecessor + 1]
    if len(p_run) < 2 or len(d_run) != 1 or len(q_run) < 2:
        raise ValueError("P/Q must be blocks and D must be a singleton")
    if len(g_last) == 1 and len(t_run) == 1:
        raise ValueError("the G/T landing must contain a block")
    size = len(stack)
    if not adjacent(p_run[-1], d_run[0], size):
        raise ValueError("P does not land on its declared singleton partner")
    if not adjacent(g_last[-1], t_run[0], size):
        raise ValueError("G does not land on its declared T partner")

    first_landing = (p_run[0], runs[1][0])
    planned = ((p_run[-1], d_run[0]), (g_last[-1], t_run[0]))
    initial_potential = potential(stack)
    current = stack
    for cut in cuts:
        current = flip(current, cut)
    gain = initial_potential - potential(current) - TARGET[2] * len(cuts)
    if gain < 2 * TARGET[0] - 3 * TARGET[2]:
        raise ValueError("guarded replacement lost its two guaranteed merges")
    return GuardedReplacement(
        cuts=cuts,
        first_landing=first_landing,
        planned_landings=planned,
        accidental_first_merge=adjacent(*first_landing, size),
        gain=gain,
        final=current,
    )


def recurrence_chain(depth: int) -> tuple[ChainStep, ...]:
    stack = recurrence_source(depth)
    roles = canonical_source_roles(len(stack), 2, 2, 2, len(stack) - 8)
    rows: list[ChainStep] = []
    for stage in range(depth + 2):
        guards = guarded_replacements(stack)
        if not guards:
            raise ValueError(f"stage {stage} lost its paying guarded action")
        guard = guards[0]
        archived = replay_published_macro(stack, roles)
        rows.append(
            ChainStep(
                stage=stage,
                archived_cuts=archived.cuts,
                archived_gain=archived.gain,
                fine_return=archived.fine_self_return,
                guarded_cuts=guard.cuts,
                guarded_gain=guard.gain,
            )
        )
        if not archived.fine_self_return:
            break
        stack = archived.final
        roles = case_9_roles(stack)
    if sum(row.fine_return for row in rows) != depth:
        raise ValueError("recursive family no longer has the declared return depth")
    return tuple(rows)


def build_report(maximum_depth: int) -> dict[str, object]:
    if maximum_depth < 1:
        raise ValueError("maximum depth must be positive")
    families = []
    for depth in range(1, maximum_depth + 1):
        rows = recurrence_chain(depth)
        families.append(
            {
                "depth": depth,
                "size": len(recurrence_source(depth)),
                "fine_returns": sum(row.fine_return for row in rows),
                "archived_gains": [row.archived_gain for row in rows],
                "guarded_gains": [row.guarded_gain for row in rows],
                "steps": [asdict(row) for row in rows],
            }
        )
    return {
        "weights": TARGET,
        "maximum_depth_checked": maximum_depth,
        "arbitrary_depth_construction": True,
        "guarded_action": "after-top,before-D,before-attached-T",
        "worst_guarded_gain": 2 * TARGET[0] - 3 * TARGET[2],
        "families": families,
    }


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--maximum-depth", type=int, default=12)
    parser.add_argument("--output")
    args = parser.parse_args()
    rendered = json.dumps(build_report(args.maximum_depth), indent=2) + "\n"
    print(rendered, end="")
    if args.output:
        from pathlib import Path

        Path(args.output).write_text(rendered, encoding="utf-8")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
