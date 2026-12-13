#!/usr/bin/env python3
"""Independent checker for the recursive 9-9i obstruction and repair.

This file imports neither the recurrence generator nor its replay helpers.  It
reconstructs the concrete permutations, the six archived prefix lengths, the
fine case-9 roles, and the guarded three-flip action directly.
"""

from __future__ import annotations

import argparse
import json
from pathlib import Path


TARGET = (1799, 2395, 1100)


def adjacent(left: int, right: int, size: int) -> bool:
    return (left - right) % size in (1, size - 1)


def runs(stack: tuple[int, ...]) -> tuple[tuple[int, ...], ...]:
    result: list[list[int]] = [[stack[0]]]
    for left, right in zip(stack, stack[1:]):
        if adjacent(left, right, len(stack)):
            result[-1].append(right)
        else:
            result.append([right])
    return tuple(tuple(run) for run in result)


def potential(stack: tuple[int, ...]) -> int:
    singleton, block, _ = TARGET
    return sum(singleton if len(run) == 1 else block for run in runs(stack))


def flip(stack: tuple[int, ...], cut: int) -> tuple[int, ...]:
    return tuple(reversed(stack[:cut])) + stack[cut:]


def nested(layer: int, depth: int) -> tuple[int, ...]:
    if layer > depth:
        return ()
    base = 10 * layer - 6
    return (
        (base + 3, base + 2, base + 8, base + 1, base + 5, base + 4)
        + nested(layer + 1, depth)
        + (base, base + 7, base + 6)
    )


def source(depth: int) -> tuple[int, ...]:
    size = 10 * depth + 7
    stack = (
        (1, 2, 10, 11, 3, size - 1, 0, 7, 6, 12, 5, 9, 8)
        + (nested(2, depth) if depth >= 2 else ())
        + (4, size - 3, size - 2)
        + tuple(range(10 * depth + 3, 12, -10))
    )
    if len(stack) != size or sorted(stack) != list(range(size)):
        raise ValueError(f"depth-{depth} source is not a permutation")
    return stack


def other_neighbor(endpoint: int, interior: int, size: int) -> int:
    candidates = ((endpoint - 1) % size, (endpoint + 1) % size)
    if interior == candidates[0]:
        return candidates[1]
    if interior == candidates[1]:
        return candidates[0]
    raise ValueError("interior is not a target neighbor")


def endpoint_role(value: int, decomposition: tuple[tuple[int, ...], ...]):
    index = next(i for i, run in enumerate(decomposition) if value in run)
    run = decomposition[index]
    if len(run) == 1:
        return "singleton", index
    if run[0] == value:
        return "left", index
    if run[-1] == value:
        return "right", index
    raise ValueError("outside target neighbor became internal")


def root_case(stack: tuple[int, ...]) -> int | None:
    decomposition = runs(stack)
    if len(decomposition) == 1:
        return None
    size = len(stack)
    top = decomposition[0]
    if len(top) == 1:
        kinds = [
            endpoint_role(value, decomposition)[0]
            for value in ((top[0] - 1) % size, (top[0] + 1) % size)
        ]
        if "singleton" in kinds:
            return 1
        if "left" in kinds:
            return 2
        return 3
    left = other_neighbor(top[0], top[1], size)
    right = other_neighbor(top[-1], top[-2], size)
    left_kind, left_index = endpoint_role(left, decomposition)
    right_kind, right_index = endpoint_role(right, decomposition)
    if left_kind == "singleton":
        return 4
    if left_kind == "left":
        return 5
    if right_kind == "left":
        return 6
    if right_kind == "right":
        return 7
    return 8 if left_index < right_index else 9


def case_9_roles(stack: tuple[int, ...]) -> dict[str, int]:
    if root_case(stack) != 9:
        raise ValueError("successor is not case 9")
    decomposition = runs(stack)
    size = len(stack)
    top = decomposition[0]
    b, c = top[0], top[-1]
    a = other_neighbor(b, top[1], size)
    d = other_neighbor(c, top[-2], size)
    a_kind, a_index = endpoint_role(a, decomposition)
    d_kind, d_index = endpoint_role(d, decomposition)
    if a_kind != "right" or d_kind != "singleton" or d_index >= a_index:
        raise ValueError("case-9 role reconstruction failed")
    i = decomposition[a_index][0]
    e = other_neighbor(d, c, size)
    h = other_neighbor(i, decomposition[a_index][1], size)
    return {"A": a, "B": b, "C": c, "D": d, "E": e, "H": h, "I": i}


def exact_source_segments(
    stack: tuple[int, ...], roles: dict[str, int]
) -> tuple[int, int, int, int]:
    decomposition = runs(stack)
    positions = {value: index for index, value in enumerate(stack)}
    by_value = {value: run for run in decomposition for value in run}
    if decomposition[0][0] != roles["B"] or decomposition[0][-1] != roles["C"]:
        raise ValueError("top block does not match 9-9i")
    d_index = decomposition.index((roles["D"],))
    ia = by_value[roles["A"]]
    ia_index = decomposition.index(ia)
    e_index = decomposition.index((roles["E"],))
    h_run = by_value[roles["H"]]
    h_index = decomposition.index(h_run)
    if (
        ia[0] != roles["I"]
        or ia[-1] != roles["A"]
        or h_run[-1] != roles["H"]
        or d_index + 1 != ia_index
        or not (ia_index < e_index < h_index)
    ):
        raise ValueError("stack does not match exact 9-9i order")
    top_length = len(decomposition[0])
    x = positions[roles["D"]] - top_length
    w = len(stack) - positions[roles["H"]] - 1
    return top_length, len(ia), x, w


def archived_replay(
    stack: tuple[int, ...], roles: dict[str, int]
) -> tuple[tuple[int, ...], tuple[int, ...], int]:
    top, ia, x, w = exact_source_segments(stack, roles)
    size = len(stack)
    cuts = (
        top + x + 1 + ia,
        size - w,
        size - ia - w,
        1 + x,
        size - w,
        size - (top + 1) - x - w,
    )
    initial = potential(stack)
    current = stack
    for cut in cuts:
        current = flip(current, cut)
    return current, cuts, initial - potential(current) - TARGET[2] * 6


def run_ends(decomposition: tuple[tuple[int, ...], ...]) -> tuple[int, ...]:
    result = []
    total = 0
    for run in decomposition:
        total += len(run)
        result.append(total)
    return tuple(result)


def guarded_options(stack: tuple[int, ...]):
    decomposition = runs(stack)
    if len(decomposition) < 6 or len(decomposition[0]) < 2:
        return []
    ends = run_ends(decomposition)
    result = []
    for d_index in range(2, len(decomposition) - 2):
        d = decomposition[d_index]
        if len(d) != 1 or len(decomposition[d_index + 1]) < 2:
            continue
        if not adjacent(decomposition[0][-1], d[0], len(stack)):
            continue
        g = decomposition[d_index - 1]
        for t_index in range(d_index + 2, len(decomposition)):
            t = decomposition[t_index]
            if len(g) == len(t) == 1:
                continue
            if not adjacent(g[-1], t[0], len(stack)):
                continue
            cuts = (ends[0], ends[d_index - 1], ends[t_index - 1])
            current = stack
            initial = potential(stack)
            for cut in cuts:
                current = flip(current, cut)
            gain = initial - potential(current) - 3 * TARGET[2]
            if gain < 2 * TARGET[0] - 3 * TARGET[2]:
                raise ValueError("guarded action missed a guaranteed merge")
            result.append((cuts, gain))
    return sorted(result)


def generated(maximum_depth: int) -> dict[str, object]:
    families = []
    for depth in range(1, maximum_depth + 1):
        stack = source(depth)
        size = len(stack)
        roles = {
            "A": 0,
            "B": 1,
            "C": 2,
            "D": 3,
            "E": 4,
            "H": size - 2,
            "I": size - 1,
        }
        steps = []
        fine_returns = 0
        for stage in range(depth + 2):
            options = guarded_options(stack)
            if not options:
                raise ValueError(f"depth {depth} stage {stage} has no guard")
            guarded_cuts, guarded_gain = options[0]
            final, cuts, gain = archived_replay(stack, roles)
            fine = root_case(final) == 9
            if fine:
                next_roles = case_9_roles(final)
                try:
                    exact_source_segments(final, next_roles)
                except ValueError:
                    fine = False
            steps.append(
                {
                    "stage": stage,
                    "archived_cuts": list(cuts),
                    "archived_gain": gain,
                    "fine_return": fine,
                    "guarded_cuts": list(guarded_cuts),
                    "guarded_gain": guarded_gain,
                }
            )
            if not fine:
                break
            fine_returns += 1
            stack = final
            roles = next_roles
        if fine_returns != depth:
            raise ValueError(f"depth {depth} produced {fine_returns} fine returns")
        families.append(
            {
                "depth": depth,
                "size": size,
                "fine_returns": fine_returns,
                "archived_gains": [step["archived_gain"] for step in steps],
                "guarded_gains": [step["guarded_gain"] for step in steps],
                "steps": steps,
            }
        )
    return {
        "weights": list(TARGET),
        "maximum_depth_checked": maximum_depth,
        "arbitrary_depth_construction": True,
        "guarded_action": "after-top,before-D,before-attached-T",
        "worst_guarded_gain": 2 * TARGET[0] - 3 * TARGET[2],
        "families": families,
    }


def verify(path: Path) -> dict[str, object]:
    report = json.loads(path.read_text(encoding="utf-8"))
    maximum_depth = report.get("maximum_depth_checked")
    if not isinstance(maximum_depth, int) or maximum_depth < 1:
        raise ValueError("invalid maximum recurrence depth")
    expected = generated(maximum_depth)
    if report != expected:
        raise ValueError("recurrence report differs from independent replay")
    return {
        "maximum_depth_checked": maximum_depth,
        "families_verified": len(expected["families"]),
        "largest_stack": expected["families"][-1]["size"],
        "arbitrary_depth_formula_checked": True,
        "worst_guarded_gain": expected["worst_guarded_gain"],
    }


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("report", type=Path)
    args = parser.parse_args()
    print(json.dumps(verify(args.report), sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
