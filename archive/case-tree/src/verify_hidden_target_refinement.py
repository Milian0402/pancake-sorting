#!/usr/bin/env python3
"""Independently verify the bounded concrete 9-9i return-map census.

This checker does not import the audit generator.  It reconstructs every
canonical small realization directly, replays the six physical prefix cuts
from segment lengths, derives root case 9 from concrete maximal runs, checks
bounded fine recurrence through size 14, and re-finds every retained paying
escape by breadth-first search.  It also independently replays the explicit
size-16 fine recurrence that rules out promoting the bounded nonrecurrence to
an all-size claim.
"""

from __future__ import annotations

import argparse
import itertools
import json
from collections import deque
from pathlib import Path


TARGET = (1799, 2395, 1100)
EXPECTED_PER_SIZE = {
    "9": {"realizations": 1, "replayed": 1, "case_9": 0, "paying": 0},
    "10": {"realizations": 9, "replayed": 9, "case_9": 0, "paying": 2},
    "11": {"realizations": 68, "replayed": 68, "case_9": 0, "paying": 18},
    "12": {"realizations": 538, "replayed": 538, "case_9": 0, "paying": 136},
    "13": {"realizations": 4659, "replayed": 4659, "case_9": 8, "paying": 1076},
    "14": {"realizations": 44351, "replayed": 44351, "case_9": 121, "paying": 9318},
}

EXACT_RECURRENCE_SOURCE = (
    1, 2, 10, 11, 3, 15, 0, 7, 6, 12, 5, 9, 8, 4, 13, 14,
)


def adjacent(left: int, right: int, size: int) -> bool:
    return (left - right) % size in (1, size - 1)


def runs(stack: tuple[int, ...]) -> tuple[tuple[int, ...], ...]:
    size = len(stack)
    result: list[list[int]] = [[stack[0]]]
    for left, right in zip(stack, stack[1:]):
        if adjacent(left, right, size):
            result[-1].append(right)
        else:
            result.append([right])
    return tuple(tuple(run) for run in result)


def potential(stack: tuple[int, ...]) -> int:
    singleton, block, _ = TARGET
    return sum(singleton if len(run) == 1 else block for run in runs(stack))


def canonical_roles(
    size: int,
    top_length: int,
    ia_length: int,
    h_length: int,
    remainder: int,
) -> dict[str, int]:
    if top_length + ia_length + h_length + remainder + 2 != size:
        raise ValueError("target-path lengths do not cover the cycle")
    c = top_length
    d = c + 1
    e = d + 1
    h = e + remainder + h_length
    return {
        "A": 0,
        "B": 1,
        "C": c,
        "D": d,
        "E": e,
        "H": h,
        "I": h + 1,
    }


def source_segments(
    stack: tuple[int, ...],
    roles: dict[str, int],
    lengths: tuple[int, int, int],
) -> tuple[int, int, int, int] | None:
    """Return the four elastic gap lengths for an exact canonical source."""
    size = len(stack)
    top_length, ia_length, h_length = lengths
    decomposition = runs(stack)
    top = tuple(range(roles["B"], roles["C"] + 1))
    ia = tuple(range(roles["I"], size)) + (roles["A"],)
    h_start = roles["H"] - h_length + 1
    h_block = tuple(range(h_start, roles["H"] + 1))
    if not decomposition or decomposition[0] != top:
        return None
    try:
        d_index = decomposition.index((roles["D"],))
        ia_index = decomposition.index(ia)
        e_index = decomposition.index((roles["E"],))
        h_index = next(
            index
            for index, run in enumerate(decomposition)
            if len(run) >= h_length
            and run[-h_length:] == h_block
            and run[-1] == roles["H"]
        )
    except (StopIteration, ValueError):
        return None
    if not (0 < d_index and ia_index == d_index + 1 < e_index < h_index):
        return None
    positions = {value: index for index, value in enumerate(stack)}
    x = positions[roles["D"]] - top_length
    y = positions[roles["E"]] - (positions[roles["A"]] + 1)
    h_run = decomposition[h_index]
    z = positions[h_run[0]] - (positions[roles["E"]] + 1)
    w = size - (positions[roles["H"]] + 1)
    if x < 1 or min(y, z, w) < 0:
        return None
    if len(ia) != ia_length or len(h_block) != h_length:
        return None
    return x, y, z, w


def canonical_sources(size: int):
    if size < 9:
        return
    seen: set[
        tuple[
            tuple[int, ...],
            tuple[tuple[str, int], ...],
            tuple[int, int, int],
        ]
    ] = set()
    for top_length in range(2, size):
        for ia_length in range(2, size):
            for h_length in range(2, size):
                remainder = size - top_length - ia_length - h_length - 2
                if remainder < 1:
                    continue
                roles = canonical_roles(
                    size, top_length, ia_length, h_length, remainder
                )
                top = tuple(range(roles["B"], roles["C"] + 1))
                ia = tuple(range(roles["I"], size)) + (roles["A"],)
                h_start = roles["H"] - h_length + 1
                h_block = tuple(range(h_start, roles["H"] + 1))
                leftovers = tuple(range(roles["E"] + 1, h_start))
                for ordering in itertools.permutations(leftovers):
                    for allocation in itertools.product(
                        range(4), repeat=len(leftovers)
                    ):
                        gaps = [[], [], [], []]
                        for value, gap in zip(ordering, allocation):
                            gaps[gap].append(value)
                        stack = (
                            top
                            + tuple(gaps[0])
                            + (roles["D"],)
                            + ia
                            + tuple(gaps[1])
                            + (roles["E"],)
                            + tuple(gaps[2])
                            + h_block
                            + tuple(gaps[3])
                        )
                        lengths = (top_length, ia_length, h_length)
                        key = (stack, tuple(sorted(roles.items())), lengths)
                        if key in seen or source_segments(stack, roles, lengths) is None:
                            continue
                        seen.add(key)
                        yield stack, roles, lengths


def replay(
    stack: tuple[int, ...],
    roles: dict[str, int],
    lengths: tuple[int, int, int],
) -> tuple[tuple[int, ...], tuple[int, ...], int]:
    segment_lengths = source_segments(stack, roles, lengths)
    if segment_lengths is None:
        raise ValueError("not a canonical 9-9i source")
    x, _y, _z, w = segment_lengths
    top_length, ia_length, _h_length = lengths
    size = len(stack)
    cuts = (
        top_length + x + 1 + ia_length,
        size - w,
        size - ia_length - w,
        1 + x,
        size - w,
        size - (top_length + 1) - x - w,
    )
    current = stack
    for cut in cuts:
        if cut <= 0 or cut > size:
            raise ValueError(f"invalid physical cut {cut}")
        current = tuple(reversed(current[:cut])) + current[cut:]
    gain = potential(stack) - potential(current) - TARGET[2] * len(cuts)
    return current, cuts, gain


def other_neighbor(endpoint: int, interior: int, size: int) -> int:
    before, after = (endpoint - 1) % size, (endpoint + 1) % size
    if interior == before:
        return after
    if interior == after:
        return before
    raise ValueError("run interior is not a target neighbor")


def endpoint_role(value: int, decomposition: tuple[tuple[int, ...], ...]):
    index = next(index for index, run in enumerate(decomposition) if value in run)
    run = decomposition[index]
    if len(run) == 1:
        return "singleton", index
    if run[0] == value:
        return "left", index
    if run[-1] == value:
        return "right", index
    raise ValueError("outside neighbor became internal")


def classify_root_case(stack: tuple[int, ...]) -> int | None:
    decomposition = runs(stack)
    if len(decomposition) == 1:
        return None
    size = len(stack)
    top = decomposition[0]
    if len(top) == 1:
        roles = [
            endpoint_role(neighbor, decomposition)[0]
            for neighbor in ((top[0] - 1) % size, (top[0] + 1) % size)
        ]
        if "singleton" in roles:
            return 1
        if "left" in roles:
            return 2
        return 3
    left = other_neighbor(top[0], top[1], size)
    right = other_neighbor(top[-1], top[-2], size)
    left_role, left_index = endpoint_role(left, decomposition)
    right_role, right_index = endpoint_role(right, decomposition)
    if left_role == "singleton":
        return 4
    if left_role == "left":
        return 5
    if right_role == "left":
        return 6
    if right_role == "right":
        return 7
    return 8 if left_index < right_index else 9


def case_9_data(stack: tuple[int, ...]) -> dict[str, int] | None:
    if classify_root_case(stack) != 9:
        return None
    decomposition = runs(stack)
    if len(decomposition) == 1 or len(decomposition[0]) < 2:
        return None
    size = len(stack)
    top = decomposition[0]
    b, c = top[0], top[-1]
    a = other_neighbor(b, top[1], size)
    d = other_neighbor(c, top[-2], size)
    a_role, a_index = endpoint_role(a, decomposition)
    d_role, d_index = endpoint_role(d, decomposition)
    if a_role != "right" or d_role != "singleton" or d_index >= a_index:
        return None
    i = decomposition[a_index][0]
    e_candidates = ((d - 1) % size, (d + 1) % size)
    e = e_candidates[0] if e_candidates[1] == c else e_candidates[1]
    h = other_neighbor(i, decomposition[a_index][1], size)
    return {"A": a, "B": b, "C": c, "D": d, "E": e, "H": h, "I": i}


def replay_role_renamed_source(
    stack: tuple[int, ...], roles: dict[str, int]
) -> tuple[tuple[int, ...], tuple[int, ...], int]:
    decomposition = runs(stack)
    position = {value: index for index, value in enumerate(stack)}
    run_by_value = {
        value: run for run in decomposition for value in run
    }
    top_length = len(decomposition[0])
    ia_length = len(run_by_value[roles["A"]])
    if not fine_self_return(stack, roles):
        raise ValueError("role-renamed source does not match exact 9-9i")
    x = position[roles["D"]] - top_length
    w = len(stack) - (position[roles["H"]] + 1)
    cuts = (
        top_length + x + 1 + ia_length,
        len(stack) - w,
        len(stack) - ia_length - w,
        1 + x,
        len(stack) - w,
        len(stack) - (top_length + 1) - x - w,
    )
    current = stack
    initial = potential(stack)
    for cut in cuts:
        current = tuple(reversed(current[:cut])) + current[cut:]
    gain = initial - potential(current) - TARGET[2] * len(cuts)
    return current, cuts, gain


def fine_self_return(stack: tuple[int, ...], roles: dict[str, int]) -> bool:
    decomposition = runs(stack)
    position = {
        value: index
        for index, run in enumerate(decomposition)
        for value in run
    }
    a_index = position[roles["A"]]
    d_index = position[roles["D"]]
    e_index = position[roles["E"]]
    h_index = position[roles["H"]]
    return all(
        (
            decomposition[0][0] == roles["B"],
            decomposition[0][-1] == roles["C"],
            decomposition[d_index] == (roles["D"],),
            d_index + 1 == a_index,
            decomposition[a_index][0] == roles["I"],
            decomposition[a_index][-1] == roles["A"],
            a_index < e_index,
            decomposition[e_index] == (roles["E"],),
            e_index < h_index,
            len(decomposition[h_index]) >= 2,
            decomposition[h_index][-1] == roles["H"],
        )
    )


def shortest_escape(stack: tuple[int, ...], maximum_flips: int = 3):
    initial = potential(stack)
    queue = deque([(stack, ())])
    seen = {stack: 0}
    while queue:
        current, cuts = queue.popleft()
        if cuts:
            gain = initial - potential(current) - TARGET[2] * len(cuts)
            if gain >= 0:
                return cuts, gain
        if len(cuts) == maximum_flips:
            continue
        for cut in range(2, len(stack) + 1):
            following = tuple(reversed(current[:cut])) + current[cut:]
            depth = len(cuts) + 1
            if seen.get(following, maximum_flips + 1) <= depth:
                continue
            seen[following] = depth
            queue.append((following, cuts + (cut,)))
    return None


def verify_constructed_recurrence(report: dict[str, object]) -> bool:
    size = len(EXACT_RECURRENCE_SOURCE)
    roles = canonical_roles(size, 2, 2, 2, 8)
    final, cuts, gain = replay(EXACT_RECURRENCE_SOURCE, roles, (2, 2, 2))
    next_roles = case_9_data(final)
    if next_roles is None or not fine_self_return(final, next_roles):
        raise ValueError("constructed size-16 exact recurrence did not replay")
    escape = shortest_escape(final)
    if escape != ((2, 3, 7), 298):
        raise ValueError(f"constructed recurrence escape changed: {escape}")
    following, following_cuts, following_gain = replay_role_renamed_source(
        final, next_roles
    )
    following_roles = case_9_data(following)
    following_fine = bool(
        following_roles is not None
        and fine_self_return(following, following_roles)
    )
    expected = {
        "size": size,
        "initial": list(EXACT_RECURRENCE_SOURCE),
        "final": list(final),
        "cuts": list(cuts),
        "gain": gain,
        "target_case": 9,
        "fine_self_return": True,
        "paying_escape": [list(escape[0]), escape[1]],
        "following_target_case": classify_root_case(following),
        "following_fine_self_return": following_fine,
    }
    if report.get("constructed_exact_recurrence") != expected:
        raise ValueError("retained size-16 exact recurrence witness changed")
    if following_cuts != (6, 16, 14, 2, 16, 12) or following_gain != -11:
        raise ValueError("constructed recurrence successor replay changed")
    return True


def verify(path: Path) -> dict[str, object]:
    report = json.loads(path.read_text(encoding="utf-8"))
    if report.get("sizes") != [9, 14] or report.get("failures") != []:
        raise ValueError("retained report range or failure list changed")
    per_size: dict[str, dict[str, int]] = {}
    total = paying = case_9 = fine = 0
    return_gain: dict[tuple[int, ...], int] = {}
    length_profiles: dict[str, int] = {}
    for size in range(9, 15):
        row = {"realizations": 0, "replayed": 0, "case_9": 0, "paying": 0,
               "fine_self_returns": 0, "longest_chain": 0}
        for stack, roles, lengths in canonical_sources(size):
            row["realizations"] += 1
            profile = ",".join(map(str, lengths))
            length_profiles[profile] = length_profiles.get(profile, 0) + 1
            final, _cuts, gain = replay(stack, roles, lengths)
            row["replayed"] += 1
            row["paying"] += int(gain >= 0)
            roles = case_9_data(final)
            if roles is not None:
                row["case_9"] += 1
                if fine_self_return(final, roles):
                    row["fine_self_returns"] += 1
                return_gain[final] = min(return_gain.get(final, gain), gain)
        expected = {**EXPECTED_PER_SIZE[str(size)], "fine_self_returns": 0,
                    "longest_chain": 0}
        if row != expected:
            raise ValueError(f"size-{size} census changed: {row}")
        per_size[str(size)] = row
        total += row["realizations"]
        paying += row["paying"]
        case_9 += row["case_9"]
        fine += row["fine_self_returns"]

    expected_rows = {}
    for stack, incoming_gain in sorted(return_gain.items()):
        escape = shortest_escape(stack)
        if escape is None:
            raise ValueError(f"case-9 return has no three-flip escape: {stack}")
        cuts, escape_gain = escape
        if incoming_gain + escape_gain < 0:
            raise ValueError(f"case-9 escape does not repair deficit: {stack}")
        expected_rows[stack] = (cuts, incoming_gain, escape_gain)

    actual_rows = {}
    for row in report.get("escape_rows", []):
        stack = tuple(row["stack"])
        actual_rows[stack] = (
            tuple(row["cuts"]),
            int(row["incoming_gain"]),
            int(row["escape_gain"]),
        )
        if int(row["combined_gain"]) != int(row["incoming_gain"]) + int(
            row["escape_gain"]
        ):
            raise ValueError("combined gain does not add up")
    if actual_rows != expected_rows:
        raise ValueError("retained paying escape table changed")

    recurrence_verified = verify_constructed_recurrence(report)

    expected_summary = {
        "per_size": per_size,
        "realizations": total,
        "macro_replays": total,
        "paying_replays": paying,
        "case_9_returns": case_9,
        "distinct_case_9_returns": len(return_gain),
        "fine_self_returns": fine,
        "case_9_paying_escapes": len(return_gain),
        "maximum_escape_flips": max(len(row[0]) for row in expected_rows.values()),
        "source_block_length_profiles": dict(sorted(length_profiles.items())),
    }
    for key, expected in expected_summary.items():
        if report.get(key) != expected:
            raise ValueError(f"{key} changed: {report.get(key)} != {expected}")
    return {
        "verified": True,
        **expected_summary,
        "all_case_9_returns_escape": True,
        "bounded_fine_self_recurrence_found": False,
        "constructed_exact_recurrence_verified": recurrence_verified,
    }


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument(
        "report",
        type=Path,
        nargs="?",
        default=Path("data/hidden_target_9_9i_census.json"),
    )
    args = parser.parse_args()
    print(json.dumps(verify(args.report), indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
