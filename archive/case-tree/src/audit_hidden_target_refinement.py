#!/usr/bin/env python3
"""Audit the hidden target attachment in the tight published 9-9i leaf.

The conservative root-case graph forgets the target path between the free
endpoints of E and H.  This module reconstructs that symbolic state and
enumerates the complete observation frontier for either free endpoint.  The
TSV mode feeds each branch to the compiled bounded local prover.
"""

from __future__ import annotations

import argparse
import itertools
import json
from collections import deque
from dataclasses import dataclass
from pathlib import Path

from cyclic_cases import (
    Case,
    _expand_at,
    canonical,
    format_edges,
    format_tokens,
    free_endpoints,
)
from audit_root_case_classifier import (
    classify_root_case,
    endpoint_role,
    maximal_runs,
    outside_neighbor,
    target_neighbors,
)
from verify_published_certificate import parse_certificate, read_certificate


TARGET = (1799, 2395, 1100)
CERTIFICATE = Path("data/published_18_11_certificate.txt.gz")
EXACT_RECURRENCE_SOURCE = (
    1, 2, 10, 11, 3, 15, 0, 7, 6, 12, 5, 9, 8, 4, 13, 14,
)


@dataclass(frozen=True, slots=True)
class ConcreteReplay:
    initial: tuple[int, ...]
    final: tuple[int, ...]
    cuts: tuple[int, ...]
    gain: int
    target_case: int | None
    fine_self_return: bool


@dataclass(frozen=True, slots=True)
class SourceRealization:
    stack: tuple[int, ...]
    roles: tuple[tuple[str, int], ...]
    block_lengths: tuple[int, int, int]

    def role_map(self) -> dict[str, int]:
        return dict(self.roles)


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


def observation_frontier(endpoint: int = 5) -> tuple[Case, ...]:
    source = hidden_target_case()
    if endpoint not in free_endpoints(source):
        raise ValueError(f"endpoint {endpoint} is not free")
    return tuple(_expand_at(source, endpoint))


def cyclic_adjacent(left: int, right: int, size: int) -> bool:
    return (left - right) % size in (1, size - 1)


def run_potential(stack: tuple[int, ...], weights: tuple[int, int, int] = TARGET) -> int:
    singleton, block, _ = weights
    return sum(singleton if len(run) == 1 else block for run in maximal_runs(stack))


def shortest_paying_escape(
    stack: tuple[int, ...],
    maximum_flips: int = 3,
    weights: tuple[int, int, int] = TARGET,
) -> tuple[tuple[int, ...], int] | None:
    """Find the shortest concrete prefix-flip path with nonnegative gain."""
    _, _, flip_cost = weights
    initial = run_potential(stack, weights)
    queue = deque([(stack, ())])
    seen = {stack: 0}
    while queue:
        current, cuts = queue.popleft()
        if cuts:
            gain = initial - run_potential(current, weights) - flip_cost * len(cuts)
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


def _object_matches(
    symbolic: str,
    run: tuple[int, ...],
    roles: dict[str, int],
) -> bool:
    letters = [character for character in symbolic if character.isupper()]
    if "~" not in symbolic:
        return len(run) == 1 and len(letters) == 1 and run[0] == roles[letters[0]]
    if len(run) < 2:
        return False
    if symbolic[0].isupper() and run[0] != roles[symbolic[0]]:
        return False
    if symbolic[-1].isupper() and run[-1] != roles[symbolic[-1]]:
        return False
    return True


def matching_cut_lengths(
    symbolic_state: str,
    stack: tuple[int, ...],
    roles: dict[str, int],
) -> tuple[int, ...]:
    """Return every physical boundary represented by the symbolic bar."""
    objects = symbolic_state.replace("|", " | ").split()
    marker = objects.index("|")
    objects.pop(marker)
    runs = maximal_runs(stack)
    run_ends = tuple(itertools.accumulate(map(len, runs)))
    answers: set[int] = set()

    def visit(object_index: int, run_index: int) -> None:
        if object_index == len(objects):
            if run_index == len(runs):
                answers.add(0 if marker == 0 else run_ends[cut_run_count[0] - 1])
            return
        symbolic = objects[object_index]
        if symbolic == "_":
            for following in range(run_index, len(runs) + 1):
                old = cut_run_count[0]
                if object_index < marker:
                    cut_run_count[0] = following
                visit(object_index + 1, following)
                cut_run_count[0] = old
            return
        if run_index >= len(runs) or not _object_matches(symbolic, runs[run_index], roles):
            return
        old = cut_run_count[0]
        if object_index < marker:
            cut_run_count[0] = run_index + 1
        visit(object_index + 1, run_index + 1)
        cut_run_count[0] = old

    cut_run_count = [0]
    visit(0, 0)
    return tuple(sorted(answers))


def symbolic_matches(
    symbolic_state: str,
    stack: tuple[int, ...],
    roles: dict[str, int],
) -> bool:
    probe = symbolic_state if "|" in symbolic_state else symbolic_state + "|"
    try:
        return bool(matching_cut_lengths(probe, stack, roles))
    except (IndexError, ValueError):
        return False


def published_case_9_9i_states() -> tuple[str, ...]:
    cases = {
        case.name: case
        for case in parse_certificate(read_certificate(CERTIFICATE).decode("ascii"))
    }
    return cases["9-9i"].states


def replay_published_macro(
    stack: tuple[int, ...],
    roles: dict[str, int],
    states: tuple[str, ...] | None = None,
) -> ConcreteReplay:
    states = states or published_case_9_9i_states()
    current = stack
    cuts: list[int] = []
    initial_potential = run_potential(stack)
    for step, symbolic in enumerate(states[:-1]):
        lengths = matching_cut_lengths(symbolic, current, roles)
        if len(lengths) != 1:
            raise ValueError(
                f"step {step + 1} has {len(lengths)} physical cuts: {lengths}"
            )
        cut = lengths[0]
        if cut <= 0:
            raise ValueError(f"step {step + 1} has an empty physical cut")
        current = tuple(reversed(current[:cut])) + current[cut:]
        cuts.append(cut)
        if not symbolic_matches(states[step + 1], current, roles):
            raise ValueError(f"step {step + 1} does not match the archived successor")
    singleton, block, flip_cost = TARGET
    gain = initial_potential - run_potential(current) - flip_cost * len(cuts)
    target_case = classify_root_case(current)
    next_roles = case_9_roles(current) if target_case == 9 else None
    fine_return = bool(
        next_roles is not None and symbolic_matches(states[0], current, next_roles)
    )
    return ConcreteReplay(stack, current, tuple(cuts), gain, target_case, fine_return)


def case_9_roles(stack: tuple[int, ...]) -> dict[str, int]:
    if classify_root_case(stack) != 9:
        raise ValueError("stack is not in root case 9")
    runs = maximal_runs(stack)
    size = len(stack)
    top = runs[0]
    b, c = top[0], top[-1]
    a = outside_neighbor(b, top[1], size)
    d = outside_neighbor(c, top[-2], size)
    a_role, a_index = endpoint_role(a, runs)
    d_role, d_index = endpoint_role(d, runs)
    if a_role != "right" or d_role != "singleton" or d_index >= a_index:
        raise ValueError("case-9 role reconstruction failed")
    i = runs[a_index][0]
    d_neighbors = target_neighbors(d, size)
    e = d_neighbors[0] if d_neighbors[1] == c else d_neighbors[1]
    h = outside_neighbor(i, runs[a_index][1], size)
    return {"A": a, "B": b, "C": c, "D": d, "E": e, "H": h, "I": i}


def canonical_source_roles(
    size: int,
    top_length: int,
    ia_length: int,
    h_length: int,
    remainder: int,
) -> dict[str, int]:
    if min(top_length, ia_length, h_length) < 2 or remainder < 1:
        raise ValueError("invalid 9-9i target-path lengths")
    if top_length + ia_length + h_length + remainder + 2 != size:
        raise ValueError("9-9i target-path lengths do not cover the cycle")
    c = top_length
    d = c + 1
    e = d + 1
    h = e + remainder + h_length
    i = h + 1
    return {
        "A": 0,
        "B": 1,
        "C": c,
        "D": d,
        "E": e,
        "H": h,
        "I": i,
    }


def source_realizations(size: int) -> tuple[SourceRealization, ...]:
    """Construct every canonical 9-9i realization at a fixed small size.

    Dihedral target symmetry fixes A=0 and the direction from A to B.  The
    three tracked blocks then partition the target cycle with D, E, and one
    nonempty untracked E-to-H path.  All path lengths and every distribution
    of the leftover values across the four elastic positional gaps are tried.
    """
    if size < 9:
        return ()
    source = published_case_9_9i_states()[0]
    found: set[SourceRealization] = set()
    for top_length in range(2, size):
        for ia_length in range(2, size):
            for h_length in range(2, size):
                remainder = size - top_length - ia_length - h_length - 2
                if remainder < 1:
                    continue
                roles = canonical_source_roles(
                    size, top_length, ia_length, h_length, remainder
                )
                top_block = tuple(range(roles["B"], roles["C"] + 1))
                ia_block = tuple(range(roles["I"], size)) + (roles["A"],)
                h_start = roles["H"] - h_length + 1
                h_block = tuple(range(h_start, roles["H"] + 1))
                leftovers = tuple(range(roles["E"] + 1, h_start))
                if len(leftovers) != remainder:
                    raise AssertionError("target-path partition is inconsistent")
                for ordering in itertools.permutations(leftovers):
                    for assignment in itertools.product(range(4), repeat=remainder):
                        gaps = [[], [], [], []]
                        for value, gap in zip(ordering, assignment):
                            gaps[gap].append(value)
                        candidate = (
                            top_block
                            + tuple(gaps[0])
                            + (roles["D"],)
                            + ia_block
                            + tuple(gaps[1])
                            + (roles["E"],)
                            + tuple(gaps[2])
                            + h_block
                            + tuple(gaps[3])
                        )
                        if len(candidate) != size or len(set(candidate)) != size:
                            continue
                        if symbolic_matches(source, candidate, roles):
                            found.add(
                                SourceRealization(
                                    candidate,
                                    tuple(sorted(roles.items())),
                                    (top_length, ia_length, h_length),
                                )
                            )
    return tuple(sorted(found, key=lambda item: (item.stack, item.roles)))


def constructed_exact_recurrence() -> dict[str, object]:
    """Replay the smallest currently known exact all-role return.

    The complete census through size 14 cannot establish nonrecurrence.  This
    size-16 witness shows why: the first merged core can sit inside the next
    source's anonymous E-to-H gap.
    """
    size = len(EXACT_RECURRENCE_SOURCE)
    roles = canonical_source_roles(size, 2, 2, 2, 8)
    states = published_case_9_9i_states()
    if not symbolic_matches(states[0], EXACT_RECURRENCE_SOURCE, roles):
        raise ValueError("constructed recurrence source no longer matches 9-9i")
    result = replay_published_macro(EXACT_RECURRENCE_SOURCE, roles, states)
    if not result.fine_self_return or result.target_case != 9:
        raise ValueError("constructed exact recurrence disappeared")
    following_roles = case_9_roles(result.final)
    following = replay_published_macro(result.final, following_roles, states)
    return {
        "size": size,
        "initial": result.initial,
        "final": result.final,
        "cuts": result.cuts,
        "gain": result.gain,
        "target_case": result.target_case,
        "fine_self_return": result.fine_self_return,
        "paying_escape": shortest_paying_escape(result.final),
        "following_target_case": following.target_case,
        "following_fine_self_return": following.fine_self_return,
    }


def concrete_census(minimum_size: int, maximum_size: int) -> dict[str, object]:
    states = published_case_9_9i_states()
    per_size: dict[str, dict[str, object]] = {}
    total = replayed = case_9 = fine_returns = paying = 0
    longest_chain = 0
    witness: dict[str, object] | None = None
    failures: list[tuple] = []
    case_9_finals: dict[tuple[int, ...], int] = {}
    length_profiles: dict[str, int] = {}
    for size in range(minimum_size, maximum_size + 1):
        realizations = source_realizations(size)
        row = {"realizations": len(realizations), "replayed": 0, "case_9": 0,
               "fine_self_returns": 0, "paying": 0, "longest_chain": 0}
        total += len(realizations)
        for realization in realizations:
            stack = realization.stack
            roles = realization.role_map()
            profile = ",".join(map(str, realization.block_lengths))
            length_profiles[profile] = length_profiles.get(profile, 0) + 1
            current = stack
            chain = 0
            try:
                while True:
                    result = replay_published_macro(current, roles, states)
                    replayed += 1
                    row["replayed"] += 1
                    paying += int(result.gain >= 0)
                    row["paying"] += int(result.gain >= 0)
                    case_9 += int(result.target_case == 9)
                    row["case_9"] += int(result.target_case == 9)
                    if result.target_case == 9:
                        case_9_finals[result.final] = min(
                            case_9_finals.get(result.final, result.gain),
                            result.gain,
                        )
                    if not result.fine_self_return:
                        break
                    fine_returns += 1
                    row["fine_self_returns"] += 1
                    chain += 1
                    if witness is None:
                        witness = {
                            "size": size,
                            "initial": stack,
                            "final": result.final,
                            "cuts": result.cuts,
                            "gain": result.gain,
                        }
                    roles = case_9_roles(result.final)
                    current = result.final
                    if chain > size:
                        raise ValueError("fine self-return chain failed to terminate")
            except ValueError as error:
                failures.append((size, stack, str(error)))
            longest_chain = max(longest_chain, chain)
            row["longest_chain"] = max(int(row["longest_chain"]), chain)
        per_size[str(size)] = row
    escape_rows = []
    for stack, incoming_gain in sorted(case_9_finals.items()):
        escape = shortest_paying_escape(stack)
        if escape is None:
            failures.append((len(stack), stack, "no paying escape within three flips"))
            continue
        cuts, gain = escape
        if incoming_gain + gain < 0:
            failures.append(
                (len(stack), stack, "escape does not repair the incoming deficit")
            )
            continue
        escape_rows.append(
            {
                "stack": stack,
                "incoming_gain": incoming_gain,
                "cuts": cuts,
                "escape_gain": gain,
                "combined_gain": incoming_gain + gain,
            }
        )
    return {
        "sizes": [minimum_size, maximum_size],
        "per_size": per_size,
        "realizations": total,
        "macro_replays": replayed,
        "case_9_returns": case_9,
        "distinct_case_9_returns": len(case_9_finals),
        "fine_self_returns": fine_returns,
        "paying_replays": paying,
        "longest_fine_return_chain": longest_chain,
        "first_fine_return_witness": witness,
        "case_9_paying_escapes": len(escape_rows),
        "maximum_escape_flips": max(
            (len(row["cuts"]) for row in escape_rows), default=0
        ),
        "escape_rows": escape_rows,
        "source_block_length_profiles": dict(sorted(length_profiles.items())),
        "constructed_exact_recurrence": constructed_exact_recurrence(),
        "failures": failures,
    }


def emit_tsv(endpoint: int) -> None:
    print(
        "state\ttokens\tedges\tmarker\tcredit\taction\t"
        "outcome_index\ttarget\tdrop\tcost\ttag"
    )
    for index, case in enumerate(observation_frontier(endpoint)):
        marker = "cycle" if case.cycle else ""
        print(
            f"observe-{endpoint}-{index}\t{format_tokens(case.tokens)}\t"
            f"{format_edges(case.edges)}\t{marker}\t0\tterminal\t0\t-\t0\t0\t-"
        )


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--endpoint", type=int, default=5)
    parser.add_argument("--emit-tsv", action="store_true")
    parser.add_argument("--concrete", action="store_true")
    parser.add_argument("--minimum-size", type=int, default=9)
    parser.add_argument("--maximum-size", type=int, default=12)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    if args.emit_tsv:
        emit_tsv(args.endpoint)
        return 0
    if args.concrete:
        rendered = json.dumps(
            concrete_census(args.minimum_size, args.maximum_size),
            indent=2,
            sort_keys=True,
        ) + "\n"
        print(rendered, end="")
        if args.output is not None:
            args.output.write_text(rendered, encoding="utf-8")
        return 0
    source = hidden_target_case()
    frontier = observation_frontier(args.endpoint)
    print(
        json.dumps(
            {
                "source_tokens": format_tokens(source.tokens),
                "source_edges": format_edges(source.edges),
                "free_endpoints": free_endpoints(source),
                "observed_endpoint": args.endpoint,
                "outcomes": len(frontier),
                "cycle_outcomes": sum(case.cycle for case in frontier),
            },
            sort_keys=True,
        )
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
