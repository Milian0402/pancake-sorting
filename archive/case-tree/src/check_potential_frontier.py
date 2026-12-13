#!/usr/bin/env python3
"""Independent checks for the 11/10 pancake-potential frontier.

This implementation shares no state representation with the C++ scanners. It
checks the envelope algebra, the parameterized hard-chain macro, target-cycle
symmetry, the complete unquotiented permutation graph through n=9, and an
independent direct implementation of the compact block-preserving scanner.
"""

from __future__ import annotations

import argparse
import csv
import itertools
import math
import random
import re
import subprocess
from dataclasses import dataclass


FLIP_COST = 10
EXPECTED_CLOSING_DEPTH = {4: 1, 5: 4, 6: 5, 7: 6, 8: 8, 9: 9}


@dataclass(frozen=True)
class Features:
    singleton: int
    block: int
    hard: int
    top_block: int
    bottom_block: int
    two_end_blocks: int
    no_block: int
    ss: int
    sb: int
    bb: int


def cyclic_adjacent(left: int, right: int, size: int) -> bool:
    return abs(left - right) in (1, size - 1)


def signed_gap(value: int, size: int) -> int:
    value %= size
    if value > size // 2:
        value -= size
    return value


def features(permutation: tuple[int, ...]) -> Features:
    size = len(permutation)
    runs: list[tuple[int, int, int, int]] = []
    begin = 0
    while begin < size:
        end = begin
        while end + 1 < size and cyclic_adjacent(
            permutation[end], permutation[end + 1], size
        ):
            end += 1
        length = end - begin + 1
        orientation = 0
        if length > 1:
            orientation = (
                1
                if (permutation[begin + 1] - permutation[begin]) % size == 1
                else -1
            )
        runs.append((permutation[begin], permutation[end], length, orientation))
        begin = end + 1

    singleton = sum(length == 1 for _, _, length, _ in runs)
    block = len(runs) - singleton
    hard = ss = sb = bb = 0
    for left, right in zip(runs, runs[1:]):
        left_block = left[2] > 1
        right_block = right[2] > 1
        if left_block and right_block:
            bb += 1
        elif left_block or right_block:
            sb += 1
        else:
            ss += 1
        if (
            left_block
            and right_block
            and left[3] == right[3]
            and abs(signed_gap(right[0] - left[1], size)) == 3
        ):
            hard += 1

    top_block = int(runs[0][2] > 1)
    bottom_block = int(runs[-1][2] > 1)
    return Features(
        singleton=singleton,
        block=block,
        hard=hard,
        top_block=top_block,
        bottom_block=bottom_block,
        two_end_blocks=int(top_block and bottom_block and block == 2),
        no_block=int(block == 0),
        ss=ss,
        sb=sb,
        bb=bb,
    )


def potential(permutation: tuple[int, ...]) -> int:
    value = features(permutation)
    return (
        11 * value.singleton
        + 18 * value.block
        + 3 * value.hard
        - 4 * value.top_block
        - 4 * value.bottom_block
        + value.two_end_blocks
        + 2 * value.no_block
        + 2 * value.sb
        + value.bb
    )


def flip(permutation: tuple[int, ...], length: int) -> tuple[int, ...]:
    return tuple(reversed(permutation[:length])) + permutation[length:]


def check_envelope(max_runs: int) -> None:
    checked = 0
    for run_count in range(1, max_runs + 1):
        for word in itertools.product((0, 1), repeat=run_count):
            # 0 is a singleton; 1 is a nonsingleton block of minimum length two.
            singleton = word.count(0)
            block = word.count(1)
            ss = sb = bb = 0
            for left, right in zip(word, word[1:]):
                if left and right:
                    bb += 1
                elif left or right:
                    sb += 1
                else:
                    ss += 1
            top_block = word[0]
            bottom_block = word[-1]
            two_end_blocks = int(top_block and bottom_block and block == 2)
            no_block = int(block == 0)
            # H <= BB, so H=BB is the worst envelope case.
            value = (
                11 * singleton
                + 18 * block
                + 3 * bb
                - 4 * top_block
                - 4 * bottom_block
                + two_end_blocks
                + 2 * no_block
                + 2 * sb
                + bb
            )
            minimum_pancakes = singleton + 2 * block
            assert value <= 11 * minimum_pancakes + 2, (word, value)
            assert 2 * block - top_block - bottom_block == 2 * bb + sb
            checked += 1
    print(f"envelope: words={checked} max_runs={max_runs} errors=0")


def hard_chain(size_parameter: int) -> tuple[int, ...]:
    size = 2 * size_parameter + 1
    stack = [1, 2]
    for value in range(2 * size_parameter, 3, -2):
        stack.extend((value, value + 1))
    stack.append(3)
    assert len(stack) == size
    return tuple(value - 1 for value in stack)


def check_hard_chain(max_parameter: int) -> None:
    minimum_surplus = 10**9
    for parameter in range(4, max_parameter + 1):
        stack = hard_chain(parameter)
        size = len(stack)
        sequence = (2, size - 3, size, 3, 2, size - 2)
        after = stack
        for length in sequence:
            after = flip(after, length)

        before_features = features(stack)
        assert before_features == Features(
            singleton=1,
            block=parameter,
            hard=parameter - 1,
            top_block=1,
            bottom_block=0,
            two_end_blocks=0,
            no_block=0,
            ss=0,
            sb=1,
            bb=parameter - 1,
        )
        if parameter == 4:
            expected_after = Features(0, 2, 0, 1, 1, 1, 0, 0, 0, 1)
        else:
            expected_after = Features(
                singleton=0,
                block=parameter - 2,
                hard=parameter - 4,
                top_block=1,
                bottom_block=1,
                two_end_blocks=0,
                no_block=0,
                ss=0,
                sb=0,
                bb=parameter - 3,
            )
        assert features(after) == expected_after

        drop = potential(stack) - potential(after)
        expected_drop = 63 if parameter == 4 else 64
        assert drop == expected_drop, (parameter, stack, after, drop)
        surplus = drop - FLIP_COST * len(sequence)
        assert surplus >= 0, (parameter, stack, after, drop)
        minimum_surplus = min(minimum_surplus, surplus)
    print(
        f"hard-chain: parameters=4..{max_parameter} "
        f"minimum_surplus={minimum_surplus} errors=0"
    )


def rotate_target(permutation: tuple[int, ...], shift: int) -> tuple[int, ...]:
    size = len(permutation)
    return tuple((value + shift) % size for value in permutation)


def reflect_target(permutation: tuple[int, ...]) -> tuple[int, ...]:
    size = len(permutation)
    return tuple((-value) % size for value in permutation)


def check_symmetry(samples: int) -> None:
    random_generator = random.Random(20260804)
    for _ in range(samples):
        size = random_generator.randint(4, 14)
        permutation = list(range(size))
        random_generator.shuffle(permutation)
        state = tuple(permutation)
        baseline = potential(state)
        shift = random_generator.randrange(size)
        assert potential(rotate_target(state, shift)) == baseline
        assert potential(reflect_target(state)) == baseline
    print(f"symmetry: samples={samples} errors=0")




def check_symmetry_exhaustive(max_size: int) -> None:
    checked = 0
    for size in range(4, max_size + 1):
        for state in itertools.permutations(range(size)):
            baseline = potential(state)
            for shift in range(size):
                assert potential(rotate_target(state, shift)) == baseline
                assert (
                    potential(reflect_target(rotate_target(state, shift))) == baseline
                )
                checked += 2
    print(
        f"symmetry-exhaustive: transformations={checked} "
        f"max_size={max_size} errors=0"
    )


def direct_closing_depth(size: int) -> int | None:
    permutations = list(itertools.permutations(range(size)))
    index = {
        permutation: position for position, permutation in enumerate(permutations)
    }
    transitions = [
        tuple(index[flip(permutation, length)] for length in range(2, size + 1))
        for permutation in permutations
    ]
    base = [potential(permutation) for permutation in permutations]
    terminal = [
        value.singleton == 0 and value.block == 1
        for value in map(features, permutations)
    ]
    current = base[:]
    best = [10**9] * len(permutations)
    for depth in range(1, size + 1):
        current = [
            FLIP_COST + min(current[neighbor] for neighbor in transitions[state])
            for state in range(len(permutations))
        ]
        best = [min(old, new) for old, new in zip(best, current)]
        failures = sum(
            not terminal[state] and best[state] > base[state]
            for state in range(len(permutations))
        )
        if failures == 0:
            return depth
    return None


def check_direct(max_size: int) -> None:
    for size in range(4, max_size + 1):
        closing_depth = direct_closing_depth(size)
        assert closing_depth == EXPECTED_CLOSING_DEPTH[size], (
            size,
            closing_depth,
        )
        print(
            f"direct: n={size} permutations={math.factorial(size)} "
            f"closing_depth={closing_depth} errors=0"
        )


def feature_vector(value: Features) -> tuple[int, ...]:
    return (
        value.singleton,
        value.block,
        value.hard,
        value.top_block,
        value.bottom_block,
        value.two_end_blocks,
        value.no_block,
        value.ss,
        value.sb,
        value.bb,
    )


def check_random_coefficients(
    binary: str,
    random_samples: int,
    max_size: int,
    max_depth: int,
) -> None:
    """Cross-check the C++ quotient against direct unquotiented dynamic
    programming for unrelated coefficient vectors.

    This tests the generic coefficient parser, every feature counter, the
    quotient transitions, and the fact that failures occur in complete target
    dihedral orbits. It is independent of the fitted 11/10 coefficients.
    """

    generator = random.Random(20260804)
    coefficient_sets = [
        (11, 18, 3, -4, -4, 1, 2, 0, 2, 1, 10),
        (12, 20, 3, -4, -4, 1, 2, 0, 2, 1, 11),
    ]
    for _ in range(random_samples):
        coefficient_sets.append(
            tuple(
                [generator.randint(-5, 20) for _ in range(10)]
                + [generator.randint(1, 15)]
            )
        )

    checks = 0
    for size in range(4, max_size + 1):
        permutations = list(itertools.permutations(range(size)))
        index = {
            permutation: position
            for position, permutation in enumerate(permutations)
        }
        transitions = [
            tuple(
                index[flip(permutation, length)]
                for length in range(2, size + 1)
            )
            for permutation in permutations
        ]
        vectors = [
            feature_vector(features(permutation)) for permutation in permutations
        ]
        terminal = [
            vector[0] == 0 and vector[1] == 1 for vector in vectors
        ]

        for coefficients in coefficient_sets:
            base = [
                sum(
                    coefficient * count
                    for coefficient, count in zip(coefficients[:-1], vector)
                )
                for vector in vectors
            ]
            current = base[:]
            best = [10**9] * len(permutations)
            direct_log: list[tuple[int, int, int]] = []
            for depth in range(1, max_depth + 1):
                current = [
                    coefficients[-1]
                    + min(current[neighbor] for neighbor in transitions[state])
                    for state in range(len(permutations))
                ]
                best = [min(old, new) for old, new in zip(best, current)]
                deficits = [
                    best[state] - base[state]
                    for state in range(len(permutations))
                    if not terminal[state] and best[state] > base[state]
                ]
                concrete_failures = len(deficits)
                orbit_size = 2 * size
                assert concrete_failures % orbit_size == 0, (
                    size,
                    coefficients,
                    concrete_failures,
                )
                direct_log.append(
                    (
                        depth,
                        concrete_failures // orbit_size,
                        max(deficits, default=-1),
                    )
                )
                if not deficits:
                    break

            process = subprocess.run(
                [
                    binary,
                    str(size),
                    str(max_depth),
                    *(str(value) for value in coefficients),
                ],
                text=True,
                stdout=subprocess.PIPE,
                stderr=subprocess.PIPE,
                check=False,
            )
            assert process.returncode in (0, 1), process.stderr
            quotient_log = []
            for line in process.stderr.splitlines():
                match = re.fullmatch(
                    r"depth=(\d+) failures=(\d+) worst=(-?\d+)", line
                )
                if match:
                    quotient_log.append(tuple(map(int, match.groups())))
            assert quotient_log == direct_log, (
                size,
                coefficients,
                direct_log,
                quotient_log,
            )
            checks += 1
        print(
            f"coefficient-parity: n={size} "
            f"vectors={len(coefficient_sets)} errors=0"
        )
    print(f"coefficient-parity: checks={checks} errors=0")


def parse_failure_log(stderr: str) -> list[tuple[int, int, int]]:
    result: list[tuple[int, int, int]] = []
    for line in stderr.splitlines():
        match = re.fullmatch(r"depth=(\d+) failures=(\d+) worst=(-?\d+)", line)
        if match:
            result.append(tuple(map(int, match.groups())))
    return result


def compact_direct(
    lengths: tuple[int, ...],
    coefficients: tuple[int, ...],
    max_depth: int,
) -> tuple[list[tuple[int, int, int]], dict[str, int]]:
    """Direct Python implementation of the block-preserving abstraction.

    The representation is intentionally different from the C++ rank/orientation
    tables: states are ordinary tuples ``(block permutation, orientation mask)``
    and each potential is evaluated by expanding the blocks into a concrete
    pancake permutation before calling the independent ``features`` routine.
    """

    block_count = len(lengths)
    offsets: list[int] = []
    total = 0
    for length in lengths:
        if length < 1:
            raise ValueError("block lengths must be positive")
        offsets.append(total)
        total += length

    orientation_bit: dict[int, int] = {}
    for block, length in enumerate(lengths):
        if length > 1:
            orientation_bit[block] = len(orientation_bit)

    states = [
        (permutation, orientation)
        for permutation in itertools.permutations(range(block_count))
        for orientation in range(1 << len(orientation_bit))
    ]
    index = {state: position for position, state in enumerate(states)}

    def reversed_block(block: int, orientation: int) -> bool:
        bit = orientation_bit.get(block)
        return bit is not None and bool((orientation >> bit) & 1)

    def atom(block: int, orientation: int) -> tuple[int, ...]:
        values = tuple(range(offsets[block], offsets[block] + lengths[block]))
        return tuple(reversed(values)) if reversed_block(block, orientation) else values

    expanded: list[tuple[int, ...]] = []
    transitions: list[tuple[int, ...]] = []
    for permutation, orientation in states:
        atoms = [atom(block, orientation) for block in permutation]
        expanded.append(tuple(itertools.chain.from_iterable(atoms)))

        neighbors: list[int] = []
        for cut in range(1, block_count + 1):
            if cut == block_count:
                allowed = True
            elif cut == 1:
                allowed = lengths[permutation[0]] > 1 and not cyclic_adjacent(
                    atoms[0][-1], atoms[1][0], total
                )
            else:
                allowed = not cyclic_adjacent(
                    atoms[cut - 1][-1], atoms[cut][0], total
                )
            if not allowed:
                continue

            changed_permutation = (
                tuple(reversed(permutation[:cut])) + permutation[cut:]
            )
            changed_orientation = orientation
            for block in permutation[:cut]:
                bit = orientation_bit.get(block)
                if bit is not None:
                    changed_orientation ^= 1 << bit
            neighbors.append(index[(changed_permutation, changed_orientation)])
        if not neighbors:
            raise AssertionError((lengths, permutation, orientation))
        transitions.append(tuple(neighbors))

    vectors = [feature_vector(features(permutation)) for permutation in expanded]
    terminal = [vector[0] == 0 and vector[1] == 1 for vector in vectors]
    base = [
        sum(coefficient * count for coefficient, count in zip(coefficients[:-1], vector))
        for vector in vectors
    ]
    current = base[:]
    best = [10**9] * len(states)
    log: list[tuple[int, int, int]] = []
    closing_depth = 0
    failures = 0
    worst = -1
    for depth in range(1, max_depth + 1):
        current = [
            coefficients[-1] + min(current[neighbor] for neighbor in transitions[state])
            for state in range(len(states))
        ]
        best = [min(old, new) for old, new in zip(best, current)]
        deficits = [
            best[state] - base[state]
            for state in range(len(states))
            if not terminal[state] and best[state] > base[state]
        ]
        failures = len(deficits)
        worst = max(deficits, default=-1)
        log.append((depth, failures, worst))
        if not deficits:
            closing_depth = depth
            break

    return log, {
        "blocks": block_count,
        "pancakes": total,
        "states": len(states),
        "closing_depth": closing_depth,
        "failures": failures,
        "worst": worst,
    }


def check_compact_coefficients(
    binary: str,
    random_samples: int,
    max_depth: int,
) -> None:
    patterns = (
        (1, 2),
        (2, 2),
        (1, 1, 2),
        (1, 2, 3),
        (2, 3, 4),
        (1, 1, 2, 3),
        (1, 2, 2, 3),
        (1, 2, 3, 4),
        (1, 1, 2, 2, 3),
    )
    generator = random.Random(20260805)
    coefficient_sets = [
        (11, 18, 3, -4, -4, 1, 2, 0, 2, 1, 10),
        (12, 20, 3, -4, -4, 1, 2, 0, 2, 1, 11),
    ]
    for _ in range(random_samples):
        coefficient_sets.append(
            tuple(
                [generator.randint(-5, 20) for _ in range(10)]
                + [generator.randint(1, 15)]
            )
        )

    checks = 0
    for lengths in patterns:
        for coefficients in coefficient_sets:
            direct_log, direct_summary = compact_direct(
                lengths, coefficients, max_depth
            )
            process = subprocess.run(
                [
                    binary,
                    str(max_depth),
                    "--coeff",
                    *(str(value) for value in coefficients),
                    "--",
                    *(str(length) for length in lengths),
                ],
                text=True,
                stdout=subprocess.PIPE,
                stderr=subprocess.PIPE,
                check=False,
            )
            assert process.returncode in (0, 1), process.stderr
            compact_log = parse_failure_log(process.stderr)
            assert compact_log == direct_log, (
                lengths,
                coefficients,
                direct_log,
                compact_log,
            )
            rows = list(csv.DictReader(process.stdout.strip().splitlines()))
            assert len(rows) == 1, (lengths, process.stdout)
            row = rows[0]
            for field, expected in direct_summary.items():
                assert int(row[field]) == expected, (
                    lengths,
                    coefficients,
                    field,
                    expected,
                    row[field],
                )
            assert (process.returncode == 0) == (direct_summary["failures"] == 0)
            checks += 1
        print(
            f"compact-parity: lengths={lengths} "
            f"vectors={len(coefficient_sets)} errors=0"
        )
    print(f"compact-parity: checks={checks} errors=0")


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--max-runs", type=int, default=16)
    parser.add_argument("--hard-chain", type=int, default=128)
    parser.add_argument("--symmetry-exhaustive", type=int, default=8)
    parser.add_argument("--direct", type=int, default=9)
    parser.add_argument("--binary", default="")
    parser.add_argument("--coefficient-samples", type=int, default=8)
    parser.add_argument("--coefficient-max-n", type=int, default=7)
    parser.add_argument("--coefficient-depth", type=int, default=9)
    parser.add_argument("--compact-binary", default="")
    parser.add_argument("--compact-coefficient-samples", type=int, default=4)
    parser.add_argument("--compact-depth", type=int, default=10)
    args = parser.parse_args()

    check_envelope(args.max_runs)
    check_hard_chain(args.hard_chain)
    check_symmetry(2000)
    check_symmetry_exhaustive(args.symmetry_exhaustive)
    check_direct(args.direct)
    if args.binary:
        check_random_coefficients(
            args.binary,
            args.coefficient_samples,
            args.coefficient_max_n,
            args.coefficient_depth,
        )
    if args.compact_binary:
        check_compact_coefficients(
            args.compact_binary,
            args.compact_coefficient_samples,
            args.compact_depth,
        )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
