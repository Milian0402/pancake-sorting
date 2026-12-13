#!/usr/bin/env python3
"""Verify an explicit macro for the unbounded hard-chain obstruction.

For r >= 4 and n = 2r+1, define

    P_r = (1,2,2r,2r+1,2r-2,2r-1,...,4,5,3).

The sequence returned by ``hard_chain_macro`` has exactly n-2 prefix
reversals and turns P_r into one cyclic run. The closed forms in this module
prove the state after the first six flips and after every repeated flip pair.
The executable checks those identities over any requested finite range and
checks the endpoint-potential arithmetic for all committed presets.
"""

from __future__ import annotations

import argparse
from collections.abc import Iterable, Sequence
from dataclasses import dataclass


@dataclass(frozen=True)
class Potential:
    name: str
    singleton: int
    block: int
    top_discount: int
    bottom_discount: int
    flip_cost: int


PRESETS = {
    "five-fourths": Potential("five-fourths", 5, 8, 1, 1, 4),
    "nine-eighths": Potential("nine-eighths", 9, 17, 4, 4, 8),
    "ten-ninths": Potential("ten-ninths", 10, 20, 5, 5, 9),
}


def flip(stack: tuple[int, ...], cut: int) -> tuple[int, ...]:
    if cut < 2 or cut > len(stack):
        raise ValueError(f"invalid prefix length {cut} for n={len(stack)}")
    return tuple(reversed(stack[:cut])) + stack[cut:]


def apply_flips(stack: tuple[int, ...], cuts: Iterable[int]) -> tuple[int, ...]:
    for cut in cuts:
        stack = flip(stack, cut)
    return stack


def hard_chain(r: int) -> tuple[int, ...]:
    if r < 4:
        raise ValueError("the hard-chain family starts at r=4")
    stack = [1, 2]
    for even in range(2 * r, 3, -2):
        stack.extend((even, even + 1))
    stack.append(3)
    return tuple(stack)


def first_macro(r: int) -> tuple[int, ...]:
    n = 2 * r + 1
    return (2, n - 3, n, 3, 2, n - 2)


def continuation(r: int) -> tuple[int, ...]:
    n = 2 * r + 1
    if r == 4:
        return (2,)
    return (n, n - 2) * (r - 5) + (3, 4, 3)


def hard_chain_macro(r: int) -> tuple[int, ...]:
    return first_macro(r) + continuation(r)


def expected_after_first_macro(r: int) -> tuple[int, ...]:
    pairs: list[int] = []
    for odd in range(9, 2 * r + 2, 2):
        pairs.extend((odd, odd - 1))
    return tuple(pairs + list(range(1, 8)))


def expected_after_pairs(r: int, pairs_applied: int) -> tuple[int, ...]:
    if r < 5:
        raise ValueError("the repeated-pair formula starts at r=5")
    if pairs_applied < 0 or pairs_applied > r - 5:
        raise ValueError("pairs_applied is outside the induction range")
    start = 2 * pairs_applied + 9
    prefix: list[int] = []
    for odd in range(start, 2 * r + 2, 2):
        prefix.extend((odd, odd - 1))
    return tuple(prefix + list(range(1, 2 * pairs_applied + 8)))


def cyclic_runs(stack: Sequence[int]) -> list[tuple[int, ...]]:
    n = len(stack)
    runs: list[tuple[int, ...]] = []
    start = 0
    while start < n:
        stop = start
        while stop + 1 < n:
            distance = abs(stack[stop + 1] - stack[stop])
            if distance not in (1, n - 1):
                break
            stop += 1
        runs.append(tuple(stack[start : stop + 1]))
        start = stop + 1
    return runs


def endpoint_potential(
    stack: Sequence[int], potential: Potential = PRESETS["five-fourths"]
) -> int:
    runs = cyclic_runs(stack)
    singletons = sum(len(run) == 1 for run in runs)
    blocks = len(runs) - singletons
    top_block = len(runs[0]) > 1
    bottom_block = len(runs[-1]) > 1
    return (
        potential.singleton * singletons
        + potential.block * blocks
        - potential.top_discount * top_block
        - potential.bottom_discount * bottom_block
    )


def expected_surplus(r: int, potential: Potential) -> int:
    """Closed-form surplus for the hard-chain macro.

    P_r has one singleton, r blocks and a block only at the top. The final
    stack is one block at both ends, and the macro has 2r-1 flips.
    """
    return (
        potential.block - 2 * potential.flip_cost
    ) * r + (
        potential.singleton
        - potential.block
        + potential.bottom_discount
        + potential.flip_cost
    )


def verify_one(
    r: int, potential: Potential = PRESETS["five-fourths"]
) -> dict[str, int | str]:
    n = 2 * r + 1
    initial = hard_chain(r)
    after_first = apply_flips(initial, first_macro(r))
    expected_first = expected_after_first_macro(r)
    if after_first != expected_first:
        raise AssertionError(
            f"r={r}: first macro mismatch\n"
            f"actual   {after_first}\nexpected {expected_first}"
        )

    if r >= 5:
        current = after_first
        for count in range(r - 5 + 1):
            expected = expected_after_pairs(r, count)
            if current != expected:
                raise AssertionError(
                    f"r={r}, pair count={count}: induction state mismatch\n"
                    f"actual   {current}\nexpected {expected}"
                )
            if count < r - 5:
                current = apply_flips(current, (n, n - 2))

    macro = hard_chain_macro(r)
    final = apply_flips(initial, macro)
    if len(macro) != n - 2:
        raise AssertionError(f"r={r}: macro has {len(macro)} flips, expected {n-2}")
    if len(cyclic_runs(final)) != 1:
        raise AssertionError(f"r={r}: final stack is not one cyclic run: {final}")

    initial_potential = endpoint_potential(initial, potential)
    final_potential = endpoint_potential(final, potential)
    surplus = (
        initial_potential
        - final_potential
        - potential.flip_cost * len(macro)
    )
    formula = expected_surplus(r, potential)
    if surplus != formula:
        raise AssertionError(
            f"r={r} preset={potential.name}: surplus {surplus}, expected {formula}"
        )
    if surplus < 0:
        raise AssertionError(
            f"r={r} preset={potential.name}: macro does not pay ({surplus})"
        )

    return {
        "preset": potential.name,
        "r": r,
        "n": n,
        "flips": len(macro),
        "initial_potential": initial_potential,
        "final_potential": final_potential,
        "surplus": surplus,
    }


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--rmax", type=int, default=1000)
    parser.add_argument(
        "--preset",
        choices=["all", *PRESETS],
        default="all",
    )
    parser.add_argument(
        "--show", type=int, default=0,
        help="print the macro for this r after verification",
    )
    args = parser.parse_args()
    if args.rmax < 4:
        parser.error("--rmax must be at least 4")

    selected = PRESETS.values() if args.preset == "all" else [PRESETS[args.preset]]
    for potential in selected:
        last = None
        for r in range(4, args.rmax + 1):
            last = verify_one(r, potential)
        assert last is not None
        print(
            f"preset={potential.name} verified r=4..{args.rmax}; "
            f"largest n={last['n']}; flips=n-2; "
            f"last surplus={last['surplus']}"
        )

    if args.show:
        print(f"r={args.show} n={2 * args.show + 1}")
        print("stack:", " ".join(map(str, hard_chain(args.show))))
        print("macro:", " ".join(map(str, hard_chain_macro(args.show))))
        print(
            "final:",
            " ".join(
                map(
                    str,
                    apply_flips(hard_chain(args.show), hard_chain_macro(args.show)),
                )
            ),
        )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
