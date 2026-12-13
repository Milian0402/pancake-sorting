"""Sort unsigned pancakes by growing a monotone seed into a sorted suffix.

Labels are exactly 0..n-1, top first. An increasing seed of length M gives
at most 2(n-M)+2 flips; a decreasing seed gives at most 2(n-M)+3.
See notebook/monotone-seed-sort.md for the construction and its limits.
"""
from __future__ import annotations

import argparse
from dataclasses import asdict, dataclass
import json
from typing import Sequence


@dataclass(frozen=True)
class MonotoneSeed:
    start: int
    stop: int
    descending: bool

    @property
    def length(self) -> int:
        return self.stop - self.start


@dataclass(frozen=True)
class SortingCertificate:
    seed: MonotoneSeed | None
    flip_bound: int
    flips: tuple[int, ...]


def _validate(permutation: Sequence[int]) -> None:
    if any(type(value) is not int for value in permutation) or set(permutation) != set(
        range(len(permutation))
    ):
        raise ValueError("expected a permutation of integers 0..n-1, top first")


def _setup(seed: MonotoneSeed, n: int) -> tuple[int, ...]:
    if not seed.descending:
        cuts = () if seed.stop == n else (seed.stop, n)
    elif seed.start == 0:
        cuts = (n,)
    else:
        cuts = (seed.stop, seed.length, n)
    return tuple(cut for cut in cuts if cut > 1)


def seed_flip_bound(seed: MonotoneSeed, n: int) -> int:
    """Budget for a valid monotone seed, including its physical setup."""
    return 2 * (n - seed.length) + len(_setup(seed, n))


def best_seed(permutation: Sequence[int]) -> MonotoneSeed | None:
    """Choose the cheapest budget among maximal monotone runs in O(n) time.

Monotone means strictly increasing/decreasing, with no requirement that
neighboring values differ by one. Ties prefer longer, then earlier seeds.
"""
    _validate(permutation)
    n = len(permutation)
    if n == 0:
        return None
    best = None
    best_key = None
    for descending in (False, True):
        start = 0
        for stop in range(1, n + 1):
            if stop < n and (permutation[stop - 1] > permutation[stop]) == descending:
                continue
            candidate = MonotoneSeed(start, stop, descending)
            key = (seed_flip_bound(candidate, n), -candidate.length, start, descending)
            if best_key is None or key < best_key:
                best, best_key = candidate, key
            start = stop
    return best


def sort_from_seed(
    permutation: Sequence[int], seed: MonotoneSeed | None = None
) -> SortingCertificate:
    """Return a complete sorting word in O(n log n) time and O(n) space.

    By default use best_seed(); callers may instead select a monotone block.
    Only physical prefix lengths 2..n are emitted. Identity reversals are
    omitted and adjacent identical flips cancel. The input is not mutated.
"""
    stack = list(permutation)
    if seed is None:
        seed = best_seed(stack)
    else:
        _validate(stack)
        if (
            type(seed.start) is not int or type(seed.stop) is not int
            or type(seed.descending) is not bool
            or not 0 <= seed.start < seed.stop <= len(stack)
        ):
            raise ValueError("seed must be a nonempty interval inside the permutation")
        block = stack[seed.start:seed.stop]
        if any((a > b) != seed.descending for a, b in zip(block, block[1:])):
            raise ValueError("seed is not monotone in the specified direction")
    if seed is None:
        return SortingCertificate(None, 0, ())
    n = len(stack)
    word: list[int] = []

    def emit(cut: int) -> None:
        if cut <= 1:
            return
        if word and word[-1] == cut:
            word.pop()
        else:
            word.append(cut)

    for cut in _setup(seed, n):
        emit(cut)

    # After setup the unprocessed prefix is rev(C) A for stack A B C.
    # Every insertion leaves the rest of that prefix in the same order.
    pending = tuple(reversed(stack[seed.stop:])) + tuple(stack[:seed.start])

    # The suffix initially contains B and then gains one pending value at a
    # time. Its rank query gives the same cut as bisecting the physical stack,
    # without replaying each O(n)-length reversal.
    counts = [0] * (n + 1)

    def add(value: int) -> None:
        index = value + 1
        while index <= n:
            counts[index] += 1
            index += index & -index

    def count_below(value: int) -> int:
        total = 0
        while value:
            total += counts[value]
            value -= value & -value
        return total

    for value in stack[seed.start:seed.stop]:
        add(value)
    for index, value in enumerate(pending):
        prefix_length = len(pending) - index
        cut = prefix_length + count_below(value)
        emit(cut)
        emit(cut - 1)
        add(value)

    return SortingCertificate(seed, seed_flip_bound(seed, n), tuple(word))


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("permutation", nargs="*", type=int, help="labels 0..n-1, top first")
    parser.add_argument("--seed", nargs=2, type=int, metavar=("START", "STOP"),
                        help="use this zero-based, half-open monotone interval")
    parser.add_argument("--descending", action="store_true", help="the explicit seed decreases")
    args = parser.parse_args()
    if args.descending and args.seed is None:
        parser.error("--descending requires --seed")
    seed = MonotoneSeed(*args.seed, args.descending) if args.seed is not None else None
    try:
        certificate = sort_from_seed(args.permutation, seed)
    except ValueError as error:
        parser.error(str(error))
    print(json.dumps({"input": args.permutation, **asdict(certificate)}, indent=2))


if __name__ == "__main__":
    main()
