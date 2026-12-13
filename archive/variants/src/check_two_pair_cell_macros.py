#!/usr/bin/env python3
"""Replay three eight-flip two-pair cell identities.

The cells contain three intact target-interval blocks and two split partner
pairs.  The three endpoint orders are crossing, nested, and separated.  The
checks randomize the (even) block lengths, translate chunk-prefix cuts into
physical pancake cuts, and verify that no block is ever split and that the
final stack is one cyclic target run.
"""
from __future__ import annotations

import argparse
import random
from dataclasses import dataclass


@dataclass(frozen=True)
class Chunk:
    name: str
    values: tuple[int, ...]

    def reversed(self) -> "Chunk":
        return Chunk(self.name, tuple(reversed(self.values)))


@dataclass(frozen=True)
class Macro:
    name: str
    target_units: tuple[str, ...]
    initial_chunks: tuple[tuple[str, int], ...]
    chunk_cuts: tuple[int, ...]


MACROS = (
    Macro(
        name="crossing",
        target_units=("A", "Q", "X", "B", "C"),
        initial_chunks=(
            ("A", +1),
            ("q'", +1),
            ("x'", +1),
            ("q", +1),
            ("C", +1),
            ("B", +1),
            ("x", +1),
        ),
        chunk_cuts=(1, 3, 5, 7, 3, 2, 6, 2),
    ),
    Macro(
        name="nested",
        target_units=("A", "Q", "X", "B", "C"),
        initial_chunks=(
            ("A", +1),
            ("q'", +1),
            ("x'", +1),
            ("C", +1),
            ("x", +1),
            ("B", +1),
            ("q", +1),
        ),
        chunk_cuts=(1, 4, 3, 4, 6, 4, 3, 2),
    ),
    Macro(
        name="separated",
        target_units=("A", "Q", "B", "X", "C"),
        initial_chunks=(
            ("A", +1),
            ("q'", +1),
            ("B", -1),
            ("q", +1),
            ("x", +1),
            ("C", +1),
            ("x'", +1),
        ),
        chunk_cuts=(1, 3, 1, 4, 2, 5, 6, 1),
    ),
)


def build_target(
    macro: Macro, block_lengths: dict[str, int]
) -> dict[str, tuple[int, ...]]:
    values: dict[str, tuple[int, ...]] = {}
    next_value = 0
    for unit in macro.target_units:
        if unit == "Q":
            values["q"] = (next_value,)
            values["q'"] = (next_value + 1,)
            next_value += 2
        elif unit == "X":
            values["x"] = (next_value,)
            values["x'"] = (next_value + 1,)
            next_value += 2
        else:
            length = block_lengths[unit]
            if length < 2 or length % 2 != 0:
                raise ValueError((unit, length))
            values[unit] = tuple(range(next_value, next_value + length))
            next_value += length
    return values


def cyclic_target_run(flat: tuple[int, ...]) -> bool:
    n = len(flat)
    ascending = True
    descending = True
    for left, right in zip(flat, flat[1:]):
        difference = (right - left) % n
        if difference != 1:
            ascending = False
        if difference != n - 1:
            descending = False
    return ascending or descending


def hunter_forbidden_cuts(flat: tuple[int, ...]) -> frozenset[int]:
    """Cuts that would split a current Hunter block core."""
    n = len(flat)
    run_starts = [0]
    for position in range(1, n):
        difference = (flat[position] - flat[position - 1]) % n
        if difference not in (1, n - 1):
            run_starts.append(position)
    run_starts.append(n)

    forbidden: set[int] = set()
    for lo, hi in zip(run_starts, run_starts[1:]):
        values = set(flat[lo:hi])
        marked = [
            position
            for position in range(lo, hi)
            if (flat[position] ^ 1) in values
        ]
        if not marked:
            continue
        first, last = marked[0], marked[-1]
        if marked != list(range(first, last + 1)):
            raise AssertionError((flat, lo, hi, marked))
        forbidden.update(range(first + 1, last + 1))
    return frozenset(forbidden)


def replay(macro: Macro, block_lengths: dict[str, int]) -> tuple[int, ...]:
    target = build_target(macro, block_lengths)
    chunks: list[Chunk] = []
    for name, orientation in macro.initial_chunks:
        chunk_values = target[name]
        if orientation < 0:
            chunk_values = tuple(reversed(chunk_values))
        chunks.append(Chunk(name, chunk_values))

    physical_cuts: list[int] = []
    for chunk_cut in macro.chunk_cuts:
        if chunk_cut < 1 or chunk_cut > len(chunks):
            raise AssertionError((macro.name, chunk_cut, chunks))
        physical_cut = sum(len(chunk.values) for chunk in chunks[:chunk_cut])
        physical_cuts.append(physical_cut)

        flat_before = tuple(value for chunk in chunks for value in chunk.values)
        if physical_cut in hunter_forbidden_cuts(flat_before):
            raise AssertionError(
                (macro.name, block_lengths, physical_cuts, flat_before)
            )

        # Reversing complete chunks is exactly the physical prefix reversal at
        # this boundary. The dynamic check above also covers block cores formed
        # by earlier steps, not only the original chunks.
        prefix = [chunk.reversed() for chunk in reversed(chunks[:chunk_cut])]
        chunks = prefix + chunks[chunk_cut:]

    flat = tuple(value for chunk in chunks for value in chunk.values)
    if not cyclic_target_run(flat):
        raise AssertionError((macro.name, block_lengths, physical_cuts, chunks, flat))
    return tuple(physical_cuts)


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--trials", type=int, default=1000)
    parser.add_argument("--seed", type=int, default=20260820)
    args = parser.parse_args()
    rng = random.Random(args.seed)

    for macro in MACROS:
        minimal = replay(macro, {"A": 2, "B": 2, "C": 2})
        print(f"{macro.name}: minimal physical cuts {minimal}")
        for _ in range(args.trials):
            lengths = {
                "A": 2 * rng.randint(1, 8),
                "B": 2 * rng.randint(1, 8),
                "C": 2 * rng.randint(1, 8),
            }
            replay(macro, lengths)
        print(f"{macro.name}: PASS ({args.trials} randomized block-length trials)")

    print("PASS: all three eight-flip two-pair cell identities replay exactly")


if __name__ == "__main__":
    main()
