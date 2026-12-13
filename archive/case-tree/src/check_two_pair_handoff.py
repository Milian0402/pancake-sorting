#!/usr/bin/env python3
"""Replay the two-pair handoff identity on concrete chunk sizes.

The mathematical identity is documented in
notebook/two-pair-handoff-and-mixed-strip.md. This checker assigns concrete
symbols to A, Z and R, executes the four physical prefix reversals, and checks
both the exact final word and every cut boundary.

It is a finite replay of an algebraic identity, not evidence for the unproved
mixed-strip theorem.
"""
from __future__ import annotations

import argparse
import random


def flip(state: tuple[str, ...], cut: int) -> tuple[str, ...]:
    return tuple(reversed(state[:cut])) + state[cut:]


def trial(rng: random.Random) -> None:
    a_len = rng.randint(2, 8)
    z_chunk_lengths = [rng.randint(1, 6) for _ in range(rng.randint(0, 6))]
    r_len = rng.randint(0, 8)

    A = tuple(f"a{i}" for i in range(a_len))
    Z_chunks = [tuple(f"z{j}.{i}" for i in range(length))
                for j, length in enumerate(z_chunk_lengths)]
    Z = tuple(item for chunk in Z_chunks for item in chunk)
    R = tuple(f"r{i}" for i in range(r_len))
    x, q, y, qp = "x", "q", "y", "q'"

    state = A + Z + (x, q, y, qp) + R
    cuts = (
        len(A),
        len(A) + len(Z) + 1,
        len(A) + len(Z) + 2,
        len(A) + len(Z) + 3,
    )

    # The first cut is at the end of A. The remaining cuts successively end
    # after x, q and y in the original word. Z is crossed only as a union of
    # complete chunks.
    legal_boundaries = {len(A)}
    position = len(A)
    for chunk in Z_chunks:
        position += len(chunk)
        legal_boundaries.add(position)
    legal_boundaries.update(cuts[1:])
    for cut in cuts:
        if cut not in legal_boundaries:
            raise AssertionError((cut, legal_boundaries))
        state = flip(state, cut)

    X_bar = (y, x)
    Q = (q, qp)
    expected = X_bar + tuple(reversed(Z)) + A + Q + R
    if state != expected:
        raise AssertionError((cuts, state, expected))


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--trials", type=int, default=10000)
    parser.add_argument("--seed", type=int, default=20260819)
    args = parser.parse_args()

    rng = random.Random(args.seed)
    for _ in range(args.trials):
        trial(rng)
    print(f"PASS: {args.trials} concrete handoff replays")


if __name__ == "__main__":
    main()
