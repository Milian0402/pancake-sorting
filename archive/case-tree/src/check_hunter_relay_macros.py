#!/usr/bin/env python3
"""Replay two n-uniform six-flip words lifted from the deepest n=10 orbits.

The checker works at word level. A, B, C, and Z may have arbitrary physical
lengths, and every reversal must end at a displayed chunk boundary. This proves
that the identities never split one of those chunks.
"""
from __future__ import annotations

from dataclasses import dataclass
from itertools import product

Word = tuple[str, ...]


@dataclass(frozen=True)
class Chunk:
    name: str
    word: Word

    def reversed(self) -> "Chunk":
        return Chunk(self.name, tuple(reversed(self.word)))


def named_chunk(name: str, length: int) -> Chunk:
    return Chunk(name, tuple(f"{name}{index}" for index in range(length)))


def singleton(name: str) -> Chunk:
    return Chunk(name, (name,))


def flatten(chunks: tuple[Chunk, ...]) -> Word:
    return tuple(item for chunk in chunks for item in chunk.word)


def reverse_at_boundary(chunks: tuple[Chunk, ...], cut: int) -> tuple[Chunk, ...]:
    consumed = 0
    boundary = None
    for index, chunk in enumerate(chunks):
        consumed += len(chunk.word)
        if consumed == cut:
            boundary = index + 1
            break
        if consumed > cut:
            raise AssertionError(("cut splits chunk", cut, chunk))
    if boundary is None:
        raise AssertionError(("cut outside stack", cut, flatten(chunks)))
    prefix = tuple(chunk.reversed() for chunk in reversed(chunks[:boundary]))
    return prefix + chunks[boundary:]


def replay(chunks: tuple[Chunk, ...], cuts: tuple[int, ...]) -> tuple[Chunk, ...]:
    for cut in cuts:
        chunks = reverse_at_boundary(chunks, cut)
    return chunks


def crossing_interval_absorption(
    a: int,
    z: int,
    c: int,
    r: int,
) -> tuple[Word, Word, tuple[int, ...]]:
    """A x q Z y q' C R -> A q' q Z y x C R in six flips."""
    A = named_chunk("A", a)
    Z = named_chunk("Z", z)
    C = named_chunk("C", c)
    R = named_chunk("R", r)
    x, q, y, qp = map(singleton, ("x", "q", "y", "qp"))
    start = (A, x, q, Z, y, qp, C, R)
    cuts = (a, a + 1, a + z + 4, z + 3, z + 2, a + z + 3)
    final = replay(start, cuts)
    expected = (A, qp, q, Z, y, x, C, R)
    if flatten(final) != flatten(expected):
        raise AssertionError((a, z, c, r, flatten(final), flatten(expected)))
    return flatten(start), flatten(final), cuts


def nested_three_pair_relay(
    a: int,
    b: int,
    r: int,
) -> tuple[Word, Word, tuple[int, ...]]:
    """A x q B y q' x' y' R -> bar(A) bar(B) q q' x' x y y' R."""
    A = named_chunk("A", a)
    B = named_chunk("B", b)
    R = named_chunk("R", r)
    x, q, y, qp, xp, yp = map(
        singleton,
        ("x", "q", "y", "qp", "xp", "yp"),
    )
    start = (A, x, q, B, y, qp, xp, yp, R)
    cuts = (
        a + 1,
        a + b + 2,
        b + 1,
        a + b + 3,
        a + b + 5,
        a + b + 3,
    )
    final = replay(start, cuts)
    expected = (
        A.reversed(),
        B.reversed(),
        q,
        qp,
        xp,
        x,
        y,
        yp,
        R,
    )
    if flatten(final) != flatten(expected):
        raise AssertionError((a, b, r, flatten(final), flatten(expected)))
    return flatten(start), flatten(final), cuts


def verify_all() -> None:
    # Hunter blocks have physical length at least two. Z and R may be empty.
    for a, z, c, r in product(range(2, 8), range(0, 7), range(2, 8), range(0, 5)):
        crossing_interval_absorption(a, z, c, r)
    for a, b, r in product(range(2, 9), range(2, 9), range(0, 6)):
        nested_three_pair_relay(a, b, r)

    assert crossing_interval_absorption(2, 2, 2, 0)[2] == (2, 3, 8, 5, 4, 7)
    assert nested_three_pair_relay(2, 2, 0)[2] == (3, 6, 3, 7, 9, 7)


def main() -> None:
    verify_all()
    print("crossing-interval absorption: verified")
    print("nested three-pair relay: verified")


if __name__ == "__main__":
    main()
