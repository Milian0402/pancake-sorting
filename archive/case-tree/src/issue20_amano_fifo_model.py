#!/usr/bin/env python3
"""Independent permutation and potential model for the issue #20 FIFO proof."""
from __future__ import annotations

from dataclasses import dataclass
from typing import Iterable

FLIP_COST = 14
ESCROW_PER_BATCH = 26


@dataclass(frozen=True, slots=True)
class Run:
    values: tuple[int, ...]
    orientation: int

    @property
    def left(self) -> int:
        return self.values[0]

    @property
    def right(self) -> int:
        return self.values[-1]

    @property
    def length(self) -> int:
        return len(self.values)

    @property
    def block(self) -> int:
        return int(self.length > 1)

    @property
    def labels(self) -> frozenset[int]:
        return frozenset(self.values)


@dataclass(frozen=True, slots=True)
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

    @property
    def ends(self) -> int:
        return self.top_block + self.bottom_block


@dataclass(frozen=True, slots=True)
class Segment:
    flips: int
    progress: int
    correction_drop: int
    potential_drop: int
    surplus: int
    delta_singletons: int
    delta_blocks: int
    delta_hard: int
    delta_ends: int
    delta_two_end_blocks: int
    delta_no_block: int
    delta_bb: int
    kinds: tuple[str, ...]


@dataclass(frozen=True, slots=True)
class QueueEvent:
    kind: str
    batch: int | None
    flips: int
    progress: int
    correction_drop: int
    q_before: int
    q_after: int
    escrow_drop: int
    escrow_surplus: int


@dataclass(frozen=True, slots=True)
class VerificationRow:
    m: int
    pancakes: int
    flips: int
    progress: int
    correction_drop: int
    surplus: int
    generic_batches: int
    boundary_flips: int
    boundary_progress: int
    boundary_correction_drop: int
    boundary_surplus: int
    first_batch: int | None
    last_batch: int | None
    fifo: bool
    escrow_local: bool
    parity_final_custody: bool
    sorted: bool


def adjacent(left: int, right: int, size: int) -> bool:
    return abs(left - right) in (1, size - 1)


def signed_gap(value: int, size: int) -> int:
    value %= size
    if value > size // 2:
        value -= size
    return value


def runs(permutation: tuple[int, ...]) -> tuple[Run, ...]:
    size = len(permutation)
    result: list[Run] = []
    begin = 0
    while begin < size:
        end = begin
        while end + 1 < size and adjacent(
            permutation[end], permutation[end + 1], size
        ):
            end += 1
        values = permutation[begin : end + 1]
        orientation = 0
        if len(values) > 1:
            orientation = 1 if (values[1] - values[0]) % size == 1 else -1
        result.append(Run(values=values, orientation=orientation))
        begin = end + 1
    return tuple(result)


def features(permutation: tuple[int, ...]) -> Features:
    decomposition = runs(permutation)
    singleton = sum(run.length == 1 for run in decomposition)
    block = len(decomposition) - singleton
    hard = ss = sb = bb = 0
    size = len(permutation)
    for left, right in zip(decomposition, decomposition[1:]):
        if left.block and right.block:
            bb += 1
        elif left.block or right.block:
            sb += 1
        else:
            ss += 1
        hard += int(
            left.block
            and right.block
            and left.orientation == right.orientation
            and abs(signed_gap(right.left - left.right, size)) == 3
        )
    top = decomposition[0].block
    bottom = decomposition[-1].block
    return Features(
        singleton=singleton,
        block=block,
        hard=hard,
        top_block=top,
        bottom_block=bottom,
        two_end_blocks=int(top and bottom and block >= 2),
        no_block=int(block == 0),
        ss=ss,
        sb=sb,
        bb=bb,
    )


def correction(value: Features) -> int:
    return (
        2
        - value.hard
        - 3 * value.bb
        - 17 * value.ends
        + 5 * value.two_end_blocks
        + 31 * value.no_block
    )


def measure(value: Features) -> int:
    return value.singleton + 2 * value.block


def potential(value: Features) -> int:
    return 15 * measure(value) + correction(value)


def escrow_potential(permutation: tuple[int, ...], outstanding: int) -> int:
    if outstanding < 0:
        raise ValueError("outstanding batch count cannot be negative")
    return potential(features(permutation)) - ESCROW_PER_BATCH * outstanding


def flip(permutation: tuple[int, ...], length: int) -> tuple[int, ...]:
    if length < 2 or length > len(permutation):
        raise ValueError(f"invalid prefix length {length}")
    return tuple(reversed(permutation[:length])) + permutation[length:]


def flip_kind(permutation: tuple[int, ...], length: int) -> str:
    if length == len(permutation):
        return "full"
    size = len(permutation)
    cut_was_joined = adjacent(permutation[length - 1], permutation[length], size)
    junction_joins = adjacent(permutation[0], permutation[length], size)
    return {
        (False, True): "productive",
        (False, False): "restart",
        (True, False): "split",
        (True, True): "exchange",
    }[(cut_was_joined, junction_joins)]


def apply(
    permutation: tuple[int, ...], lengths: Iterable[int]
) -> tuple[tuple[int, ...], ...]:
    states = [permutation]
    for length in lengths:
        permutation = flip(permutation, length)
        states.append(permutation)
    return tuple(states)


def segment(
    permutation: tuple[int, ...], lengths: tuple[int, ...]
) -> tuple[tuple[int, ...], Segment]:
    states = apply(permutation, lengths)
    before = features(states[0])
    after = features(states[-1])
    progress = measure(before) - measure(after)
    correction_drop = correction(before) - correction(after)
    potential_drop = potential(before) - potential(after)
    surplus = potential_drop - FLIP_COST * len(lengths)
    assert potential_drop == 15 * progress + correction_drop
    return states[-1], Segment(
        flips=len(lengths),
        progress=progress,
        correction_drop=correction_drop,
        potential_drop=potential_drop,
        surplus=surplus,
        delta_singletons=after.singleton - before.singleton,
        delta_blocks=after.block - before.block,
        delta_hard=after.hard - before.hard,
        delta_ends=after.ends - before.ends,
        delta_two_end_blocks=after.two_end_blocks - before.two_end_blocks,
        delta_no_block=after.no_block - before.no_block,
        delta_bb=after.bb - before.bb,
        kinds=tuple(
            flip_kind(state, length)
            for state, length in zip(states, lengths)
        ),
    )


def queue_event(
    *,
    kind: str,
    batch_id: int | None,
    result: Segment,
    q_before: int,
    q_after: int,
) -> QueueEvent:
    if q_before < 0 or q_after < 0:
        raise AssertionError((q_before, q_after))
    escrow_drop = result.potential_drop + ESCROW_PER_BATCH * (q_after - q_before)
    escrow_surplus = escrow_drop - FLIP_COST * result.flips
    return QueueEvent(
        kind=kind,
        batch=batch_id,
        flips=result.flips,
        progress=result.progress,
        correction_drop=result.correction_drop,
        q_before=q_before,
        q_after=q_after,
        escrow_drop=escrow_drop,
        escrow_surplus=escrow_surplus,
    )


def shifted(value: int, layer: int) -> int:
    return value + 7 * layer


def xi(layer: int) -> tuple[int, ...]:
    return tuple(shifted(value, layer) for value in (1, 7, 5, 3, 6, 4, 2))


def heydari_sudborough(blocks: int) -> tuple[int, ...]:
    return tuple(value for layer in range(blocks) for value in xi(layer))


def s0() -> tuple[int, ...]:
    return (6, 2, 4, 3, 2)


def s1(layer: int) -> tuple[int, ...]:
    return tuple(shifted(value, layer) for value in (4, 6, 5, 4, 3, 7, 5))


def s2() -> tuple[int, ...]:
    return (3, 5, 4, 3, 2, 6)


def generic_build_word(layer: int) -> tuple[int, ...]:
    return s1(layer) + s2()


def f1(blocks: int) -> tuple[int, ...]:
    if blocks < 2 or blocks % 2:
        raise ValueError("F1 requires an even number of blocks")
    result = list(s0())
    for layer in range(2, blocks, 2):
        result.extend(generic_build_word(layer))
    return tuple(result)


def f2_parts(
    blocks: int,
) -> tuple[
    tuple[int, ...],
    tuple[tuple[int, tuple[int, ...]], ...],
    tuple[int, ...],
]:
    if blocks < 4 or blocks % 2:
        raise ValueError("F2 requires an even block count at least four")
    half = blocks // 2
    if blocks % 4 == 2:
        prefix = (
            shifted(2, blocks - 1),
            shifted(7, blocks - 1),
            shifted(3, 0),
            shifted(3, half),
            shifted(5, half),
            shifted(0, half),
            shifted(6, 0),
            shifted(6, blocks - 1),
            shifted(3, half),
            shifted(5, half),
            shifted(4, half),
            shifted(6, blocks - 1),
        )
        middle = tuple(
            (layer, (shifted(5, layer), shifted(6, 0)))
            for layer in range(blocks - 3, 2, -2)
        )
        suffix = (shifted(5, 1), shifted(5, blocks - 1))
    else:
        prefix = (
            shifted(2, blocks - 1),
            shifted(0, half),
            shifted(2, half),
            shifted(4, half - 1),
            shifted(6, 0),
            shifted(7, blocks - 1),
            shifted(3, 0),
            shifted(4, 0),
            shifted(2, 0),
            shifted(6, half),
            shifted(7, blocks - 1),
        )
        middle = tuple(
            (layer, (shifted(6, layer), shifted(6, 0)))
            for layer in range(blocks - 3, 2, -2)
        )
        suffix = (
            shifted(6, 1),
            shifted(2, 0),
            shifted(6, blocks - 1),
        )
    return prefix, middle, suffix


def f2(blocks: int) -> tuple[int, ...]:
    prefix, middle, suffix = f2_parts(blocks)
    return prefix + tuple(value for _, pair in middle for value in pair) + suffix


def batch(build_layer: int) -> frozenset[int]:
    return frozenset(range(7 * (build_layer - 2) + 1, 7 * build_layer + 1))


def batch_sequence(build_layer: int) -> tuple[int, ...]:
    return tuple(range(7 * (build_layer - 2) + 1, 7 * build_layer + 1))


def future_fragments(build_layer: int) -> tuple[tuple[int, ...], tuple[int, ...]]:
    low = 7 * (build_layer - 2)
    return (
        tuple(range(low + 14, low + 6, -1)),
        tuple(range(low + 1, low + 7)),
    )


def find_run(
    permutation: tuple[int, ...], labels: frozenset[int]
) -> Run:
    matches = tuple(run for run in runs(permutation) if run.labels == labels)
    assert len(matches) == 1, (labels, matches, runs(permutation))
    return matches[0]


def containing_run(
    permutation: tuple[int, ...], labels: frozenset[int]
) -> Run:
    matches = tuple(run for run in runs(permutation) if labels <= run.labels)
    assert len(matches) == 1, (labels, matches, runs(permutation))
    return matches[0]


def selected_fragments(
    permutation: tuple[int, ...], labels: frozenset[int]
) -> tuple[Run, ...]:
    matches = tuple(run for run in runs(permutation) if run.labels <= labels)
    assert matches
    assert frozenset().union(*(run.labels for run in matches)) == labels
    return matches


def created_junction(
    permutation: tuple[int, ...], length: int
) -> tuple[int, int] | None:
    if length == len(permutation):
        return None
    return tuple(sorted((permutation[0], permutation[length])))


def expected_anchor_sequence(blocks: int, build_layer: int) -> tuple[int, ...]:
    sequence = tuple(range(7 * (build_layer - 2), 0, -1))
    if blocks % 4 == 0:
        sequence += (7 * blocks,)
    return sequence


def _assert_segment(
    actual: Segment,
    *,
    flips: int,
    progress: int,
    correction_drop: int,
    surplus: int,
) -> None:
    assert actual.flips == flips, actual
    assert actual.progress == progress, actual
    assert actual.correction_drop == correction_drop, actual
    assert actual.surplus == surplus, actual
    assert actual.potential_drop == 15 * progress + correction_drop, actual
