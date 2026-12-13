#!/usr/bin/env python3
"""Independent compiler for Amano's exact 15/14 build-discharge cells.

This script has its own permutation, cyclic-run, feature, potential and replay
implementation.  It verifies Amano's physical sorting word for the
Heydari-Sudborough family and decomposes the word into:

* a fixed 32-flip boundary package with seven units of surplus; and
* one zero-slack 15-flip ticket for every generic 14-pancake layer.

A ticket is deliberately non-contiguous.  Its 13-flip build is executed in F1
and its two-flip discharge is executed later in F2.  The tickets are popped in
reverse order, so the construction is a genuine LIFO continuation stack.

The parameterized algebra is recorded in the accompanying proof note.  Finite
runs here independently replay the physical words and falsify over-broad local
lemmas.  They are not universal coverage for arbitrary permutations.
"""
from __future__ import annotations

import argparse
import csv
import json
from dataclasses import asdict, dataclass
from pathlib import Path

FLIP_COST = 14


@dataclass(frozen=True, slots=True)
class Run:
    left: int
    right: int
    length: int
    orientation: int

    @property
    def block(self) -> int:
        return int(self.length > 1)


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
class VerificationRow:
    m: int
    pancakes: int
    flips: int
    progress: int
    correction_drop: int
    surplus: int
    recurrent_cells: int
    boundary_flips: int
    boundary_progress: int
    boundary_correction_drop: int
    boundary_surplus: int


def adjacent(left: int, right: int, size: int) -> bool:
    return abs(left - right) in (1, size - 1)


def signed_gap(value: int, size: int) -> int:
    value %= size
    if value > size // 2:
        value -= size
    return value


def features(permutation: tuple[int, ...]) -> Features:
    size = len(permutation)
    runs: list[Run] = []
    begin = 0
    while begin < size:
        end = begin
        while end + 1 < size and adjacent(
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
        runs.append(
            Run(
                left=permutation[begin],
                right=permutation[end],
                length=length,
                orientation=orientation,
            )
        )
        begin = end + 1

    singleton = sum(run.length == 1 for run in runs)
    block = len(runs) - singleton
    hard = ss = sb = bb = 0
    for left, right in zip(runs, runs[1:]):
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

    top = runs[0].block
    bottom = runs[-1].block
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
    permutation: tuple[int, ...], lengths: tuple[int, ...]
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
        delta_two_end_blocks=(
            after.two_end_blocks - before.two_end_blocks
        ),
        delta_no_block=after.no_block - before.no_block,
        delta_bb=after.bb - before.bb,
        kinds=tuple(
            flip_kind(state, length)
            for state, length in zip(states, lengths)
        ),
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
    return tuple(
        shifted(value, layer) for value in (4, 6, 5, 4, 3, 7, 5)
    )


def s2() -> tuple[int, ...]:
    return (3, 5, 4, 3, 2, 6)


def f1(blocks: int) -> tuple[int, ...]:
    if blocks < 2 or blocks % 2:
        raise ValueError("F1 requires an even number of blocks")
    result = list(s0())
    for layer in range(2, blocks, 2):
        result.extend(s1(layer))
        result.extend(s2())
    return tuple(result)


def f2_parts(
    blocks: int,
) -> tuple[tuple[int, ...], tuple[tuple[int, tuple[int, ...]], ...], tuple[int, ...]]:
    if blocks < 4 or blocks % 2:
        raise ValueError("F2 requires an even number of blocks at least four")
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


def generic_build_word(layer: int) -> tuple[int, ...]:
    return s1(layer) + s2()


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


def verify_even_block_count(blocks: int) -> VerificationRow:
    start = heydari_sudborough(blocks)
    identity = tuple(range(1, 7 * blocks + 1))

    state, opening = segment(start, s0())
    _assert_segment(
        opening, flips=5, progress=3, correction_drop=51, surplus=26
    )

    state, exceptional = segment(state, generic_build_word(2))
    _assert_segment(
        exceptional, flips=13, progress=9, correction_drop=9, surplus=-38
    )

    generic_builds: dict[int, Segment] = {}
    for layer in range(4, blocks, 2):
        state, build = segment(state, generic_build_word(layer))
        _assert_segment(
            build, flips=13, progress=10, correction_drop=6, surplus=-26
        )
        assert (
            build.delta_singletons,
            build.delta_blocks,
            build.delta_hard,
            build.delta_ends,
            build.delta_two_end_blocks,
            build.delta_no_block,
            build.delta_bb,
        ) == (-14, 2, 0, 0, 0, 0, 2), build
        generic_builds[layer] = build

    prefix_word, middle_words, suffix_word = f2_parts(blocks)
    state, prefix = segment(state, prefix_word)
    expected_prefix_surplus = -12 if blocks % 4 == 2 else 2
    _assert_segment(
        prefix,
        flips=len(prefix_word),
        progress=10,
        correction_drop=6,
        surplus=expected_prefix_surplus,
    )

    discharges: dict[int, Segment] = {}
    for layer, word in middle_words:
        state, discharge = segment(state, word)
        _assert_segment(
            discharge, flips=2, progress=4, correction_drop=-6, surplus=26
        )
        assert discharge.kinds == ("productive", "productive"), discharge
        assert (
            discharge.delta_singletons,
            discharge.delta_blocks,
            discharge.delta_hard,
            discharge.delta_ends,
            discharge.delta_two_end_blocks,
            discharge.delta_no_block,
            discharge.delta_bb,
        ) == (0, -2, 0, 0, 0, 0, -2), discharge
        discharges[layer] = discharge

    state, suffix = segment(state, suffix_word)
    expected_suffix_surplus = 31 if blocks % 4 == 2 else 17
    _assert_segment(
        suffix,
        flips=len(suffix_word),
        progress=4,
        correction_drop=-1,
        surplus=expected_suffix_surplus,
    )
    assert state == identity, (blocks, state)

    expected_layers = tuple(range(4, blocks, 2))
    expected_discharges = tuple(range(blocks - 3, 2, -2))
    assert tuple(generic_builds) == expected_layers
    assert tuple(discharges) == expected_discharges
    assert len(generic_builds) == blocks // 2 - 2

    # The exact custody order is LIFO: build k is popped by layer m+1-k.
    for build_layer in expected_layers:
        discharge_layer = blocks + 1 - build_layer
        build = generic_builds[build_layer]
        discharge = discharges[discharge_layer]
        assert (
            build.flips + discharge.flips,
            build.progress + discharge.progress,
            build.correction_drop + discharge.correction_drop,
            build.surplus + discharge.surplus,
        ) == (15, 14, 0, 0)

    boundary_flips = opening.flips + exceptional.flips + prefix.flips + suffix.flips
    boundary_progress = (
        opening.progress + exceptional.progress + prefix.progress + suffix.progress
    )
    boundary_correction = (
        opening.correction_drop
        + exceptional.correction_drop
        + prefix.correction_drop
        + suffix.correction_drop
    )
    boundary_surplus = (
        opening.surplus
        + exceptional.surplus
        + prefix.surplus
        + suffix.surplus
    )
    assert (
        boundary_flips,
        boundary_progress,
        boundary_correction,
        boundary_surplus,
    ) == (32, 26, 65, 7)

    full_word = f1(blocks) + f2(blocks)
    final, full = segment(start, full_word)
    assert final == identity
    _assert_segment(
        full,
        flips=15 * blocks // 2 + 2,
        progress=7 * blocks - 2,
        correction_drop=65,
        surplus=7,
    )
    assert full.flips == boundary_flips + 15 * len(generic_builds)
    assert full.progress == boundary_progress + 14 * len(generic_builds)
    assert full.correction_drop == boundary_correction

    return VerificationRow(
        m=blocks,
        pancakes=7 * blocks,
        flips=full.flips,
        progress=full.progress,
        correction_drop=full.correction_drop,
        surplus=full.surplus,
        recurrent_cells=len(generic_builds),
        boundary_flips=boundary_flips,
        boundary_progress=boundary_progress,
        boundary_correction_drop=boundary_correction,
        boundary_surplus=boundary_surplus,
    )


def guard_necessity_witness() -> dict[str, object]:
    """A fixed pi showing that the 13-flip word is not an unguarded macro."""
    layer = 4
    prefix = (
        17, 18, 16, 13, 4, 12, 9, 8, 2, 21, 3,
        10, 14, 20, 11, 19, 15, 6, 7, 1, 5,
    )
    start = prefix + xi(3) + xi(4) + xi(5)
    end, result = segment(start, generic_build_word(layer))
    _assert_segment(
        result, flips=13, progress=9, correction_drop=6, surplus=-41
    )
    assert result.delta_singletons == -15
    assert result.delta_blocks == 3
    return {
        "layer": layer,
        "start": start,
        "cuts": generic_build_word(layer),
        "end": end,
        "ledger": asdict(result),
        "interpretation": (
            "The same physical word loses one unit of M-progress outside the "
            "guarded Amano entry interface."
        ),
    }


def state_after_generic_build(blocks: int, layer: int) -> tuple[int, ...]:
    if layer < 4 or layer >= blocks or layer % 2:
        raise ValueError("layer must be an even generic F1 layer")
    state = heydari_sudborough(blocks)
    state = apply(state, s0())[-1]
    for current in range(2, layer + 1, 2):
        state = apply(state, generic_build_word(current))[-1]
    return state


def count_immediate_two_flip_discharges(blocks: int, layer: int) -> int:
    """Bounded falsifier for the tempting immediate-discharge shortcut."""
    state = state_after_generic_build(blocks, layer)
    size = len(state)
    count = 0
    for first in range(2, size + 1):
        middle = flip(state, first)
        before = features(state)
        for second in range(2, size + 1):
            end = flip(middle, second)
            after = features(end)
            progress = measure(before) - measure(after)
            correction_drop = correction(before) - correction(after)
            if progress == 4 and correction_drop == -6:
                count += 1
    return count


def verify_range(max_blocks: int) -> list[VerificationRow]:
    if max_blocks < 4:
        raise ValueError("max_blocks must be at least four")
    return [
        verify_even_block_count(blocks)
        for blocks in range(4, max_blocks + 1, 2)
    ]


def write_tsv(rows: list[VerificationRow], path: Path) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("w", newline="", encoding="utf-8") as handle:
        writer = csv.DictWriter(handle, fieldnames=list(asdict(rows[0])))
        writer.writeheader()
        for row in rows:
            writer.writerow(asdict(row))


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--max-blocks", type=int, default=64)
    parser.add_argument(
        "--json-out", type=Path, default=Path("data/issue20_amano_cells.json")
    )
    parser.add_argument(
        "--tsv-out", type=Path, default=Path("data/issue20_amano_cells.tsv")
    )
    parser.add_argument(
        "--check-no-immediate-discharge",
        action="store_true",
        help="exhaust two-flip continuations after every generic build at m=12",
    )
    args = parser.parse_args()

    rows = verify_range(args.max_blocks)
    witness = guard_necessity_witness()
    no_immediate: dict[str, int] = {}
    if args.check_no_immediate_discharge:
        for layer in range(4, 12, 2):
            no_immediate[str(layer)] = count_immediate_two_flip_discharges(12, layer)
            assert no_immediate[str(layer)] == 0

    report = {
        "status": "parameterized family verified; arbitrary-state dispatch open",
        "flip_cost": FLIP_COST,
        "max_blocks": args.max_blocks,
        "rows": [asdict(row) for row in rows],
        "generic_cell": {
            "build": {
                "flips": 13,
                "progress": 10,
                "correction_drop": 6,
                "surplus": -26,
            },
            "discharge": {
                "flips": 2,
                "progress": 4,
                "correction_drop": -6,
                "surplus": 26,
            },
            "combined": {
                "flips": 15,
                "progress": 14,
                "correction_drop": 0,
                "surplus": 0,
            },
            "custody": "LIFO: build layer k is discharged at layer m+1-k",
        },
        "boundary_package": {
            "flips": 32,
            "progress": 26,
            "correction_drop": 65,
            "surplus": 7,
        },
        "guard_necessity_witness": witness,
        "immediate_two_flip_discharge_counts_m12": no_immediate,
    }
    args.json_out.parent.mkdir(parents=True, exist_ok=True)
    args.json_out.write_text(
        json.dumps(report, indent=2, sort_keys=True) + "\n", encoding="utf-8"
    )
    write_tsv(rows, args.tsv_out)
    print(json.dumps(report, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
