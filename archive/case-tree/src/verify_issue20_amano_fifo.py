#!/usr/bin/env python3
"""Verify Amano's exact FIFO pipeline and the P-26q escrow accounting."""
from __future__ import annotations

import argparse
import csv
import json
from collections import deque
from dataclasses import asdict, dataclass
from pathlib import Path

from issue20_amano_fifo_model import (
    ESCROW_PER_BATCH,
    FLIP_COST,
    QueueEvent,
    Segment,
    VerificationRow,
    _assert_segment,
    apply,
    batch,
    batch_sequence,
    containing_run,
    created_junction,
    expected_anchor_sequence,
    f1,
    f2,
    f2_parts,
    features,
    find_run,
    flip,
    future_fragments,
    generic_build_word,
    heydari_sudborough,
    potential,
    queue_event,
    s0,
    segment,
    selected_fragments,
)


@dataclass(frozen=True, slots=True)
class ParityFinalFactorization:
    before: tuple[int, ...]
    after_first: tuple[int, ...]
    after_second: tuple[int, ...]
    word: tuple[int, int]
    suffix: tuple[int, ...]


def expected_parity_final_states(blocks: int) -> ParityFinalFactorization:
    """Return the exact pre/mid/post states for the final FIFO layer."""
    if blocks < 6 or blocks % 2:
        raise ValueError("blocks must be even and at least six")
    size = 7 * blocks
    if blocks % 4 == 2:
        before = (
            tuple(range(size - 27, size - 13))
            + tuple(range(size - 2, size - 8, -1))
            + tuple(range(size - 13, size - 7))
            + tuple(range(size - 28, 0, -1))
            + (size - 1, size)
        )
        after_first = (
            tuple(range(size - 8, size - 14, -1))
            + tuple(range(size - 7, size - 1))
            + tuple(range(size - 14, 0, -1))
            + (size - 1, size)
        )
        after_second = (
            tuple(range(size - 13, size - 1))
            + tuple(range(size - 14, 0, -1))
            + (size - 1, size)
        )
        return ParityFinalFactorization(
            before=before,
            after_first=after_first,
            after_second=after_second,
            word=(26, 6),
            suffix=(12, size - 2),
        )

    before = (
        tuple(range(size - 27, size - 13))
        + (size - 2, size - 1)
        + tuple(range(size - 3, size - 8, -1))
        + tuple(range(size - 13, size - 7))
        + tuple(range(size - 28, 0, -1))
        + (size,)
    )
    after_first = (
        tuple(range(size - 8, size - 14, -1))
        + tuple(range(size - 7, size - 2))
        + (size - 1, size - 2)
        + tuple(range(size - 14, 0, -1))
        + (size,)
    )
    after_second = (
        tuple(range(size - 13, size - 2))
        + (size - 1, size - 2)
        + tuple(range(size - 14, 0, -1))
        + (size,)
    )
    return ParityFinalFactorization(
        before=before,
        after_first=after_first,
        after_second=after_second,
        word=(27, 6),
        suffix=(13, 2, size - 1),
    )


def verify_even_block_count(
    blocks: int,
    *,
    return_events: bool = False,
) -> VerificationRow | tuple[VerificationRow, tuple[QueueEvent, ...]]:
    if blocks < 4 or blocks % 2:
        raise ValueError("blocks must be even and at least four")

    state = heydari_sudborough(blocks)
    identity = tuple(range(1, 7 * blocks + 1))
    initial_potential = potential(features(state))
    events: list[QueueEvent] = []
    outstanding: deque[int] = deque()

    state, opening = segment(state, s0())
    _assert_segment(opening, flips=5, progress=3, correction_drop=51, surplus=26)

    state, exceptional = segment(state, generic_build_word(2))
    _assert_segment(
        exceptional, flips=13, progress=9, correction_drop=9, surplus=-38
    )

    build_layers = tuple(range(4, blocks, 2))
    for build_layer in build_layers:
        q_before = len(outstanding)
        state, build_result = segment(state, generic_build_word(build_layer))
        _assert_segment(
            build_result,
            flips=13,
            progress=10,
            correction_drop=6,
            surplus=-26,
        )
        assert (
            build_result.delta_singletons,
            build_result.delta_blocks,
            build_result.delta_hard,
            build_result.delta_ends,
            build_result.delta_two_end_blocks,
            build_result.delta_no_block,
            build_result.delta_bb,
        ) == (-14, 2, 0, 0, 0, 0, 2), build_result
        outstanding.append(build_layer)
        event = queue_event(
            kind="enqueue",
            batch_id=build_layer,
            result=build_result,
            q_before=q_before,
            q_after=len(outstanding),
        )
        assert event.escrow_drop == FLIP_COST * 13
        assert event.escrow_surplus == 0
        events.append(event)

        fragments = selected_fragments(state, batch(build_layer))
        assert tuple(run.values for run in fragments) == future_fragments(build_layer)

    prefix_word, middle_words, suffix_word = f2_parts(blocks)
    state, prefix = segment(state, prefix_word)
    _assert_segment(
        prefix,
        flips=len(prefix_word),
        progress=10,
        correction_drop=6,
        surplus=-12 if blocks % 4 == 2 else 2,
    )

    if outstanding:
        first = outstanding[0]
        first_run = find_run(state, batch(first))
        assert first_run.values == batch_sequence(first)
        for future in tuple(outstanding)[1:]:
            fragments = selected_fragments(state, batch(future))
            assert sorted(run.length for run in fragments) == [6, 8]

    discharge_labels = tuple(layer for layer, _ in middle_words)
    mapped_builds = tuple(blocks + 1 - layer for layer in discharge_labels)
    assert mapped_builds == build_layers

    core = frozenset(range(1, 15))
    consumed: list[int] = []
    parity_final_custody = not build_layers
    for discharge_label, word in middle_words:
        assert outstanding, (blocks, discharge_label)
        q_before = len(outstanding)
        build_layer = outstanding.popleft()
        consumed.append(build_layer)
        assert build_layer == blocks + 1 - discharge_label

        anchor = containing_run(state, core)
        assert anchor.values == expected_anchor_sequence(blocks, build_layer)
        current = find_run(state, batch(build_layer))
        assert current.values == batch_sequence(build_layer)

        next_layer = build_layer + 2
        if next_layer < blocks:
            fragments = selected_fragments(state, batch(next_layer))
            assert tuple(run.values for run in fragments) == future_fragments(next_layer)
            expected_final = None
        else:
            assert build_layer == blocks - 2
            expected_final = expected_parity_final_states(blocks)
            assert state == expected_final.before
            assert word == expected_final.word
            assert suffix_word == expected_final.suffix

        attachment = created_junction(state, word[0])
        expected_attachment = (
            7 * (build_layer - 2),
            7 * (build_layer - 2) + 1,
        )
        assert attachment == expected_attachment
        after_first = flip(state, word[0])
        if expected_final is not None:
            assert after_first == expected_final.after_first
        grown_anchor = containing_run(after_first, core)
        expected_grown = tuple(range(7 * build_layer, 0, -1))
        if blocks % 4 == 0:
            expected_grown += (7 * blocks,)
        assert grown_anchor.values == expected_grown

        preparation = created_junction(after_first, word[1])
        expected_preparation = (7 * build_layer + 6, 7 * build_layer + 7)
        assert preparation == expected_preparation

        end_state, discharge = segment(state, word)
        if expected_final is not None:
            assert end_state == expected_final.after_second
            parity_final_custody = True
        _assert_segment(
            discharge,
            flips=2,
            progress=4,
            correction_drop=-6,
            surplus=26,
        )
        assert discharge.kinds == ("productive", "productive")
        assert (
            discharge.delta_singletons,
            discharge.delta_blocks,
            discharge.delta_hard,
            discharge.delta_ends,
            discharge.delta_two_end_blocks,
            discharge.delta_no_block,
            discharge.delta_bb,
        ) == (0, -2, 0, 0, 0, 0, -2), discharge
        event = queue_event(
            kind="dequeue",
            batch_id=build_layer,
            result=discharge,
            q_before=q_before,
            q_after=len(outstanding),
        )
        assert event.escrow_drop == FLIP_COST * 2
        assert event.escrow_surplus == 0
        events.append(event)
        state = end_state

        if next_layer < blocks:
            prepared = find_run(state, batch(next_layer))
            assert prepared.values == batch_sequence(next_layer)

    assert tuple(consumed) == build_layers
    assert not outstanding
    assert parity_final_custody

    state, suffix = segment(state, suffix_word)
    _assert_segment(
        suffix,
        flips=len(suffix_word),
        progress=4,
        correction_drop=-1,
        surplus=31 if blocks % 4 == 2 else 17,
    )
    assert state == identity

    boundary = (opening, exceptional, prefix, suffix)
    boundary_flips = sum(piece.flips for piece in boundary)
    boundary_progress = sum(piece.progress for piece in boundary)
    boundary_correction = sum(piece.correction_drop for piece in boundary)
    boundary_surplus = sum(piece.surplus for piece in boundary)
    assert (
        boundary_flips,
        boundary_progress,
        boundary_correction,
        boundary_surplus,
    ) == (32, 26, 65, 7)

    total_flips = boundary_flips + sum(event.flips for event in events)
    total_progress = boundary_progress + sum(event.progress for event in events)
    total_correction = boundary_correction + sum(
        event.correction_drop for event in events
    )
    total_surplus = boundary_surplus + sum(
        15 * event.progress + event.correction_drop - FLIP_COST * event.flips
        for event in events
    )
    assert total_flips == 15 * blocks // 2 + 2
    assert total_progress == 7 * blocks - 2
    assert total_correction == 65
    assert total_surplus == 7
    assert initial_potential - potential(features(state)) == (
        FLIP_COST * total_flips + total_surplus
    )

    row = VerificationRow(
        m=blocks,
        pancakes=7 * blocks,
        flips=total_flips,
        progress=total_progress,
        correction_drop=total_correction,
        surplus=total_surplus,
        generic_batches=len(build_layers),
        boundary_flips=boundary_flips,
        boundary_progress=boundary_progress,
        boundary_correction_drop=boundary_correction,
        boundary_surplus=boundary_surplus,
        first_batch=build_layers[0] if build_layers else None,
        last_batch=build_layers[-1] if build_layers else None,
        fifo=tuple(consumed) == build_layers,
        escrow_local=all(event.escrow_surplus >= 0 for event in events),
        parity_final_custody=parity_final_custody,
        sorted=True,
    )
    if return_events:
        return row, tuple(events)
    return row


def verify_range(max_blocks: int) -> list[VerificationRow]:
    if max_blocks < 4:
        raise ValueError("max_blocks must be at least four")
    maximum = max_blocks - max_blocks % 2
    rows: list[VerificationRow] = []
    for blocks in range(4, maximum + 1, 2):
        result = verify_even_block_count(blocks)
        assert isinstance(result, VerificationRow)
        rows.append(result)
    return rows


def write_tsv(rows: list[VerificationRow], path: Path) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("w", newline="", encoding="utf-8") as handle:
        writer = csv.DictWriter(
            handle,
            fieldnames=list(asdict(rows[0])),
            delimiter="\t",
            lineterminator="\n",
        )
        writer.writeheader()
        for row in rows:
            writer.writerow(asdict(row))


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--max-blocks", type=int, default=64)
    parser.add_argument("--extra-blocks", type=int, nargs="*", default=[])
    parser.add_argument(
        "--json-out", type=Path, default=Path("data/issue20_amano_fifo.json")
    )
    parser.add_argument(
        "--tsv-out", type=Path, default=Path("data/issue20_amano_fifo.tsv")
    )
    args = parser.parse_args()

    rows = verify_range(args.max_blocks)
    known = {row.m for row in rows}
    for blocks in args.extra_blocks:
        if blocks not in known:
            result = verify_even_block_count(blocks)
            assert isinstance(result, VerificationRow)
            rows.append(result)
    rows.sort(key=lambda row: row.m)

    report = {
        "status": (
            "Amano FIFO escrow pipeline proved with explicit parity-final "
            "factorization; universal dispatch open"
        ),
        "flip_cost": FLIP_COST,
        "escrow_per_batch": ESCROW_PER_BATCH,
        "order": "FIFO",
        "lifo_claim": False,
        "augmented_potential": "P_hat = P - 26q",
        "generic_enqueue": {
            "flips": 13,
            "progress": 10,
            "correction_drop": 6,
            "ordinary_surplus": -26,
            "delta_q": 1,
            "escrow_surplus": 0,
        },
        "generic_dequeue": {
            "flips": 2,
            "progress": 4,
            "correction_drop": -6,
            "ordinary_surplus": 26,
            "delta_q": -1,
            "escrow_surplus": 0,
        },
        "parity_final_layer": {
            "m_mod_4_eq_2": "(26,6) then suffix (12,7m-2)",
            "m_mod_4_eq_0": "(27,6) then suffix (13,2,7m-1)",
            "custody": "exact symbolic factorization asserted",
        },
        "boundary_package": {
            "flips": 32,
            "progress": 26,
            "correction_drop": 65,
            "surplus": 7,
        },
        "rows": [asdict(row) for row in rows],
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
