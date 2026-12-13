#!/usr/bin/env python3
"""Verify the parameterized issue #20 potential and version map.

This is a self-contained arithmetic and finite-consistency checker. It proves no
arbitrary-n coverage theorem. It verifies:

* the envelope and terminal value of P_a and P_{a,lambda};
* the canonical coefficient/repair-density ladder;
* Amano build/discharge ledgers and the complete ticket-weight interval;
* the maximal distributed-excess reserve X;
* a fixed-origin anchored maximum packing of stored 14-label tickets on the
  retained Amano family; and
* the ticket-free all-block Cohen-Blum shortfall and seven-domino residual
  dichotomy, together with a certificate showing why it cannot be promoted to
  the ticketed potential without a Q=0 guard.
"""
from __future__ import annotations

import argparse
import itertools
import json
import math
from dataclasses import asdict, dataclass
from pathlib import Path
from typing import Iterable


@dataclass(frozen=True, slots=True)
class Run:
    values: tuple[int, ...]
    orientation: int

    @property
    def length(self) -> int:
        return len(self.values)

    @property
    def block(self) -> bool:
        return self.length > 1

    @property
    def labels(self) -> frozenset[int]:
        return frozenset(self.values)


@dataclass(frozen=True, slots=True)
class Features:
    singleton: int
    block: int
    hard: int
    bb: int
    ends: int
    two_end_blocks: int
    no_block: int
    distributed_excess: int

    @property
    def measure(self) -> int:
        return self.singleton + 2 * self.block


@dataclass(frozen=True, slots=True)
class VersionRow:
    a: int
    coefficient_numerator: int
    coefficient_denominator: int
    coefficient: float
    optimal_cell_slack: int
    normalized_repair_density: float
    native_cell_flips: int
    native_cell_progress: int
    balanced_ticket_weight_at_lambda_0: float
    balanced_half_cell_slack: float
    build_ticket_min_at_lambda_0: int
    discharge_ticket_max_at_lambda_0: int
    boundary_surplus: int


@dataclass(frozen=True, slots=True)
class AmanoRow:
    blocks: int
    pancakes: int
    generic_cells: int
    max_ticket_packing: int
    final_ticket_packing: int
    exact_fifo_ticket_peak: int
    sorted: bool


def adjacent(left: int, right: int, size: int) -> bool:
    return abs(left - right) in (1, size - 1)


def signed_gap(value: int, size: int) -> int:
    value %= size
    if value > size // 2:
        value -= size
    return value


def decompose(permutation: tuple[int, ...]) -> tuple[Run, ...]:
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
    runs = decompose(permutation)
    size = len(permutation)
    singleton = sum(not run.block for run in runs)
    block = len(runs) - singleton
    hard = 0
    bb = 0
    for left, right in zip(runs, runs[1:]):
        if left.block and right.block:
            bb += 1
            hard += int(
                left.orientation == right.orientation
                and abs(signed_gap(right.values[0] - left.values[-1], size)) == 3
            )
    ends = int(runs[0].block) + int(runs[-1].block)
    excesses = [run.length - 2 for run in runs if run.block]
    distributed_excess = 0 if len(excesses) <= 1 else sum(excesses) - max(excesses)
    return Features(
        singleton=singleton,
        block=block,
        hard=hard,
        bb=bb,
        ends=ends,
        two_end_blocks=int(ends == 2 and block >= 2),
        no_block=int(block == 0),
        distributed_excess=distributed_excess,
    )


def potential_a(value: Features, a: int) -> int:
    return (
        a * value.singleton
        + 2 * a * value.block
        + 2
        - value.hard
        - 3 * value.bb
        - (a + 2) * value.ends
        + 5 * value.two_end_blocks
        + (2 * a + 1) * value.no_block
    )


def potential_a_lambda(value: Features, a: int, lam: int) -> int:
    if not (0 <= lam <= a):
        raise ValueError("lambda must satisfy 0 <= lambda <= a")
    return potential_a(value, a) + lam * value.distributed_excess


def flip(permutation: tuple[int, ...], length: int) -> tuple[int, ...]:
    if length < 2 or length > len(permutation):
        raise ValueError(length)
    return tuple(reversed(permutation[:length])) + permutation[length:]


def apply(permutation: tuple[int, ...], word: Iterable[int]) -> tuple[int, ...]:
    for length in word:
        permutation = flip(permutation, length)
    return permutation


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


def build_word(layer: int) -> tuple[int, ...]:
    return s1(layer) + s2()


def f1(blocks: int) -> tuple[int, ...]:
    word = list(s0())
    for layer in range(2, blocks, 2):
        word.extend(build_word(layer))
    return tuple(word)


def f2_parts(
    blocks: int,
) -> tuple[
    tuple[int, ...],
    tuple[tuple[int, tuple[int, ...]], ...],
    tuple[int, ...],
]:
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
    return prefix + tuple(value for _, word in middle for value in word) + suffix


def cyclic_interval(start: int, length: int, size: int) -> frozenset[int]:
    # Labels in the Amano compiler are 1..size.
    return frozenset(((start - 1 + offset) % size) + 1 for offset in range(length))


def stored_ticket_supports(permutation: tuple[int, ...]) -> tuple[frozenset[int], ...]:
    size = len(permutation)
    if size <= 14:
        return ()
    runs = decompose(permutation)
    run_sets = [run.labels for run in runs]
    supports: set[frozenset[int]] = set()
    for start in range(1, size + 1):
        support = cyclic_interval(start, 14, size)
        # The fixed-origin boundary package owns the anchor label 1 and the
        # final label size. Only proper interior cells are ticket candidates.
        if 1 in support or size in support:
            continue
        exact = [labels for labels in run_sets if labels <= support]
        if not exact:
            continue
        union = frozenset().union(*exact)
        if union != support:
            continue
        lengths = sorted(len(labels) for labels in exact)
        if lengths in ([14], [6, 8]):
            supports.add(support)
    return tuple(sorted(supports, key=lambda item: min(item)))


def max_disjoint_ticket_count(permutation: tuple[int, ...]) -> int:
    supports = stored_ticket_supports(permutation)
    if not supports:
        return 0
    # Candidate counts on the retained family are small. Exact branch-and-bound
    # keeps this checker simple and also catches accidental overlaps.
    order = sorted(supports, key=lambda support: len(support))
    best = 0

    def search(index: int, used: frozenset[int], count: int) -> None:
        nonlocal best
        if count + (len(order) - index) <= best:
            return
        if index == len(order):
            best = max(best, count)
            return
        search(index + 1, used, count)
        support = order[index]
        if used.isdisjoint(support):
            search(index + 1, used | support, count + 1)

    search(0, frozenset(), 0)
    return best


def phi_max(permutation: tuple[int, ...]) -> int:
    """The a=lambda=15 candidate, including maximum-packed ticket debt."""
    return (
        potential_a_lambda(features(permutation), 15, 15)
        - 176 * max_disjoint_ticket_count(permutation)
    )


def version_rows() -> list[VersionRow]:
    rows: list[VersionRow] = []
    for a in range(15, 10, -1):
        width = 15 - a
        rows.append(
            VersionRow(
                a=a,
                coefficient_numerator=a,
                coefficient_denominator=a - 1,
                coefficient=a / (a - 1),
                optimal_cell_slack=width,
                normalized_repair_density=width / (a - 1),
                native_cell_flips=a,
                native_cell_progress=a - 1,
                balanced_ticket_weight_at_lambda_0=(5 * a - 23) / 2,
                balanced_half_cell_slack=width / 2,
                build_ticket_min_at_lambda_0=3 * a - 19,
                discharge_ticket_max_at_lambda_0=2 * a - 4,
                boundary_surplus=37 - 2 * a,
            )
        )
    return rows


def verify_envelopes(max_n: int) -> dict[str, int]:
    permutations = 0
    checks = 0
    for size in range(4, max_n + 1):
        for permutation in itertools.permutations(range(size)):
            permutations += 1
            value = features(permutation)
            for a in range(11, 16):
                for lam in (0, 1, a):
                    actual = potential_a_lambda(value, a, lam)
                    assert actual <= a * size + 2 * a + 3, (
                        size,
                        permutation,
                        a,
                        lam,
                        actual,
                    )
                    if value.singleton == 0 and value.block == 1:
                        assert value.distributed_excess == 0
                        assert actual == -2
                    checks += 1
    return {"permutations": permutations, "potential_checks": checks}


def verify_amano(max_blocks: int) -> list[AmanoRow]:
    rows: list[AmanoRow] = []
    for blocks in range(4, max_blocks + 1, 2):
        state = heydari_sudborough(blocks)
        identity = tuple(range(1, 7 * blocks + 1))
        peak = max_disjoint_ticket_count(state)
        state = apply(state, s0())
        state = apply(state, build_word(2))
        peak = max(peak, max_disjoint_ticket_count(state))

        generic = tuple(range(4, blocks, 2))
        for index, layer in enumerate(generic):
            before = features(state)
            q_before = max_disjoint_ticket_count(state)
            state = apply(state, build_word(layer))
            after = features(state)
            q_after = max_disjoint_ticket_count(state)
            delta_x = after.distributed_excess - before.distributed_excess
            assert delta_x == (9 if index == 0 else 10), (
                blocks,
                layer,
                delta_x,
            )
            assert q_after >= q_before + 1, (blocks, layer, q_before, q_after)
            for a in range(11, 16):
                for lam in (0, 1, a):
                    min_weight = 3 * a - 19 + 10 * lam
                    max_weight = 2 * a - 4 + 10 * lam
                    assert min_weight <= max_weight
                    # The first recurrent build has one extra lambda of slack.
                    build_drop = (
                        potential_a_lambda(before, a, lam)
                        - potential_a_lambda(after, a, lam)
                    )
                    assert build_drop + min_weight >= 13 * (a - 1)
            peak = max(peak, q_after)

        prefix, middle, suffix = f2_parts(blocks)
        state = apply(state, prefix)
        peak = max(peak, max_disjoint_ticket_count(state))
        for _, word in middle:
            before = features(state)
            q_before = max_disjoint_ticket_count(state)
            state = apply(state, word)
            after = features(state)
            q_after = max_disjoint_ticket_count(state)
            assert after.distributed_excess - before.distributed_excess == -10
            assert q_after >= q_before - 1
            for a in range(11, 16):
                for lam in (0, 1, a):
                    max_weight = 2 * a - 4 + 10 * lam
                    discharge_drop = (
                        potential_a_lambda(before, a, lam)
                        - potential_a_lambda(after, a, lam)
                    )
                    assert discharge_drop - max_weight >= 2 * (a - 1)
            peak = max(peak, q_after)

        state = apply(state, suffix)
        final_q = max_disjoint_ticket_count(state)
        assert state == identity
        assert final_q == 0
        rows.append(
            AmanoRow(
                blocks=blocks,
                pancakes=7 * blocks,
                generic_cells=len(generic),
                max_ticket_packing=peak,
                final_ticket_packing=final_q,
                exact_fifo_ticket_peak=len(generic),
                sorted=True,
            )
        )
    return rows


def verify_all_block_map(max_blocks: int) -> dict[str, object]:
    algebra_checks = 0
    dichotomy_checks = 0
    first_seven_domino_threshold = 56

    for a in range(11, 16):
        for blocks in range(2, max_blocks + 1):
            for hard in range(blocks):
                for distributed_excess in range(0, blocks + 1):
                    # Exact difference between the generic burnt bound 2B-2
                    # and the P_{a,lambda} endpoint budget, in potential units.
                    for lam in (0, 1, a):
                        shortfall = blocks + hard - 6 - lam * distributed_excess
                        start = (
                            (2 * a - 3) * blocks
                            + 6
                            - 2 * a
                            - hard
                            + lam * distributed_excess
                        )
                        endpoint_drop = start - (-2)
                        calculated = (a - 1) * (2 * blocks - 2) - endpoint_drop
                        assert calculated == shortfall
                        algebra_checks += 1

    # Maximal exact candidate: a=lambda=15. If the Cohen-Blum endpoint macro
    # does not pay, domino density is > (13B-8)/15. For B>=56 this forces a
    # cyclic target run of at least seven consecutive domino blocks.
    for blocks in range(2, max_blocks + 1):
        for dominoes in range(blocks + 1):
            non_dominoes = blocks - dominoes
            minimum_x = max(0, non_dominoes - 1)
            for hard in range(blocks):
                fails = 15 * minimum_x < blocks + hard - 6
                no_seven_consecutive_possible = (
                    dominoes <= 6 * non_dominoes if non_dominoes else dominoes < 7
                )
                if blocks >= first_seven_domino_threshold and fails:
                    assert not no_seven_consecutive_possible, (
                        blocks,
                        dominoes,
                        hard,
                        minimum_x,
                    )
                dichotomy_checks += 1

    thresholds = {}
    for consecutive in (5, 6, 7):
        denominator = 15 - 2 * consecutive
        thresholds[str(consecutive)] = (
            math.ceil(8 * consecutive / denominator) if denominator > 0 else None
        )
    assert thresholds == {"5": 8, "6": 16, "7": 56}

    # The endpoint calculation above is for P_15+15X, not Phi_max, because it
    # does not include the -176Q term.  This exact all-block state carries one
    # ticket and demonstrates that the distinction is material.
    ticketed_state = (16, 1) + tuple(range(15, 1, -1))
    ticketed_features = features(ticketed_state)
    terminal = tuple(range(1, len(ticketed_state) + 1))
    ordinary_drop = potential_a_lambda(ticketed_features, 15, 15) - (-2)
    ticketed_drop = phi_max(ticketed_state) - phi_max(terminal)
    assert ticketed_features.block == 2
    assert ticketed_features.hard == 0
    assert ticketed_features.distributed_excess == 0
    assert max_disjoint_ticket_count(ticketed_state) == 1
    assert ordinary_drop == 32
    assert ticketed_drop == -144

    return {
        "algebra_checks": algebra_checks,
        "dichotomy_checks": dichotomy_checks,
        "maximal_lambda": 15,
        "seven_domino_threshold": first_seven_domino_threshold,
        "historical_extraction_thresholds": thresholds,
        "refuted_extraction_targets": {
            "5": {"proposed": 7, "exact_spectator_worst": 9},
            "6": {"proposed": 9, "exact_spectator_worst": 11},
            "7": {"proposed": 11, "exact_spectator_worst": 13},
        },
        "ticket_guard": {
            "state": list(ticketed_state),
            "ticket_count": 1,
            "ordinary_endpoint_drop": ordinary_drop,
            "phi_max_endpoint_drop": ticketed_drop,
            "conclusion": "all-block dichotomy needs Q=0 or ticket discharge",
        },
    }


def audit(max_n: int, max_amano_blocks: int, max_all_blocks: int) -> dict[str, object]:
    rows = version_rows()
    # Diophantine and coefficient checks.
    for row in rows:
        a = row.a
        assert 14 * a - 15 * (a - 1) == 15 - a
        assert math.isclose(
            row.coefficient - 15 / 14,
            (15 - a) / (14 * (a - 1)),
        )
        assert row.build_ticket_min_at_lambda_0 <= row.discharge_ticket_max_at_lambda_0
        assert (
            row.discharge_ticket_max_at_lambda_0
            - row.build_ticket_min_at_lambda_0
            == row.optimal_cell_slack
        )
        assert row.native_cell_flips == a
        assert row.native_cell_progress == a - 1

    envelopes = verify_envelopes(max_n)
    amano = verify_amano(max_amano_blocks)
    all_block = verify_all_block_map(max_all_blocks)
    return {
        "status": "version map verified; universal dispatch remains open",
        "potential_family": (
            "P_a = aS+2aB+2-H-3BB-(a+2)T+5E+(2a+1)U"
        ),
        "distributed_excess": (
            "X = sum_{blocks}(length-2) - max_{blocks}(length-2)"
        ),
        "combined_family": "Phi = P_a + lambda X - w Q_pack",
        "ticket_packing_scope": (
            "fixed-origin anchored packing on the retained Amano family; "
            "not target-rotation invariant"
        ),
        "constraints": {
            "a": "11..15 in retained map; a<=15 forced by the 15/14 lower bound",
            "lambda": "0 <= lambda <= a",
            "ticket_weight": (
                "3a-19+10lambda <= w <= 2a-4+10lambda"
            ),
            "balanced_weight": "w = 10lambda + (5a-23)/2",
        },
        "fastest_candidate_version": {
            "a": 15,
            "lambda": 15,
            "ticket_weight": 176,
            "coefficient": "15/14",
            "potential": "Phi_max = P_15 + 15X - 176Q_pack",
        },
        "versions": [asdict(row) for row in rows],
        "envelope_audit": envelopes,
        "amano": [asdict(row) for row in amano],
        "all_block": all_block,
    }


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--max-n", type=int, default=8)
    parser.add_argument("--max-amano-blocks", type=int, default=20)
    parser.add_argument("--max-all-blocks", type=int, default=100)
    parser.add_argument(
        "--json-out",
        type=Path,
        default=Path("data/issue20_version_map.json"),
    )
    args = parser.parse_args()

    report = audit(args.max_n, args.max_amano_blocks, args.max_all_blocks)
    text = json.dumps(report, indent=2, sort_keys=True)
    print(text)
    args.json_out.parent.mkdir(parents=True, exist_ok=True)
    args.json_out.write_text(text + "\n", encoding="utf-8")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
