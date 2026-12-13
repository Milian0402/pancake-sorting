#!/usr/bin/env python3
"""Independent local audit for issue #20's 15/14 potential.

The implementation does not share a state representation with the C++
target-dihedral scanner. It checks the global potential identities, every
prefix-flip class, the exact no-split boundary formulas used in the proof note,
the all-singleton opening, a post-opening charging counterexample, and direct
unquotiented paying depths for small n.

All exhaustive checks are falsification evidence only. They are not an
arbitrary-n proof.
"""
from __future__ import annotations

import argparse
import itertools
import json
from collections import Counter, defaultdict
from dataclasses import asdict, dataclass
from pathlib import Path


@dataclass(frozen=True, slots=True)
class Run:
    lo: int
    hi: int
    left: int
    right: int
    length: int
    orientation: int

    @property
    def is_block(self) -> int:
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
    run_count: int

    @property
    def ends(self) -> int:
        return self.top_block + self.bottom_block


def adjacent(a: int, b: int, n: int) -> bool:
    return abs(a - b) in (1, n - 1)


def signed_gap(value: int, n: int) -> int:
    value %= n
    if value > n // 2:
        value -= n
    return value


def decompose_runs(p: tuple[int, ...]) -> tuple[Run, ...]:
    n = len(p)
    runs: list[Run] = []
    lo = 0
    while lo < n:
        hi = lo
        while hi + 1 < n and adjacent(p[hi], p[hi + 1], n):
            hi += 1
        length = hi - lo + 1
        orientation = 0
        if length > 1:
            orientation = 1 if (p[lo + 1] - p[lo]) % n == 1 else -1
        runs.append(
            Run(
                lo=lo,
                hi=hi,
                left=p[lo],
                right=p[hi],
                length=length,
                orientation=orientation,
            )
        )
        lo = hi + 1
    return tuple(runs)


def reverse_run(run: Run) -> Run:
    return Run(
        lo=0,
        hi=run.length - 1,
        left=run.right,
        right=run.left,
        length=run.length,
        orientation=-run.orientation,
    )


def hard_link(left: Run, right: Run, n: int) -> int:
    return int(
        left.is_block
        and right.is_block
        and left.orientation == right.orientation
        and abs(signed_gap(right.left - left.right, n)) == 3
    )


def merge_runs(left: Run, right: Run, n: int) -> Run:
    assert adjacent(left.right, right.left, n)
    if left.is_block:
        orientation = left.orientation
    elif right.is_block:
        orientation = right.orientation
    else:
        orientation = 1 if (right.left - left.right) % n == 1 else -1
    if left.is_block and right.is_block:
        assert left.orientation == right.orientation
    return Run(
        lo=0,
        hi=left.length + right.length - 1,
        left=left.left,
        right=right.right,
        length=left.length + right.length,
        orientation=orientation,
    )


def features(p: tuple[int, ...]) -> Features:
    n = len(p)
    runs = decompose_runs(p)
    singleton = sum(run.length == 1 for run in runs)
    block = len(runs) - singleton
    hard = ss = sb = bb = 0
    for left, right in zip(runs, runs[1:]):
        if left.is_block and right.is_block:
            bb += 1
        elif left.is_block or right.is_block:
            sb += 1
        else:
            ss += 1
        hard += hard_link(left, right, n)

    top = runs[0].is_block
    bottom = runs[-1].is_block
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
        run_count=len(runs),
    )


def potential_original(p: tuple[int, ...]) -> int:
    f = features(p)
    return (
        15 * f.singleton
        + 30 * f.block
        + 2
        - f.hard
        - 3 * f.bb
        - 17 * f.ends
        + 5 * f.two_end_blocks
        + 31 * f.no_block
    )


def potential_atom(p: tuple[int, ...]) -> int:
    f = features(p)
    return (
        17 * f.singleton
        + 24 * f.block
        - f.hard
        - 13 * f.top_block
        - 13 * f.bottom_block
        + 5 * f.two_end_blocks
        + 31 * f.no_block
        - 2 * f.ss
        + 2 * f.sb
        + 3 * f.bb
    )


def correction(f: Features) -> int:
    return (
        2
        - f.hard
        - 3 * f.bb
        - 17 * f.ends
        + 5 * f.two_end_blocks
        + 31 * f.no_block
    )


def flip(p: tuple[int, ...], k: int) -> tuple[int, ...]:
    return tuple(reversed(p[:k])) + p[k:]


def flip_kind(p: tuple[int, ...], k: int) -> str:
    n = len(p)
    if k == n:
        return "full"
    destroyed = adjacent(p[k - 1], p[k], n)
    created = adjacent(p[0], p[k], n)
    return {
        (False, True): "productive",
        (False, False): "restart",
        (True, False): "split",
        (True, True): "exchange",
    }[(destroyed, created)]


def raw_drop(before: Features, after: Features) -> int:
    return 15 * (before.singleton - after.singleton) + 30 * (
        before.block - after.block
    )


def correction_drop(before: Features, after: Features) -> int:
    """Return C(before)-C(after), using after-minus-before feature deltas."""
    return (
        (after.hard - before.hard)
        + 3 * (after.bb - before.bb)
        + 17 * (after.ends - before.ends)
        - 5 * (after.two_end_blocks - before.two_end_blocks)
        - 31 * (after.no_block - before.no_block)
    )


def expected_run_delta(p: tuple[int, ...], k: int) -> int:
    n = len(p)
    if k == n:
        return 0
    destroyed = int(adjacent(p[k - 1], p[k], n))
    created = int(adjacent(p[0], p[k], n))
    return destroyed - created


def opening_move(p: tuple[int, ...]) -> tuple[int, tuple[int, ...], int]:
    """Construct the first paying join from an all-singleton state."""
    f = features(p)
    assert f.no_block == 1
    n = len(p)
    top = p[0]
    positions = sorted(p.index(neighbor) for neighbor in ((top - 1) % n, (top + 1) % n))
    cut = next(position for position in positions if position >= 2)
    after = flip(p, cut)
    assert flip_kind(p, cut) == "productive"
    assert features(after).block == 1
    drop = potential_original(p) - potential_original(after)
    assert drop >= 31
    return cut, after, drop


def post_opening_counterexample() -> dict[str, object]:
    """Verify a U=0 setup-plus-join macro that pays after only one join."""
    start = (0, 3, 5, 4, 2, 1, 6)
    cuts = (2, 4)
    middle = flip(start, cuts[0])
    end = flip(middle, cuts[1])
    states = (start, middle, end)
    assert all(features(state).no_block == 0 for state in states)
    assert flip_kind(start, cuts[0]) == "restart"
    assert flip_kind(middle, cuts[1]) == "productive"

    before = features(middle)
    after = features(end)
    drops = (
        potential_original(start) - potential_original(middle),
        potential_original(middle) - potential_original(end),
    )
    assert drops == (0, 29)
    assert raw_drop(before, after) == 15
    assert correction_drop(before, after) == 14
    assert sum(drops) - 14 * len(cuts) == 1
    return {
        "start": start,
        "middle": middle,
        "end": end,
        "flips": cuts,
        "drops": drops,
        "second_raw_drop": raw_drop(before, after),
        "second_correction_drop": correction_drop(before, after),
        "surplus": sum(drops) - 14 * len(cuts),
        "start_features": asdict(features(start)),
        "middle_features": asdict(features(middle)),
        "end_features": asdict(features(end)),
    }


def _audit_boundary_formula(
    p: tuple[int, ...],
    runs: tuple[Run, ...],
    cut_run: int,
    before: Features,
    after: Features,
    kind: str,
) -> tuple[int, str | None]:
    """Check the exact no-split formula at a boundary after at least two runs."""
    n = len(p)
    a_run = runs[0]
    x_run = runs[1]
    l_run = runs[cut_run]
    c_run = runs[cut_run + 1]
    d_run = runs[cut_run + 2] if cut_run + 2 < len(runs) else None
    a_rev = reverse_run(a_run)
    x_rev = reverse_run(x_run)
    actual = correction_drop(before, after)

    if kind == "restart":
        guarded_bottom = int(runs[-1].is_block and before.block >= 2)
        predicted = (
            hard_link(a_rev, c_run, n)
            - hard_link(l_run, c_run, n)
            + 3 * c_run.is_block * (a_run.is_block - l_run.is_block)
            + (l_run.is_block - a_run.is_block) * (17 - 5 * guarded_bottom)
        )
        assert actual == predicted, (p, cut_run, actual, predicted)
        if actual == 0:
            assert a_run.is_block == l_run.is_block
            if a_run.is_block:
                assert hard_link(a_rev, c_run, n) == hard_link(l_run, c_run, n)
            return 1, "neutral_restart"
        return 1, None

    assert kind == "productive"
    merged = merge_runs(a_rev, c_run, n)
    d_block = 0 if d_run is None else d_run.is_block
    delta_bb = (
        x_run.is_block * (1 - a_run.is_block)
        + d_block * (1 - c_run.is_block)
        - l_run.is_block * c_run.is_block
    )
    delta_h = (
        hard_link(x_rev, merged, n)
        - hard_link(a_run, x_run, n)
        - hard_link(l_run, c_run, n)
    )
    if d_run is not None:
        delta_h += hard_link(merged, d_run, n) - hard_link(c_run, d_run, n)
    bottom_singleton_absorbed = int(d_run is None and not c_run.is_block)
    delta_t = l_run.is_block - a_run.is_block + bottom_singleton_absorbed
    delta_e = after.two_end_blocks - before.two_end_blocks
    delta_u = after.no_block - before.no_block
    predicted = delta_h + 3 * delta_bb + 17 * delta_t - 5 * delta_e - 31 * delta_u
    assert actual == predicted, (p, cut_run, actual, predicted)

    label: str | None = None
    if (
        raw_drop(before, after) == 15
        and actual == 0
        and before.no_block == 0
        and after.no_block == 0
    ):
        if not a_run.is_block and c_run.is_block:
            assert not l_run.is_block and not x_run.is_block
            label = "neutral_S_into_B"
        elif a_run.is_block and not c_run.is_block and d_run is not None:
            assert l_run.is_block and not d_run.is_block
            label = "neutral_B_into_S_interior"
        else:
            assert a_run.is_block and not c_run.is_block and d_run is None
            assert not l_run.is_block
            label = "neutral_B_into_bottom_S"
    return 1, label


def audit_local(max_n: int) -> dict[str, object]:
    kind_counts: Counter[str] = Counter()
    drop_ranges: dict[str, list[int]] = defaultdict(list)
    feature_vectors: dict[str, set[tuple[int, ...]]] = defaultdict(set)
    boundary_labels: Counter[str] = Counter()
    permutations = flips = boundary_checks = opening_states = 0

    for n in range(4, max_n + 1):
        for p in itertools.permutations(range(n)):
            permutations += 1
            runs = decompose_runs(p)
            f0 = features(p)
            p0 = potential_original(p)
            assert p0 == potential_atom(p), (n, p, p0, potential_atom(p))
            assert p0 == 15 * f0.singleton + 30 * f0.block + correction(f0)

            if f0.no_block:
                opening_states += 1
                opening_move(p)

            boundary_by_cut = {
                run.hi + 1: index for index, run in enumerate(runs[:-1])
            }
            for k in range(2, n + 1):
                flips += 1
                q = flip(p, k)
                f1 = features(q)
                p1 = potential_original(q)
                kind = flip_kind(p, k)
                kind_counts[kind] += 1
                assert f1.run_count - f0.run_count == expected_run_delta(p, k), (
                    n,
                    p,
                    k,
                    f0,
                    f1,
                )
                drop = p0 - p1
                raw = raw_drop(f0, f1)
                kappa = correction_drop(f0, f1)
                assert drop == raw + kappa, (n, p, k, drop, raw, kappa)
                if kind == "full":
                    assert drop == 0, (n, p, q, p0, p1)
                if kind == "productive":
                    assert (f1.singleton - f0.singleton, f1.block - f0.block) in {
                        (-2, 1),
                        (-1, 0),
                        (0, -1),
                    }
                if kind == "split":
                    assert (f1.singleton - f0.singleton, f1.block - f0.block) in {
                        (2, -1),
                        (1, 0),
                        (0, 1),
                    }

                cut_run = boundary_by_cut.get(k)
                if cut_run is not None and cut_run >= 1 and kind in {
                    "restart",
                    "productive",
                }:
                    count, label = _audit_boundary_formula(
                        p, runs, cut_run, f0, f1, kind
                    )
                    boundary_checks += count
                    if label is not None:
                        boundary_labels[label] += 1

                drop_ranges[kind].append(drop)
                feature_vectors[kind].add(
                    (
                        f1.singleton - f0.singleton,
                        f1.block - f0.block,
                        f1.hard - f0.hard,
                        f1.ends - f0.ends,
                        f1.two_end_blocks - f0.two_end_blocks,
                        f1.no_block - f0.no_block,
                        f1.bb - f0.bb,
                        drop,
                    )
                )

    return {
        "max_n": max_n,
        "permutations": permutations,
        "flips": flips,
        "opening_states": opening_states,
        "boundary_formula_checks": boundary_checks,
        "neutral_boundary_patterns": dict(sorted(boundary_labels.items())),
        "kind_counts": dict(sorted(kind_counts.items())),
        "drop_ranges": {
            kind: {"min": min(values), "max": max(values)}
            for kind, values in sorted(drop_ranges.items())
        },
        "distinct_feature_vectors": {
            kind: len(values) for kind, values in sorted(feature_vectors.items())
        },
    }


def direct_closing_depths(
    n: int, costs: tuple[int, ...], max_depth: int | None = None
) -> dict[int, int | None]:
    """Compute direct paying depths while sharing the permutation graph."""
    states = list(itertools.permutations(range(n)))
    index = {p: i for i, p in enumerate(states)}
    transitions = [
        tuple(index[flip(p, k)] for k in range(2, n + 1)) for p in states
    ]
    base = [potential_original(p) for p in states]
    terminal = [f.singleton == 0 and f.block == 1 for f in map(features, states)]
    if max_depth is None:
        max_depth = n + 4

    result: dict[int, int | None] = {}
    for cost in costs:
        current = base[:]
        best = [10**9] * len(states)
        result[cost] = None
        for depth in range(1, max_depth + 1):
            current = [
                cost + min(current[next_state] for next_state in transitions[state])
                for state in range(len(states))
            ]
            best = [min(old, new) for old, new in zip(best, current)]
            if all(terminal[i] or best[i] <= base[i] for i in range(len(states))):
                result[cost] = depth
                break
    return result


def direct_closing_depth(n: int, cost: int, max_depth: int | None = None) -> int | None:
    return direct_closing_depths(n, (cost,), max_depth)[cost]


def write_markdown(result: dict[str, object], path: Path) -> None:
    local = result["local_audit"]
    assert isinstance(local, dict)
    witness = result["post_opening_counterexample"]
    assert isinstance(witness, dict)
    lines = [
        "# Issue #20 independent local audit",
        "",
        "Generated by `src/issue20_local_audit.py`. Finite checks are",
        "falsification evidence only, not an arbitrary-n theorem.",
        "",
        "## Checked identities",
        "",
        "```text",
        "P = 17S + 24B - H - 13 top - 13 bottom + 5E + 31U",
        "    - 2SS + 2SB + 3BB",
        "",
        "P(before)-P(after)",
        "  = 15(S_before-S_after) + 30(B_before-B_after)",
        "    + C(before)-C(after).",
        "```",
        "",
        f"* permutations: {local['permutations']:,}",
        f"* prefix flips: {local['flips']:,}",
        f"* all-singleton openings checked: {local['opening_states']:,}",
        f"* local boundary formulas checked: {local['boundary_formula_checks']:,}",
        f"* maximum n: {local['max_n']}",
        "",
        "## Direct unquotiented paying depths",
        "",
        f"* cost 14: `{json.dumps(result['direct_depths_cost14'], sort_keys=True)}`",
        f"* cost 10: `{json.dumps(result['direct_depths_cost10'], sort_keys=True)}`",
        "",
        "## Post-opening charging witness",
        "",
        f"* start: `{tuple(witness['start'])}`",
        f"* flips: `{tuple(witness['flips'])}`",
        f"* drops: `{tuple(witness['drops'])}`",
        f"* surplus: `{witness['surplus']}`",
        "",
        "`U=0` throughout. The setup restart is neutral and the following",
        "singleton-block join has raw drop 15 and correction drop 14.",
        "",
    ]
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text("\n".join(lines), encoding="utf-8")


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--local-max-n", type=int, default=8)
    parser.add_argument("--direct-max-n", type=int, default=8)
    parser.add_argument(
        "--out-json", type=Path, default=Path("data/issue20_local_audit.json")
    )
    parser.add_argument(
        "--out-md", type=Path, default=Path("data/issue20_local_audit.md")
    )
    args = parser.parse_args()

    local = audit_local(args.local_max_n)
    depths14: dict[int, int | None] = {}
    depths10: dict[int, int | None] = {}
    for n in range(4, args.direct_max_n + 1):
        depths = direct_closing_depths(n, (14, 10))
        depths14[n] = depths[14]
        depths10[n] = depths[10]

    result: dict[str, object] = {
        "local_audit": local,
        "direct_depths_cost14": depths14,
        "direct_depths_cost10": depths10,
        "post_opening_counterexample": post_opening_counterexample(),
    }
    args.out_json.parent.mkdir(parents=True, exist_ok=True)
    args.out_json.write_text(
        json.dumps(result, indent=2, sort_keys=True), encoding="utf-8"
    )
    write_markdown(result, args.out_md)
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
