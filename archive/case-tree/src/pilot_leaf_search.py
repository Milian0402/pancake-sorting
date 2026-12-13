#!/usr/bin/env python3
"""Pilot for the leaf-swap route to 13/8.

The published proof = coverage argument + 2,296 standalone leaf sequences,
each "good" by pure arithmetic at their weights. Swapping failing leaves for
sequences good at (13, 18, 8) re-proves their theorem at 13/8 with the tree
untouched. This pilot measures the crack-rate: for a sample of the leaves
that fail 13/8 arithmetic, search their own string calculus (deterministic,
their applet's method, branch-and-bound on the drop bound) for replacement
sequences within a depth budget.

Shares the champion grammar with verify_published_certificate (any found
sequence is independently re-verifiable through that module's replay).
Light compute: bounded per-case, single process.
"""

from __future__ import annotations

import sys
from dataclasses import dataclass
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

from verify_published_certificate import (
    adjacent_labels,
    parse_certificate,
    read_certificate,
)

SINGLETON, BLOCK, FLIP = 13, 18, 8
MAX_DROP_PER_FLIP = max(2 * SINGLETON - BLOCK, SINGLETON, BLOCK)


@dataclass(frozen=True)
class SearchResult:
    status: str
    depth: int


def objects(state: str) -> list[str]:
    return state.replace("|", " ").split()


def is_gap(obj: str) -> bool:
    return obj == "_"


def reverse_object(obj: str) -> str:
    if is_gap(obj):
        return obj
    return obj[::-1]


def flip_at(objs: list[str], cut: int) -> list[str]:
    return [reverse_object(o) for o in reversed(objs[:cut])] + objs[cut:]


def label_ends(obj: str) -> tuple[str, str]:
    letters = [c for c in obj if c.isalpha()]
    if not letters:
        return "", ""
    left = obj[0] if obj[0].isalpha() else ""
    right = obj[-1] if obj[-1].isalpha() else ""
    return left, right


def contract(objs: list[str]) -> tuple[list[str], int, int]:
    """Greedy adjacent-label contractions; returns (objs, dS, dB) intrinsic.
    Follows the certificate's three forms: letter+letter -> block,
    letter+block edge, block+block edge."""
    ds = db = 0
    changed = True
    while changed:
        changed = False
        for i in range(len(objs) - 1):
            a, b = objs[i], objs[i + 1]
            if is_gap(a) or is_gap(b):
                continue
            _, ra = label_ends(a)
            lb, _ = label_ends(b)
            if not ra or not lb or not adjacent_labels(ra, lb):
                continue
            singleton_a = "~" not in a and len(a) == 1
            singleton_b = "~" not in b and len(b) == 1
            merged = a + "~" + b
            if singleton_a and singleton_b:
                ds -= 2
                db += 1
            elif singleton_a or singleton_b:
                ds -= 1
            else:
                db -= 1
            objs = objs[:i] + [merged] + objs[i + 2:]
            changed = True
            break
    return objs, ds, db


def search_case(initial: str, depth_cap: int, state_cap: int) -> SearchResult:
    """IDDFS with drop-bound pruning and depth-aware transpositions."""
    start = tuple(objects(initial))
    seen_limit = state_cap
    resource_limited = False

    def dfs(
        objs: tuple[str, ...],
        ds: int,
        db: int,
        flips: int,
        budget: int,
        best_depth: dict[tuple[str, ...], int],
    ) -> bool:
        nonlocal resource_limited
        if resource_limited:
            return False
        drop = SINGLETON * (-ds) + BLOCK * (-db)
        if flips > 0 and drop >= FLIP * flips:
            return True
        remaining = budget - flips
        if remaining <= 0:
            return False
        if drop + remaining * MAX_DROP_PER_FLIP < FLIP * (flips + 1):
            return False
        for cut in range(1, len(objs) + 1):
            nxt = flip_at(list(objs), cut)
            nxt, dds, ddb = contract(nxt)
            key = tuple(nxt)
            next_depth = flips + 1
            prior_depth = best_depth.get(key)
            if prior_depth is not None and prior_depth <= next_depth:
                continue
            if prior_depth is None and len(best_depth) >= seen_limit:
                resource_limited = True
                return False
            best_depth[key] = next_depth
            if dfs(
                tuple(nxt),
                ds + dds,
                db + ddb,
                flips + 1,
                budget,
                best_depth,
            ):
                return True
        return False

    if seen_limit < 1:
        return SearchResult("resource_limit", 1)
    for budget in range(1, depth_cap + 1):
        resource_limited = False
        if dfs(start, 0, 0, 0, budget, {start: 0}):
            return SearchResult("cracked", budget)
        if resource_limited:
            return SearchResult("resource_limit", budget)
    return SearchResult("holds", depth_cap)


def main() -> None:
    text = read_certificate(
        Path("data/published_18_11_certificate.txt.gz")
    ).decode()
    cases = parse_certificate(text)
    failing = []
    for case in cases:
        db, ds, flips = case.delta_blocks, case.delta_singletons, case.flips
        if SINGLETON * (-ds) + BLOCK * (-db) < FLIP * flips:
            failing.append(case)
    print(f"leaves failing 13/8 arithmetic: {len(failing)} of {len(cases)}")

    sample = failing[:: max(1, len(failing) // 8)][:8]
    cracked = 0
    for case in sample:
        result = search_case(case.states[0], depth_cap=10, state_cap=1_500_000)
        if result.status == "cracked":
            status = f"CRACKED at {result.depth} flips"
            cracked += 1
        elif result.status == "resource_limit":
            status = f"resource limit at depth {result.depth}"
        else:
            status = "holds at depth 10"
        print(
            f"  {case.name}: was {case.flips} flips "
            f"(b={case.delta_blocks}, s={case.delta_singletons}) -> {status}"
        )
    print(f"pilot crack-rate: {cracked}/{len(sample)}")


if __name__ == "__main__":
    main()
