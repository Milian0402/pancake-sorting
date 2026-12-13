#!/usr/bin/env python3
"""Independent verifier adapter for endpoint-anonymized reveal certificates.

The ordinary verifier remains unchanged. This module independently re-derives
anonymous-junction outcomes, translates the new ``anonymize`` action into an
internal forget opcode, and delegates closure, credit, clean-accounting, and
file-shape checks to ``verify_reveal_game``.
"""

from __future__ import annotations

import argparse
import tempfile
from pathlib import Path
from typing import Sequence

import verify_reveal_game as vg
from cyclic_cases import (
    ANON,
    Case,
    analyze,
    anonymize_endpoint,
    canonical,
    case_key,
    graph_components,
    is_singleton_token,
    parse_tokens,
    token_ids,
)
from anonymized_reveal_game import decode_endpoint_argument


def capacities(case: Case) -> dict[int, int]:
    room: dict[int, int] = {}
    for token in case.tokens:
        if token is None:
            continue
        a, b = token
        if is_singleton_token(token):
            room[a] = 2
            continue
        if a != ANON:
            room[a] = 1
        if b != ANON:
            room[b] = 1
    for a, b in case.edges:
        room[a] -= 1
        room[b] -= 1
    return room


def _has_room(endpoint: int, room: dict[int, int]) -> bool:
    return endpoint == ANON or room.get(endpoint, 0) > 0


def _edge_or_none(a: int, b: int):
    if a == ANON or b == ANON:
        return None
    return (min(a, b), max(a, b))


def merge_drop(
    left: tuple[int, int],
    right: tuple[int, int],
    singleton: int,
    block: int,
    scale: int,
) -> int:
    left_single = is_singleton_token(left)
    right_single = is_singleton_token(right)
    if left_single and right_single:
        return (2 * singleton - block) * scale
    if left_single or right_single:
        return singleton * scale
    return block * scale


def merged_closure(merged_tokens: list, edges: frozenset):
    compact = tuple(token for token in merged_tokens if token is not None)
    probe = Case(compact, edges, False)
    try:
        token_of, capacity, used, _ = analyze(probe)
    except ValueError:
        return False
    if any(used[node] > capacity[node] for node in token_of):
        return False
    components, cycles = graph_components(probe)
    if cycles == 0:
        return None
    if (
        cycles == 1
        and len(components) == 1
        and not any(ANON in token for token in compact)
    ):
        return True
    return False


def derive_flip(
    case: Case, cut: int, singleton: int, block: int, scale: int
):
    """Flat, independent enumeration of anonymous flip outcomes."""
    objects = list(case.tokens)
    top = objects[0]
    prefix = [
        None if obj is None else (obj[1], obj[0])
        for obj in reversed(objects[:cut])
    ]
    suffix = objects[cut:]
    if prefix + suffix == objects and not any(
        item is not None and ANON in item for item in objects[:cut]
    ):
        return None

    down_face = top[0]
    room = capacities(case)
    used = token_ids(case.tokens)
    fresh_base = max(used, default=-1) + 1

    junction_events: list[tuple[str, list, frozenset, int]] = []
    landing = prefix[-1]
    body = prefix[:-1]

    def token_meet(target, rest: list, forced_tag: str) -> None:
        meet = target[0]
        key = _edge_or_none(down_face, meet)
        merged = (landing[0], target[1])
        merged_tokens = body + [merged] + rest
        merge_delta = merge_drop(landing, target, singleton, block, scale)
        if key is not None and key in case.edges:
            junction_events.append(
                (forced_tag, merged_tokens, case.edges - {key}, merge_delta)
            )
            return
        if not (_has_room(down_face, room) and _has_room(meet, room)):
            return
        if key is None:
            closure = merged_closure(merged_tokens, case.edges)
            if closure is True:
                junction_events.append(
                    ("close", merged_tokens, case.edges, merge_delta)
                )
            elif closure is None:
                junction_events.append(
                    (forced_tag, merged_tokens, case.edges, merge_delta)
                )
            return
        components, cycles = graph_components(case, key)
        if cycles == 0:
            junction_events.append(
                (forced_tag, merged_tokens, case.edges, merge_delta)
            )
        elif (
            cycles == 1
            and len(components) == 1
            and not any(
                token is not None and ANON in token for token in case.tokens
            )
        ):
            junction_events.append(
                ("close", merged_tokens, case.edges, merge_delta)
            )

    if not suffix:
        junction_events.append(("none", body + [landing], case.edges, 0))
    elif suffix[0] is None:
        junction_events.append(
            ("noext", body + [landing] + suffix, case.edges, 0)
        )
        if _has_room(down_face, room):
            single = (fresh_base, fresh_base)
            junction_events.append(
                (
                    "extS",
                    body + [(landing[0], single[1])] + suffix,
                    case.edges,
                    merge_drop(landing, single, singleton, block, scale),
                )
            )
            pair = (fresh_base, fresh_base + 1)
            junction_events.append(
                (
                    "extB",
                    body + [(landing[0], pair[1])] + suffix,
                    case.edges,
                    merge_drop(landing, pair, singleton, block, scale),
                )
            )
        if len(suffix) >= 2:
            if suffix[1] is None:
                raise AssertionError("adjacent gaps cannot occur")
            token_meet(suffix[1], list(suffix[2:]), "through")
    else:
        below = suffix[0]
        key = _edge_or_none(down_face, below[0])
        if key is None or key not in case.edges:
            junction_events.append(
                ("nomerge", body + [landing] + suffix, case.edges, 0)
            )
        token_meet(below, list(suffix[1:]), "merge")

    derived: dict[tuple, tuple[Case, int]] = {}

    def register(
        raw_tokens: list, edges: frozenset, drop: int, closed: bool
    ) -> None:
        if closed:
            kept = tuple(token for token in raw_tokens if token is not None)
            result = canonical(Case(kept, edges, True))
        else:
            keep = set(token_ids(raw_tokens))
            trimmed = frozenset(
                pair
                for pair in edges
                if pair[0] in keep and pair[1] in keep
            )
            result = canonical(Case(tuple(raw_tokens), trimmed, False))
        key = case_key(result)
        existing = derived.get(key)
        if existing is None or drop < existing[1]:
            derived[key] = (result, drop)

    for kind, tokens, edges, drop in junction_events:
        closed = kind == "close" or case.cycle
        if not tokens:
            raise AssertionError("flip produced an empty object list")
        if tokens[0] is not None or closed:
            register(tokens, edges, drop, closed)
            continue
        rest = list(tokens[1:])
        if not rest or rest[0] is None:
            raise AssertionError("adjacent leading gaps cannot occur")
        register(rest, edges, drop, False)
        reveal_base = max(
            fresh_base + 2, max(token_ids(tokens), default=-1) + 1
        )
        register(
            [(reveal_base, reveal_base), None] + rest,
            edges,
            drop,
            False,
        )
        register(
            [(reveal_base, reveal_base + 1), None] + rest,
            edges,
            drop,
            False,
        )

    return derived


def derive_forget(case: Case, index: int):
    if index >= 0:
        tokens = list(case.tokens)
        dropped = tokens[index]
        if index <= 0 or dropped is None:
            raise AssertionError("forget must name a non-top token")
        tokens[index] = None
        gone = {endpoint for endpoint in dropped if endpoint != ANON}
        edges = frozenset(
            pair
            for pair in case.edges
            if pair[0] not in gone and pair[1] not in gone
        )
        child = canonical(Case(tuple(tokens), edges, False))
        return {case_key(child): (child, 0)}
    argument = -index - 1
    token_index, side = decode_endpoint_argument(argument)
    child = anonymize_endpoint(case, token_index, side)
    return {case_key(child): (child, 0)}


def _translate_certificate(source: Path, target: Path) -> None:
    with source.open() as handle, target.open("w") as out:
        header = handle.readline().rstrip("\n").split("\t")
        out.write("\t".join(header) + "\n")
        action_index = header.index("action")
        for line in handle:
            columns = line.rstrip("\n").split("\t")
            action = columns[action_index]
            if action.startswith("anonymize:"):
                argument = int(action.split(":", 1)[1])
                columns[action_index] = f"forget:{-argument - 1}"
            out.write("\t".join(columns) + "\n")


def verify(
    path: Path,
    singleton: int,
    block: int,
    flip_cost: int,
    scale: int,
    credit_cap: int,
    *,
    clean: bool = False,
    required_roots: Sequence[Case] | None = None,
) -> dict:
    replacements = {
        "parse_tokens": parse_tokens,
        "capacities": capacities,
        "merge_drop": merge_drop,
        "derive_flip": derive_flip,
        "derive_forget": derive_forget,
    }
    originals = {name: getattr(vg, name) for name in replacements}
    original_roots = vg.roots
    try:
        for name, replacement in replacements.items():
            setattr(vg, name, replacement)
        if required_roots is not None:
            canonical_roots = tuple(canonical(root) for root in required_roots)
            vg.roots = lambda: canonical_roots
        with tempfile.TemporaryDirectory() as directory:
            translated = Path(directory) / "certificate.tsv"
            _translate_certificate(path, translated)
            report = vg.verify(
                translated,
                singleton,
                block,
                flip_cost,
                scale,
                credit_cap,
                clean,
            )
    finally:
        for name, original in originals.items():
            setattr(vg, name, original)
        vg.roots = original_roots
    report["endpoint_anonymization_verified"] = True
    report["clean_accounting_verified"] = clean
    report["custom_roots_verified"] = required_roots is not None
    return report


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("certificate", type=Path)
    parser.add_argument("--singleton", type=int, required=True)
    parser.add_argument("--block", type=int, required=True)
    parser.add_argument("--flip-cost", type=int, required=True)
    parser.add_argument("--scale", type=int, default=64)
    parser.add_argument("--credit-cap", type=int, default=1_000_000)
    parser.add_argument("--clean", action="store_true")
    args = parser.parse_args()
    report = verify(
        args.certificate,
        args.singleton,
        args.block,
        args.flip_cost,
        args.scale,
        args.credit_cap,
        clean=args.clean,
    )
    import json

    print(json.dumps(report, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())