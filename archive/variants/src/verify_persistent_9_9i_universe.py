#!/usr/bin/env python3
"""Independent verifier for the persistent 9-9i two-return certificate.

This file intentionally imports no project module.  It rebuilds the
286-mode positional image, the seven observation frontiers, all 191 children,
and the object-boundary path accounting from a second implementation.

The verifier is independent of the constructor at the software level.  Its
scope is still the symbolic persistent-object model.  Concrete realization of
that model, including arbitrary spectator mergers that alter later physical
boundaries, remains a separate theorem obligation.
"""

from __future__ import annotations

import argparse
import csv
import itertools
import json
from dataclasses import dataclass
from pathlib import Path
from typing import Iterable


Token = tuple[int, int] | None
Edge = tuple[int, int]
Obj = tuple[str, int, int]

TARGET_SINGLETON = 1799
TARGET_BLOCK = 2395
TARGET_FLIP = 1100
SCALE = 64
TWO_RETURN_DEBT_MICRO = 2 * 11 * SCALE
OBSERVATION_COST_MICRO = 8
EXPECTED_RAW_SLACK = 92
EXPECTED_BATCH_MARGIN_MICRO = 4472
OBSERVATION_POLICY = {
    18: 12,
    19: 12,
    89: 12,
    102: 9,
    116: 12,
    122: 11,
    267: 12,
}


@dataclass(frozen=True, slots=True)
class IndependentCase:
    tokens: tuple[Token, ...]
    edges: frozenset[Edge]
    cycle: bool = False


@dataclass(frozen=True, slots=True)
class PathAudit:
    delta_singletons: int
    delta_blocks: int
    flips: int
    target_slack: int
    baseline_credit: int
    exposure: int
    initial_objects: int
    final_objects: int
    reversed_gaps: int


def edge(a: int, b: int) -> Edge:
    if a == b:
        raise ValueError("self edge")
    return (a, b) if a < b else (b, a)


def token_ids(tokens: Iterable[Token]) -> set[int]:
    answer: set[int] = set()
    for token in tokens:
        if token is not None:
            answer.update(token)
    return answer


def canonical(case: IndependentCase) -> IndependentCase:
    mapping: dict[int, int] = {}
    next_id = 0
    for token in case.tokens:
        if token is None:
            continue
        for value in token:
            if value not in mapping:
                mapping[value] = next_id
                next_id += 1

    mapped_tokens: list[Token] = []
    for token in case.tokens:
        if token is None:
            if case.cycle:
                continue
            if not mapped_tokens or mapped_tokens[-1] is None:
                continue
            mapped_tokens.append(None)
        else:
            mapped_tokens.append((mapping[token[0]], mapping[token[1]]))
    if mapped_tokens and mapped_tokens[-1] is None and case.cycle:
        mapped_tokens.pop()

    mapped_edges = frozenset(edge(mapping[a], mapping[b]) for a, b in case.edges)
    answer = IndependentCase(tuple(mapped_tokens), mapped_edges, case.cycle)
    validate(answer)
    return answer


def validate(case: IndependentCase) -> None:
    if not case.tokens:
        raise ValueError("empty case")
    if case.tokens[0] is None:
        raise ValueError("leading gap")
    if case.cycle and any(token is None for token in case.tokens):
        raise ValueError("cycle has a gap")
    for left, right in zip(case.tokens, case.tokens[1:]):
        if left is None and right is None:
            raise ValueError("consecutive gaps")

    seen: set[int] = set()
    capacity: dict[int, int] = {}
    for token in case.tokens:
        if token is None:
            continue
        a, b = token
        for value in {a, b}:
            if value in seen:
                raise ValueError("node occurs in two tokens")
            seen.add(value)
        capacity[a] = capacity.get(a, 0) + 1
        capacity[b] = capacity.get(b, 0) + 1
    used: dict[int, int] = {value: 0 for value in seen}
    for a, b in case.edges:
        if a not in seen or b not in seen:
            raise ValueError("edge endpoint absent")
        used[a] += 1
        used[b] += 1
    if any(used[value] > 2 - capacity[value] for value in seen):
        raise ValueError("endpoint over capacity")


def case_key(case: IndependentCase) -> tuple:
    tokens = tuple((-1, -1) if token is None else token for token in case.tokens)
    return (int(case.cycle), tokens, tuple(sorted(case.edges)))


def component_cycle_count(case: IndependentCase) -> tuple[int, int]:
    ids = token_ids(case.tokens)
    parent = {value: value for value in ids}

    def find(value: int) -> int:
        while parent[value] != value:
            parent[value] = parent[parent[value]]
            value = parent[value]
        return value

    def union(a: int, b: int) -> None:
        ra, rb = find(a), find(b)
        if ra != rb:
            parent[rb] = ra

    graph_edges: list[Edge] = []
    for token in case.tokens:
        if token is not None and token[0] != token[1]:
            graph_edges.append(edge(token[0], token[1]))
    graph_edges.extend(case.edges)
    for a, b in graph_edges:
        union(a, b)
    components = len({find(value) for value in ids})
    cycles = len(graph_edges) - len(ids) + components
    return components, cycles


def free_endpoints(case: IndependentCase) -> tuple[int, ...]:
    capacity: dict[int, int] = {}
    used: dict[int, int] = {}
    for token in case.tokens:
        if token is None:
            continue
        a, b = token
        capacity[a] = capacity.get(a, 0) + 1
        capacity[b] = capacity.get(b, 0) + 1
    for a, b in case.edges:
        used[a] = used.get(a, 0) + 1
        used[b] = used.get(b, 0) + 1
    return tuple(sorted(value for value in capacity if used.get(value, 0) < 2 - capacity[value]))


def observe(case: IndependentCase, endpoint: int) -> tuple[IndependentCase, ...]:
    """Second implementation of a complete one-target-neighbor observation."""
    validate(case)
    if endpoint not in free_endpoints(case):
        raise ValueError(f"endpoint {endpoint} is not free")

    candidates: set[IndependentCase] = set()
    ids = token_ids(case.tokens)
    for other in free_endpoints(case):
        if other == endpoint:
            continue
        linked = IndependentCase(case.tokens, case.edges | {edge(endpoint, other)}, case.cycle)
        components, cycles = component_cycle_count(linked)
        if cycles:
            if cycles != 1 or components != 1:
                continue
            linked = IndependentCase(tuple(token for token in linked.tokens if token is not None), linked.edges, True)
        candidates.add(canonical(linked))

    fresh = max(ids) + 1
    second = fresh + 1
    for gap_index, token in enumerate(case.tokens):
        if token is not None:
            continue
        for shape in ((fresh, fresh), (fresh, second), (second, fresh)):
            tokens = (
                case.tokens[:gap_index]
                + (None, shape, None)
                + case.tokens[gap_index + 1 :]
            )
            candidates.add(
                canonical(
                    IndependentCase(tokens, case.edges | {edge(endpoint, fresh)}, case.cycle)
                )
            )
    return tuple(sorted(candidates, key=case_key))


def base_case() -> IndependentCase:
    return canonical(
        IndependentCase(
            (
                (0, 1),
                None,
                (2, 2),
                (3, 4),
                None,
                (5, 5),
                None,
                (6, 7),
                None,
            ),
            frozenset({edge(0, 4), edge(1, 2), edge(2, 5), edge(3, 7)}),
        )
    )


def fill_gaps(tokens: tuple[Token, ...], contents: dict[int, tuple[Token, ...]]) -> tuple[Token, ...]:
    answer: list[Token] = []
    gap_number = 0
    for token in tokens:
        if token is None:
            answer.extend(contents.get(gap_number, ()))
            gap_number += 1
        else:
            answer.append(token)
    return tuple(answer)


def persistent_word_images() -> tuple[tuple[tuple[str, ...], bool, int, int], ...]:
    """Derive all first-return word images from the six archived reversals.

    Each letter denotes an intact named target object and each ``gN`` an
    oriented elastic gap.  The derivation is explicit here and does not call
    the repository's mode constructor.
    """
    source = base_case()
    images: set[tuple[tuple[str, ...], bool, int, int]] = set()
    for core_position in range(4):
        for old_e_position in range(core_position + 1):
            gap_contents: dict[int, tuple[Token, ...]] = {}
            next_value = 8
            for gap_index in range(4):
                pieces: list[Token] = []
                if gap_index == old_e_position:
                    pieces.append((5, 5))
                if gap_index == core_position:
                    pieces.append((next_value, next_value + 1))
                    next_value += 2
                gap_contents[gap_index] = tuple(pieces)
            concrete = fill_gaps(source.tokens, gap_contents)
            core = max(
                token
                for token in concrete
                if token is not None and token[0] >= 8
            )
            labels: dict[Token, str] = {
                (0, 1): "bc",
                (2, 2): "d",
                (3, 4): "ia",
                (5, 5): "e",
                (6, 7): "h",
                core: "k",
            }
            word = tuple(labels[token] for token in concrete if token is not None)
            for cut in (3, 6, 5, 2, 4, 3):
                prefix = tuple(piece[::-1] for piece in reversed(word[:cut]))
                word = prefix + word[cut:]
            images.add((word, core_position == 0, old_e_position, core_position))

    for alias_gap in range(4):
        next_value = 8
        gap_contents = {}
        for gap_index in range(4):
            if gap_index == alias_gap:
                gap_contents[gap_index] = ((5, next_value),)
                next_value += 1
            else:
                gap_contents[gap_index] = ()
        concrete = fill_gaps(source.tokens, gap_contents)
        alias = next(token for token in concrete if token is not None and 5 in token and token != (5, 5))
        labels = {
            (0, 1): "bc",
            (2, 2): "d",
            (3, 4): "ia",
            (6, 7): "h",
            alias: "ek",
        }
        word = tuple(labels[token] for token in concrete if token is not None)
        for cut in (3, 5, 4, 2, 3, 2):
            prefix = tuple(piece[::-1] for piece in reversed(word[:cut]))
            word = prefix + word[cut:]
        images.add((word, alias_gap == 0, alias_gap, alias_gap))
    if len(images) != 12:
        raise AssertionError(f"first-return image count changed: {len(images)}")
    return tuple(sorted(images))


def rebuild_modes() -> tuple[IndependentCase, ...]:
    """Rebuild the exact positional image after two persistent returns."""
    source = base_case()
    results: set[IndependentCase] = set()
    for order, reverses_zero, old_e_position, core_position in persistent_word_images():
        old_e_shared = "ek" in order
        words = set(order)
        second_e = None if old_e_shared else max(8, 2 * len(order) + 8)
        fresh_h = (second_e + 1) if second_e is not None else max(8, 2 * len(order) + 8)
        fresh_i = fresh_h + 1
        edges = set(source.edges)
        if second_e is not None:
            edges.add(edge(4, second_e))
        edges.add(edge(3, fresh_i))
        edges.add(edge(fresh_h, 6))

        positions = (0, 2, 3, 4, 6)
        for second_e_position in positions:
            for fresh_h_position in positions:
                for fresh_i_position in positions:
                    placement = (second_e_position, fresh_h_position, fresh_i_position)
                    if placement != tuple(sorted(placement)):
                        continue
                    if placement.count(3) > 1:
                        continue
                    contents: dict[int, list[Token]] = {index: [] for index in range(7)}
                    if second_e is not None:
                        contents[second_e_position].append((second_e, second_e))
                    contents[fresh_h_position].append((fresh_h, fresh_h))
                    contents[fresh_i_position].append((fresh_i, fresh_i))

                    mapped: dict[str, Token] = {
                        "bc": (0, 1),
                        "d": (2, 2),
                        "ia": (3, 4),
                        "e": (5, 5),
                        "h": (6, 7),
                        "k": (8, 9),
                        "ek": (5, 8),
                        "cb": (1, 0),
                        "ai": (4, 3),
                        "kh": (9, 8),
                        "ke": (8, 5),
                    }
                    alias_endpoint = 8
                    if old_e_shared:
                        alias_word = "ek" if "ek" in words else "ke"
                        mapped[alias_word] = (5, alias_endpoint)
                        mapped[alias_word[::-1]] = (alias_endpoint, 5)
                    for gap_index in range(7):
                        if gap_index == core_position and not old_e_shared:
                            contents[gap_index].append((8, 9))
                        if gap_index == old_e_position and not old_e_shared:
                            contents[gap_index].append((5, 5))
                    if reverses_zero:
                        contents[0].reverse()
                        contents[0] = [(right, left) for left, right in contents[0]]

                    tokens: list[Token] = []
                    for gap_index in range(7):
                        tokens.extend(contents[gap_index])
                        if gap_index < len(order):
                            tokens.append(mapped[order[gap_index]])
                    remap = {alias_endpoint: 5} if old_e_shared else {}
                    final_tokens: list[Token] = []
                    for token in tokens:
                        if token is None:
                            final_tokens.append(None)
                        else:
                            final_tokens.append(
                                (remap.get(token[0], token[0]), remap.get(token[1], token[1]))
                            )
                    final_edges = frozenset(
                        edge(remap.get(a, a), remap.get(b, b))
                        for a, b in edges
                        if remap.get(a, a) != remap.get(b, b)
                    )
                    results.add(canonical(IndependentCase(tuple(final_tokens), final_edges)))
    ordered = tuple(sorted(results, key=case_key))
    if len(ordered) != 286:
        raise AssertionError(f"exact mode count changed: {len(ordered)}")
    return ordered


def parse_tokens(text: str) -> tuple[Token, ...]:
    values: list[Token] = []
    for item in text.split(";"):
        if item == "g":
            values.append(None)
        else:
            a, b = item.split(",")
            values.append((int(a), int(b)))
    return tuple(values)


def parse_edges(text: str) -> frozenset[Edge]:
    if not text:
        return frozenset()
    return frozenset(edge(*map(int, item.split(","))) for item in text.split(";"))


def load_case_rows(path: Path) -> dict[str, tuple[str, IndependentCase]]:
    rows: dict[str, tuple[str, IndependentCase]] = {}
    with path.open(newline="") as handle:
        for row in csv.DictReader(handle, delimiter="\t"):
            case_id = row["id"]
            if case_id in rows:
                raise AssertionError(f"duplicate case id {case_id}")
            case = canonical(
                IndependentCase(
                    parse_tokens(row["tokens"]),
                    parse_edges(row["edges"]),
                    row.get("cycle", "0") in {"1", "true", "True"},
                )
            )
            rows[case_id] = (row.get("parents", ""), case)
    return rows


def load_path_rows(path: Path) -> dict[str, tuple[int, tuple[int, ...]]]:
    rows: dict[str, tuple[int, tuple[int, ...]]] = {}
    with path.open(newline="") as handle:
        for row in csv.DictReader(handle, delimiter="\t"):
            case_id = row["id"]
            if case_id in rows:
                raise AssertionError(f"duplicate path id {case_id}")
            cuts = tuple(int(value) for value in row["path"].split(",") if value)
            depth = int(row["depth"])
            if not cuts or depth != len(cuts):
                raise AssertionError(f"invalid path length for {case_id}")
            rows[case_id] = (depth, cuts)
    return rows


def object_end(obj: Obj, side: int) -> int:
    kind, left, right = obj
    if kind == "g":
        raise ValueError("gap has no known endpoint")
    return left if side == 0 else right


def reverse_object(obj: Obj) -> Obj:
    kind, left, right = obj
    if kind == "s":
        return obj
    if kind == "g":
        return (kind, left, 1 - right)
    return (kind, right, left)


def make_objects(tokens: tuple[Token, ...]) -> tuple[Obj, ...]:
    answer: list[Obj] = []
    gap_id = 0
    for token in tokens:
        if token is None:
            answer.append(("g", gap_id, 0))
            gap_id += 1
        elif token[0] == token[1]:
            answer.append(("s", token[0], token[0]))
        else:
            answer.append(("b", token[0], token[1]))
    return tuple(answer)


def count_parts(state: tuple[Obj, ...]) -> tuple[int, int]:
    singletons = sum(obj[0] == "s" for obj in state)
    blocks = sum(obj[0] == "b" for obj in state)
    return singletons, blocks


def contract(state: tuple[Obj, ...], edges: frozenset[Edge]) -> tuple[Obj, ...]:
    work = list(state)
    changed = True
    while changed:
        changed = False
        for index in range(len(work) - 1):
            left, right = work[index], work[index + 1]
            if left[0] == "g" or right[0] == "g":
                continue
            if edge(object_end(left, 1), object_end(right, 0)) not in edges:
                continue
            outer_left = object_end(left, 0)
            outer_right = object_end(right, 1)
            work[index : index + 2] = [("b", outer_left, outer_right)]
            changed = True
            break
    return tuple(work)


def audit_path(case: IndependentCase, cuts: tuple[int, ...]) -> PathAudit:
    state = make_objects(case.tokens)
    initial_objects = len(state)
    initial_s, initial_b = count_parts(state)
    reversed_gap_ids: set[int] = set()
    for step, cut in enumerate(cuts, 1):
        if not 1 <= cut <= len(state):
            raise AssertionError(
                f"cut {cut} at step {step} is outside {len(state)} objects"
            )
        prefix = tuple(reverse_object(obj) for obj in reversed(state[:cut]))
        for obj in prefix:
            if obj[0] == "g" and obj[2] == 1:
                reversed_gap_ids.add(obj[1])
        state = contract(prefix + state[cut:], case.edges)
    final_s, final_b = count_parts(state)
    delta_s = final_s - initial_s
    delta_b = final_b - initial_b
    flips = len(cuts)
    slack = (
        -TARGET_SINGLETON * delta_s
        - TARGET_BLOCK * delta_b
        - TARGET_FLIP * flips
    )
    baseline_credit = -(18 * delta_s + 24 * delta_b + 11 * flips)
    exposure = -delta_s - 5 * delta_b
    if 100 * baseline_credit - exposure != slack:
        raise AssertionError("facet decomposition does not equal target slack")
    return PathAudit(
        delta_s,
        delta_b,
        flips,
        slack,
        baseline_credit,
        exposure,
        initial_objects,
        len(state),
        len(reversed_gap_ids),
    )


def verify(data_dir: Path) -> dict[str, object]:
    generated = rebuild_modes()
    mode_rows = load_case_rows(data_dir / "persistent_9_9i_two_return_modes.tsv")
    expected_ids = {f"exact-double-{index}" for index in range(286)}
    if set(mode_rows) != expected_ids:
        raise AssertionError("stored modes do not have exactly the 286 expected ids")
    for index, expected in enumerate(generated):
        parents, stored = mode_rows[f"exact-double-{index}"]
        if parents:
            raise AssertionError(f"mode exact-double-{index} unexpectedly has parents")
        if stored != expected:
            raise AssertionError(f"mode exact-double-{index} differs from regeneration")

    fixed = load_path_rows(data_dir / "persistent_9_9i_two_return_fixed_paths.tsv")
    observed_cases = load_case_rows(
        data_dir / "persistent_9_9i_two_return_observed_cases.tsv"
    )
    observed_paths = load_path_rows(
        data_dir / "persistent_9_9i_two_return_observed_paths.tsv"
    )
    expected_fixed = expected_ids - {
        f"exact-double-{index}" for index in OBSERVATION_POLICY
    }
    if set(fixed) != expected_fixed:
        raise AssertionError("fixed paths do not cover exactly the 279 fixed modes")

    expected_children: dict[str, tuple[str, IndependentCase]] = {}
    observation_counts: dict[str, int] = {}
    for index, endpoint in sorted(OBSERVATION_POLICY.items()):
        parent_id = f"exact-double-{index}@e{endpoint}"
        children = observe(generated[index], endpoint)
        observation_counts[parent_id] = len(children)
        for child_index, child in enumerate(children):
            child_id = f"{parent_id}@c{child_index}"
            expected_children[child_id] = (parent_id, child)
    if len(expected_children) != 191:
        raise AssertionError(
            f"independent observation universe changed: {len(expected_children)}"
        )
    if set(observed_cases) != set(expected_children):
        raise AssertionError("stored observation cases are incomplete or contain extras")
    if set(observed_paths) != set(expected_children):
        raise AssertionError("stored observation paths are incomplete or contain extras")
    for child_id, expected in expected_children.items():
        if observed_cases[child_id] != expected:
            raise AssertionError(f"observation child {child_id} differs from regeneration")

    fixed_audits: dict[str, PathAudit] = {}
    for case_id, (_depth, cuts) in fixed.items():
        audit = audit_path(mode_rows[case_id][1], cuts)
        if audit.target_slack * SCALE < TWO_RETURN_DEBT_MICRO:
            raise AssertionError(f"fixed path {case_id} cannot repay two returns")
        if audit.flips > 8:
            raise AssertionError(f"fixed path {case_id} exceeds eight flips")
        fixed_audits[case_id] = audit

    observed_audits: dict[str, PathAudit] = {}
    for child_id, (_depth, cuts) in observed_paths.items():
        audit = audit_path(observed_cases[child_id][1], cuts)
        if (
            audit.target_slack * SCALE
            - OBSERVATION_COST_MICRO
            < TWO_RETURN_DEBT_MICRO
        ):
            raise AssertionError(f"observed path {child_id} cannot repay two returns")
        if audit.flips > 8:
            raise AssertionError(f"observed path {child_id} exceeds eight flips")
        observed_audits[child_id] = audit

    fixed_min = min(audit.target_slack for audit in fixed_audits.values())
    observed_min = min(audit.target_slack for audit in observed_audits.values())
    raw_min = min(fixed_min, observed_min)
    if raw_min != EXPECTED_RAW_SLACK:
        raise AssertionError(f"minimum raw slack changed: {raw_min}")
    net_micro = raw_min * SCALE - TWO_RETURN_DEBT_MICRO - OBSERVATION_COST_MICRO
    if net_micro != EXPECTED_BATCH_MARGIN_MICRO:
        raise AssertionError(f"minimum batch margin changed: {net_micro}")

    summary = json.loads(
        (data_dir / "persistent_9_9i_two_return_summary.json").read_text(
            encoding="utf-8"
        )
    )
    expected_summary = {
        "weights": {
            "singleton": TARGET_SINGLETON,
            "block": TARGET_BLOCK,
            "flip": TARGET_FLIP,
        },
        "scale": SCALE,
        "two_return_debt_micro": TWO_RETURN_DEBT_MICRO,
        "observation_cost_micro": OBSERVATION_COST_MICRO,
        "modes": 286,
        "fixed_modes": 279,
        "observed_modes": 7,
        "observed_children": 191,
        "maximum_fixed_depth": max(depth for depth, _cuts in fixed.values()),
        "maximum_observed_depth": max(depth for depth, _cuts in observed_paths.values()),
        "observation_policy": {
            f"exact-double-{index}": endpoint
            for index, endpoint in sorted(OBSERVATION_POLICY.items())
        },
    }
    if summary != expected_summary:
        raise AssertionError("summary does not agree with independent reconstruction")

    all_audits = tuple(fixed_audits.values()) + tuple(observed_audits.values())
    return {
        "modes": len(generated),
        "fixed_modes": len(fixed_audits),
        "observed_modes": len(OBSERVATION_POLICY),
        "observed_children": len(observed_audits),
        "observation_counts": observation_counts,
        "minimum_fixed_slack": fixed_min,
        "minimum_observed_slack": observed_min,
        "minimum_raw_slack": raw_min,
        "batch_minimum_net_micro": net_micro,
        "maximum_path_depth": max(audit.flips for audit in all_audits),
        "minimum_baseline_credit": min(audit.baseline_credit for audit in all_audits),
        "maximum_exposure": max(audit.exposure for audit in all_audits),
        "paths_reversing_a_gap": sum(audit.reversed_gaps > 0 for audit in all_audits),
        "software_independence": {
            "imports_mode_constructor": False,
            "imports_observation_expander": False,
            "imports_gap_verifier": False,
        },
        "scope": "symbolic-persistent-object-model",
    }


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--data-dir", type=Path, default=Path("data"))
    parser.add_argument("--json-out", type=Path)
    args = parser.parse_args()
    report = verify(args.data_dir)
    if args.json_out is not None:
        args.json_out.write_text(
            json.dumps(report, indent=2, sort_keys=True) + "\n",
            encoding="utf-8",
        )
    print(
        "modes={modes} fixed={fixed_modes} observed_modes={observed_modes} "
        "observed_children={observed_children} minimum_raw_slack={minimum_raw_slack} "
        "batch_minimum_net_micro={batch_minimum_net_micro}".format(**report)
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
