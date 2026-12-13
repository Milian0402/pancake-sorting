#!/usr/bin/env python3
"""Independent verifier for the persistent 9-9i two-return certificate.

This checker intentionally imports no repository proof generator, canonical
case implementation, observation expander, or path replayer. It derives the
286-mode two-return image, the 191 observation outcomes, the symbolic flip
semantics, and the score accounting from a second standard-library-only model.
"""

from __future__ import annotations

import argparse
import csv
import hashlib
import itertools
import json
from dataclasses import dataclass
from pathlib import Path
from typing import Iterable, Optional, Sequence

Token = Optional[tuple[int, int]]
Edge = tuple[int, int]
GapState = Optional[tuple[int, int]]

MAX_NODE = 32
MAX_TOKENS = 32
SINGLETON_WEIGHT = 1799
BLOCK_WEIGHT = 2395
FLIP_COST = 1100
SCALE = 64
ONE_RETURN_DEBT_MICRO = 704
TWO_RETURN_DEBT_MICRO = 1408
OBSERVATION_COST_MICRO = 8
EXPECTED_RAW_SLACK = 92
EXPECTED_NET_MARGIN_MICRO = 4472
EXPECTED_POLICY = {
    18: 12,
    19: 12,
    89: 12,
    102: 9,
    116: 12,
    122: 11,
    267: 12,
}
GAP_STATES: tuple[GapState, ...] = (
    None,
    (0, 0),
    (0, 1),
    (1, 0),
    (1, 1),
)


@dataclass(frozen=True, slots=True)
class Case:
    tokens: tuple[Token, ...]
    edges: frozenset[Edge]
    cycle: bool = False


@dataclass(frozen=True, slots=True)
class Part:
    kind: str
    left: int
    right: int
    minimum_length: int
    support: frozenset[int]


@dataclass(frozen=True, slots=True)
class WordCheck:
    slack: int
    minimum_physical_cut: int
    relevant_gaps: int


def normalized_edge(left: int, right: int) -> Edge:
    if left == right:
        raise ValueError("target edges cannot be loops")
    return (left, right) if left < right else (right, left)


def token_nodes(tokens: Sequence[Token]) -> tuple[int, ...]:
    nodes: list[int] = []
    for token in tokens:
        if token is None:
            continue
        left, right = token
        nodes.append(left)
        if right != left:
            nodes.append(right)
    return tuple(nodes)


def graph_data(
    case: Case,
) -> tuple[dict[int, int], dict[int, int], dict[int, int], tuple[Edge, ...]]:
    token_of: dict[int, int] = {}
    capacity: dict[int, int] = {}
    internals: list[Edge] = []
    for index, token in enumerate(case.tokens):
        if token is None:
            continue
        left, right = token
        if left == right:
            if left in token_of:
                raise ValueError("endpoint occurs in multiple tokens")
            token_of[left] = index
            capacity[left] = 2
        else:
            for endpoint in (left, right):
                if endpoint in token_of:
                    raise ValueError("endpoint occurs in multiple tokens")
                token_of[endpoint] = index
                capacity[endpoint] = 1
            internals.append(normalized_edge(left, right))
    used = {node: 0 for node in token_of}
    for left, right in case.edges:
        if left not in used or right not in used:
            raise ValueError("edge references an unknown endpoint")
        used[left] += 1
        used[right] += 1
    return token_of, capacity, used, tuple(internals)


def graph_components(case: Case, extra: Edge | None = None) -> tuple[int, int]:
    token_of, _capacity, _used, internals = graph_data(case)
    adjacency: dict[int, list[int]] = {node: [] for node in token_of}
    graph_edges = list(internals) + list(case.edges)
    if extra is not None:
        graph_edges.append(extra)
    for left, right in graph_edges:
        adjacency[left].append(right)
        adjacency[right].append(left)

    seen: set[int] = set()
    components = 0
    cycles = 0
    for start in sorted(adjacency):
        if start in seen:
            continue
        components += 1
        stack = [start]
        vertices = 0
        degree_sum = 0
        while stack:
            node = stack.pop()
            if node in seen:
                continue
            seen.add(node)
            vertices += 1
            degree_sum += len(adjacency[node])
            stack.extend(
                neighbor for neighbor in adjacency[node] if neighbor not in seen
            )
        cycles += degree_sum // 2 - vertices + 1
    return components, cycles


def validate(case: Case) -> None:
    if not case.tokens or case.tokens[0] is None:
        raise ValueError("case is not top anchored")
    if len(case.tokens) > MAX_TOKENS:
        raise ValueError("too many symbolic objects")
    if any(
        left is None and right is None
        for left, right in zip(case.tokens, case.tokens[1:])
    ):
        raise ValueError("adjacent gaps are redundant")
    nodes = token_nodes(case.tokens)
    if len(nodes) != len(set(nodes)):
        raise ValueError("endpoint occurs more than once")
    if any(node < 0 or node >= MAX_NODE for node in nodes):
        raise ValueError("endpoint outside the independent verifier limit")
    token_of, capacity, used, _internals = graph_data(case)
    if any(used[node] > capacity[node] for node in token_of):
        raise ValueError("target degree exceeded")
    components, cycles = graph_components(case)
    if case.cycle:
        if (
            any(token is None for token in case.tokens)
            or components != 1
            or cycles != 1
        ):
            raise ValueError("invalid spanning-cycle marker")
    elif cycles:
        raise ValueError("nonterminal target graph is cyclic")


def canonical(case: Case) -> Case:
    mapping: dict[int, int] = {}
    next_node = 0
    tokens: list[Token] = []
    for token in case.tokens:
        if token is None:
            if not tokens or tokens[-1] is None:
                continue
            tokens.append(None)
            continue
        left, right = token
        if left not in mapping:
            mapping[left] = next_node
            next_node += 1
        if right not in mapping:
            mapping[right] = next_node
            next_node += 1
        tokens.append((mapping[left], mapping[right]))
    if case.cycle:
        tokens = [token for token in tokens if token is not None]
    edges = frozenset(
        normalized_edge(mapping[left], mapping[right]) for left, right in case.edges
    )
    result = Case(tuple(tokens), edges, case.cycle)
    validate(result)
    return result


def case_key(case: Case) -> tuple[object, ...]:
    token_key = tuple(
        (-1, -1) if token is None else token for token in case.tokens
    )
    return token_key, tuple(sorted(case.edges)), case.cycle


def hidden_source() -> Case:
    return canonical(
        Case(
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
            frozenset({(0, 4), (1, 2), (2, 5), (3, 7)}),
        )
    )


def place_in_source(
    contents: Sequence[Sequence[tuple[int, int]]],
) -> tuple[Token, ...]:
    base = hidden_source()
    named = (
        base.tokens[0],
        base.tokens[2],
        base.tokens[3],
        base.tokens[5],
        base.tokens[7],
    )
    tokens: list[Token] = [named[0]]
    following = ((named[1], named[2]), (named[3],), (named[4],), ())
    for gap_index, suffix in enumerate(following):
        tokens.append(None)
        for token in contents[gap_index]:
            tokens.extend((token, None))
        tokens.extend(suffix)
    return tuple(tokens)


def first_return_histories() -> tuple[tuple[str, int, int | None], ...]:
    histories: list[tuple[str, int, int | None]] = []
    for core_gap in range(4):
        for old_e_gap in range(core_gap + 1):
            histories.append(
                (f"core-g{core_gap}-oldE-g{old_e_gap}", core_gap, old_e_gap)
            )
        if core_gap >= 2:
            histories.append((f"core-g{core_gap}-oldE-E", core_gap, None))
    return tuple(histories)


def transformed_history(
    core_gap: int, old_e_gap: int | None
) -> tuple[tuple[str, ...], bool, bool]:
    gaps: list[list[str]] = [[], [], [], []]
    shared_e = old_e_gap is None
    if not shared_e:
        gaps[old_e_gap].append("e0")
        middle_e = "e1"
    else:
        middle_e = "e"
    gaps[core_gap].append("k0")
    order = tuple(
        gaps[1]
        + [middle_e]
        + gaps[2]
        + ["k1"]
        + list(reversed(gaps[0]))
        + gaps[3]
    )
    return order, core_gap == 0, shared_e


def weak_slot_assignments(
    order: tuple[str, ...], singleton_labels: frozenset[str]
) -> Iterable[tuple[int, ...]]:
    positions = (0, 2, 3, 4, 6)

    def visit(
        index: int,
        last: int,
        used_alias: bool,
        chosen: list[int],
    ) -> Iterable[tuple[int, ...]]:
        if index == len(order):
            yield tuple(chosen)
            return
        label = order[index]
        for position in positions:
            if position < last:
                continue
            if position == 3 and (
                label not in singleton_labels or used_alias
            ):
                continue
            chosen.append(position)
            yield from visit(
                index + 1,
                position,
                used_alias or position == 3,
                chosen,
            )
            chosen.pop()

    yield from visit(0, 0, False, [])


def modes_with_sources() -> tuple[tuple[Case, tuple[str, ...]], ...]:
    base_edges = set(hidden_source().edges)
    sources: dict[Case, set[str]] = {}
    for history_name, core_gap, old_e_gap in first_return_histories():
        order, reversed_core, shared_e = transformed_history(
            core_gap, old_e_gap
        )
        if shared_e:
            words = {"e": (8, 8), "k0": (9, 10), "k1": (11, 12)}
            relation_edges = {(8, 10), (8, 12)}
            singleton_labels = frozenset({"e"})
        else:
            words = {
                "e0": (8, 8),
                "k0": (9, 10),
                "e1": (11, 11),
                "k1": (12, 13),
            }
            relation_edges = {
                (8, 9 if reversed_core else 10),
                (11, 13),
            }
            singleton_labels = frozenset({"e0", "e1"})

        for positions in weak_slot_assignments(order, singleton_labels):
            contents: list[list[tuple[int, int]]] = [[], [], [], []]
            alias: str | None = None
            for label, position in zip(order, positions):
                if position == 3:
                    alias = label
                else:
                    contents[position // 2].append(words[label])
            remap = {node: node for node in range(14)}
            if alias is not None:
                remap[words[alias][0]] = 5
            mapped_contents = tuple(
                tuple((remap[left], remap[right]) for left, right in gap)
                for gap in contents
            )
            try:
                case = canonical(
                    Case(
                        place_in_source(mapped_contents),
                        frozenset(
                            base_edges
                            | {
                                normalized_edge(remap[left], remap[right])
                                for left, right in relation_edges
                            }
                        ),
                    )
                )
            except ValueError:
                continue
            sources.setdefault(case, set()).add(history_name)

    return tuple(
        (case, tuple(sorted(sources[case])))
        for case in sorted(sources, key=case_key)
    )


def free_endpoints(case: Case) -> tuple[int, ...]:
    token_of, capacity, used, _internals = graph_data(case)
    return tuple(
        node for node in sorted(token_of) if used[node] < capacity[node]
    )


def expand_endpoint(case: Case, endpoint: int) -> tuple[Case, ...]:
    token_of, capacity, used, _internals = graph_data(case)
    if (
        case.cycle
        or endpoint not in token_of
        or used[endpoint] >= capacity[endpoint]
    ):
        raise ValueError("selected endpoint is not free")
    children: set[Case] = set()

    for other in sorted(token_of):
        if other == endpoint or used[other] >= capacity[other]:
            continue
        added = normalized_edge(endpoint, other)
        if added in case.edges:
            continue
        components, cycles = graph_components(case, added)
        if cycles:
            if cycles != 1 or components != 1:
                continue
            tokens = tuple(
                token for token in case.tokens if token is not None
            )
            children.add(
                canonical(Case(tokens, case.edges | {added}, True))
            )
        else:
            children.add(canonical(Case(case.tokens, case.edges | {added})))

    nodes = token_nodes(case.tokens)
    first_fresh = max(nodes) + 1
    second_fresh = first_fresh + 1
    if second_fresh >= MAX_NODE:
        raise ValueError("observation exceeds endpoint limit")
    for gap_index, token in enumerate(case.tokens):
        if token is not None:
            continue
        for shape in (
            (first_fresh, first_fresh),
            (first_fresh, second_fresh),
            (second_fresh, first_fresh),
        ):
            tokens = (
                case.tokens[:gap_index]
                + (None, shape, None)
                + case.tokens[gap_index + 1 :]
            )
            if len(tokens) > MAX_TOKENS:
                raise ValueError("observation exceeds object limit")
            children.add(
                canonical(
                    Case(
                        tokens,
                        case.edges
                        | {normalized_edge(endpoint, first_fresh)},
                    )
                )
            )
    return tuple(sorted(children, key=case_key))


def parse_tokens(text: str) -> tuple[Token, ...]:
    return tuple(
        None if item == "g" else tuple(map(int, item.split(",")))
        for item in text.split(";")
    )


def parse_edges(text: str) -> frozenset[Edge]:
    if not text:
        return frozenset()
    return frozenset(
        normalized_edge(*map(int, item.split("-")))
        for item in text.split(",")
    )


def load_cases(path: Path) -> dict[str, tuple[str, Case]]:
    rows: dict[str, tuple[str, Case]] = {}
    with path.open(newline="", encoding="utf-8") as handle:
        for row in csv.DictReader(handle, delimiter="\t"):
            case_id = row["id"]
            if case_id in rows:
                raise AssertionError(f"duplicate case id {case_id}")
            marker = row.get("marker", "") == "cycle"
            rows[case_id] = (
                row.get("parents", ""),
                canonical(
                    Case(
                        parse_tokens(row["tokens"]),
                        parse_edges(row["edges"]),
                        marker,
                    )
                ),
            )
    return rows


def load_paths(path: Path) -> dict[str, tuple[int, tuple[int, ...]]]:
    rows: dict[str, tuple[int, tuple[int, ...]]] = {}
    with path.open(newline="", encoding="utf-8") as handle:
        for row in csv.DictReader(handle, delimiter="\t"):
            case_id = row["id"]
            if case_id in rows:
                raise AssertionError(f"duplicate path id {case_id}")
            cuts = tuple(
                int(item) for item in row["path"].split(",") if item
            )
            depth = int(row["depth"])
            if not cuts or len(cuts) != depth:
                raise AssertionError(f"invalid path length for {case_id}")
            rows[case_id] = depth, cuts
    return rows


def initial_parts(tokens: Sequence[Token]) -> tuple[Part, ...]:
    parts: list[Part] = []
    gap_id = 0
    for object_id, token in enumerate(tokens):
        if token is None:
            parts.append(
                Part("g", gap_id, 0, 0, frozenset({object_id}))
            )
            gap_id += 1
        else:
            left, right = token
            minimum = 1 if left == right else 2
            parts.append(
                Part(
                    "t",
                    left,
                    right,
                    minimum,
                    frozenset({object_id}),
                )
            )
    return tuple(parts)


def reverse_part(part: Part) -> Part:
    if part.kind == "g":
        return Part("g", part.left, 1 - part.right, 0, part.support)
    return Part(
        "t",
        part.right,
        part.left,
        part.minimum_length,
        part.support,
    )


def advance_parts(
    state: Sequence[Part], cut: int, edges: frozenset[Edge]
) -> tuple[tuple[Part, ...], int]:
    if cut < 1 or cut > len(state):
        raise AssertionError(
            f"symbolic cut {cut} is outside {len(state)} objects"
        )
    minimum_cut = sum(part.minimum_length for part in state[:cut])
    if minimum_cut < 2:
        raise AssertionError(
            f"symbolic cut {cut} can be a trivial physical prefix "
            f"of length {minimum_cut}"
        )
    sequence = [
        reverse_part(part) for part in reversed(state[:cut])
    ] + list(state[cut:])
    collapsed: list[Part] = []
    for part in sequence:
        if (
            part.kind == "t"
            and collapsed
            and collapsed[-1].kind == "t"
        ):
            previous = collapsed[-1]
            if normalized_edge(previous.right, part.left) in edges:
                collapsed[-1] = Part(
                    "t",
                    previous.left,
                    part.right,
                    previous.minimum_length + part.minimum_length,
                    previous.support | part.support,
                )
                continue
        collapsed.append(part)
    supports = [node for part in collapsed for node in part.support]
    if len(supports) != len(set(supports)):
        raise AssertionError("symbolic replay duplicated a concrete object")
    return tuple(collapsed), minimum_cut


def tracked_potential(state: Sequence[Part]) -> int:
    value = 0
    for part in state:
        if part.kind != "t":
            continue
        is_singleton = part.left == part.right
        if is_singleton != (part.minimum_length == 1):
            raise AssertionError(
                "a merged target path was mislabeled as a singleton"
            )
        value += SINGLETON_WEIGHT if is_singleton else BLOCK_WEIGHT
    return value


def relevant_gap_ids(
    initial: Sequence[Part], final: Sequence[Part]
) -> tuple[int, ...]:
    relevant: set[int] = set()
    for state in (initial, final):
        for order in (state, tuple(reversed(state))):
            for part in order:
                if part.kind == "t":
                    break
                relevant.add(part.left)
    return tuple(sorted(relevant))


def end_block_bit(
    state: Sequence[Part],
    side: int,
    assignment: Sequence[GapState],
) -> int:
    order: Iterable[Part] = state if side == 0 else reversed(state)
    for part in order:
        if part.kind == "t":
            return int(part.minimum_length >= 2)
        gap_state = assignment[part.left]
        if gap_state is None:
            continue
        endpoint = part.right if side == 0 else 1 - part.right
        return gap_state[endpoint]
    raise AssertionError("all concrete objects cannot be empty")


def verify_word(case: Case, cuts: Sequence[int]) -> WordCheck:
    initial = initial_parts(case.tokens)
    state = initial
    minimum_physical_cut = 10**9
    for cut in cuts:
        following, minimum_cut = advance_parts(state, cut, case.edges)
        if following == state:
            raise AssertionError("certificate contains a symbolic no-op")
        minimum_physical_cut = min(minimum_physical_cut, minimum_cut)
        state = following

    base_drop = tracked_potential(initial) - tracked_potential(state)
    gap_count = sum(part.kind == "g" for part in initial)
    relevant = relevant_gap_ids(initial, state)
    assignment: list[GapState] = [None] * gap_count
    minimum_end_delta = 3
    for values in itertools.product(GAP_STATES, repeat=len(relevant)):
        for gap_id, value in zip(relevant, values):
            assignment[gap_id] = value
        before = end_block_bit(initial, 0, assignment) + end_block_bit(
            initial, 1, assignment
        )
        after = end_block_bit(state, 0, assignment) + end_block_bit(
            state, 1, assignment
        )
        minimum_end_delta = min(minimum_end_delta, after - before)
    if minimum_end_delta < -2 or minimum_end_delta > 2:
        raise AssertionError("gap endpoint census escaped its exact range")

    # The retained certificate deliberately uses zero end credit. The endpoint
    # census is still replayed to audit gap identity, orientation, and emptiness.
    slack = base_drop - FLIP_COST * len(cuts)
    return WordCheck(slack, minimum_physical_cut, len(relevant))


def normalized_digest(cases: Iterable[tuple[str, Case]]) -> str:
    digest = hashlib.sha256()
    for case_id, case in cases:
        digest.update(case_id.encode("ascii"))
        digest.update(repr(case_key(case)).encode("ascii"))
        digest.update(b"\n")
    return digest.hexdigest()


def verify(data_dir: Path) -> dict[str, object]:
    generated_rows = modes_with_sources()
    generated = tuple(case for case, _sources in generated_rows)
    if len(first_return_histories()) != 12:
        raise AssertionError("first-return history count changed")
    if len(generated) != 286 or len(set(generated)) != 286:
        raise AssertionError(
            f"independent two-return mode count is {len(generated)}"
        )
    source_edges = sum(len(sources) for _case, sources in generated_rows)
    if source_edges != 486:
        raise AssertionError(
            f"first-to-second return edge count is {source_edges}"
        )

    stored_modes = load_cases(
        data_dir / "persistent_9_9i_two_return_modes.tsv"
    )
    expected_ids = {f"exact-double-{index}" for index in range(286)}
    if set(stored_modes) != expected_ids:
        raise AssertionError("stored mode ids are incomplete")
    for index, case in enumerate(generated):
        parents, stored = stored_modes[f"exact-double-{index}"]
        if parents or stored != case:
            raise AssertionError(
                f"stored mode {index} differs from independent derivation"
            )

    fixed = load_paths(
        data_dir / "persistent_9_9i_two_return_fixed_paths.tsv"
    )
    expected_fixed = expected_ids - {
        f"exact-double-{index}" for index in EXPECTED_POLICY
    }
    if set(fixed) != expected_fixed:
        raise AssertionError(
            "fixed paths do not cover exactly the 279 unobserved modes"
        )

    expected_children: dict[str, tuple[str, Case]] = {}
    for index, endpoint in sorted(EXPECTED_POLICY.items()):
        if endpoint not in free_endpoints(generated[index]):
            raise AssertionError(
                f"policy endpoint {endpoint} is not free in mode {index}"
            )
        parent = f"exact-double-{index}@e{endpoint}"
        for child_index, child in enumerate(
            expand_endpoint(generated[index], endpoint)
        ):
            child_id = f"{parent}@c{child_index}"
            expected_children[child_id] = parent, child
    if len(expected_children) != 191:
        raise AssertionError(
            "independent observation universe has "
            f"{len(expected_children)} children"
        )

    stored_children = load_cases(
        data_dir / "persistent_9_9i_two_return_observed_cases.tsv"
    )
    observed_paths = load_paths(
        data_dir / "persistent_9_9i_two_return_observed_paths.tsv"
    )
    if set(stored_children) != set(expected_children) or set(
        observed_paths
    ) != set(expected_children):
        raise AssertionError("observation certificate is incomplete")
    for child_id, (expected_parent, expected_case) in expected_children.items():
        parent, stored_case = stored_children[child_id]
        if parent != expected_parent or stored_case != expected_case:
            raise AssertionError(f"observation child {child_id} changed")

    fixed_minimum: int | None = None
    observed_minimum: int | None = None
    minimum_physical_cut = 10**9
    for case_id, (_depth, cuts) in fixed.items():
        check = verify_word(stored_modes[case_id][1], cuts)
        if check.slack * SCALE < TWO_RETURN_DEBT_MICRO:
            raise AssertionError(
                f"fixed path {case_id} does not repay two returns"
            )
        fixed_minimum = (
            check.slack
            if fixed_minimum is None
            else min(fixed_minimum, check.slack)
        )
        minimum_physical_cut = min(
            minimum_physical_cut, check.minimum_physical_cut
        )

    for child_id, (_depth, cuts) in observed_paths.items():
        check = verify_word(stored_children[child_id][1], cuts)
        if (
            check.slack * SCALE - OBSERVATION_COST_MICRO
            < TWO_RETURN_DEBT_MICRO
        ):
            raise AssertionError(
                f"observed path {child_id} does not repay its batch"
            )
        observed_minimum = (
            check.slack
            if observed_minimum is None
            else min(observed_minimum, check.slack)
        )
        minimum_physical_cut = min(
            minimum_physical_cut, check.minimum_physical_cut
        )

    if fixed_minimum is None or observed_minimum is None:
        raise AssertionError("certificate has an empty policy class")
    raw_minimum = min(fixed_minimum, observed_minimum)
    margin = (
        raw_minimum * SCALE
        - TWO_RETURN_DEBT_MICRO
        - OBSERVATION_COST_MICRO
    )
    if (
        raw_minimum != EXPECTED_RAW_SLACK
        or margin != EXPECTED_NET_MARGIN_MICRO
    ):
        raise AssertionError(
            f"batch margin changed: raw={raw_minimum}, "
            f"net_micro={margin}"
        )
    if minimum_physical_cut < 2:
        raise AssertionError(
            "a certificate word can request a trivial concrete flip"
        )

    summary = json.loads(
        (data_dir / "persistent_9_9i_two_return_summary.json").read_text(
            encoding="utf-8"
        )
    )
    expected_summary = {
        "weights": {
            "singleton": SINGLETON_WEIGHT,
            "block": BLOCK_WEIGHT,
            "flip": FLIP_COST,
        },
        "scale": SCALE,
        "two_return_debt_micro": TWO_RETURN_DEBT_MICRO,
        "observation_cost_micro": OBSERVATION_COST_MICRO,
        "modes": 286,
        "fixed_modes": 279,
        "observed_modes": 7,
        "observed_children": 191,
        "maximum_fixed_depth": max(
            depth for depth, _cuts in fixed.values()
        ),
        "maximum_observed_depth": max(
            depth for depth, _cuts in observed_paths.values()
        ),
        "observation_policy": {
            f"exact-double-{index}": endpoint
            for index, endpoint in sorted(EXPECTED_POLICY.items())
        },
    }
    if summary != expected_summary:
        raise AssertionError(
            "committed summary differs from independently derived values"
        )

    mode_digest = normalized_digest(
        (f"exact-double-{index}", case)
        for index, case in enumerate(generated)
    )
    observation_digest = normalized_digest(
        (child_id, case)
        for child_id, (_parent, case) in sorted(expected_children.items())
    )
    return {
        "first_return_modes": 12,
        "two_return_modes": len(generated),
        "first_to_second_edges": source_edges,
        "fixed_modes": len(fixed),
        "observed_modes": len(EXPECTED_POLICY),
        "observed_children": len(expected_children),
        "minimum_raw_slack": raw_minimum,
        "minimum_batch_margin_micro": margin,
        "minimum_physical_cut": minimum_physical_cut,
        "mode_digest": mode_digest,
        "observation_digest": observation_digest,
    }


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--data-dir", type=Path, default=Path("data"))
    args = parser.parse_args()
    result = verify(args.data_dir)
    print(json.dumps(result, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
