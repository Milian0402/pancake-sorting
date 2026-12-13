#!/usr/bin/env python3
"""Verify the finite source-level replacements for the 1799/1100 target.

The native path finder is not imported.  This verifier reconstructs the 308
deficient archive prestates, replays every retained prefix-reversal word with
the separate gap-aware implementation, and independently regenerates every
branch of each retained endpoint observation.

Only positive path witnesses are used.  An unresolved or negative search row
never proves anything.  The report deliberately remains incomplete while the
two hard source leaves have no finite replacement.
"""

from __future__ import annotations

import argparse
import csv
import json
import re
from collections import Counter
from dataclasses import dataclass
from pathlib import Path
from typing import Iterable

from cyclic_cases import (
    Case,
    canonical,
    edge,
    graph_components,
    validate,
)
from verify_gap_end_certificates import (
    CaseRow,
    load_cases,
    parse_path,
    verify_path,
)
from verify_published_certificate import (
    EXPECTED_STAR_CASE,
    parse_certificate,
    read_certificate,
)

A = 1799
B = 2395
C = 1100
EXPECTED_DEFICIENT = 308
EXPECTED_OPEN = {"8-8c-a", "8-8c-n"}
EXPECTED_IMPOSSIBLE = {
    "3-1c-j-i-c-r",
    "3-1c-j-i-h-m",
    "3-1c-x-q-l",
    "9-1c-i-p-k",
}
STAR_TOKEN = re.compile(r"^~([A-Z])\*([A-Z])$")


def near_record_score(case: object) -> int:
    return (
        B * int(getattr(case, "delta_blocks"))
        + A * int(getattr(case, "delta_singletons"))
        + C * int(getattr(case, "flips"))
    )


@dataclass(frozen=True)
class PathWitness:
    case_id: str
    cuts: tuple[int, ...]
    slack: int
    contractions: int


def archive_source_case(state: str) -> Case:
    """Translate an ordinary archive prestate into the independent case model."""
    raw = state.replace("|", " ").split()
    named_ids: dict[str, int] = {}
    next_id = 0

    def identifier(name: str | None) -> int:
        nonlocal next_id
        if name is not None:
            if name not in named_ids:
                named_ids[name] = next_id
                next_id += 1
            return named_ids[name]
        result = next_id
        next_id += 1
        return result

    tokens: list[tuple[int, int] | None] = []
    endpoint_names: dict[str, int] = {}
    token_of_name: dict[str, int] = {}
    for item in raw:
        if item == "_":
            tokens.append(None)
            continue
        if STAR_TOKEN.fullmatch(item):
            raise AssertionError("typed induction leaf is not an ordinary source case")
        if "*" in item:
            raise AssertionError(f"malformed archive token {item}")
        left_name = item[0] if item[0].isupper() else None
        right_name = item[-1] if item[-1].isupper() else None
        is_block = "~" in item
        token_index = len(tokens)
        if not is_block:
            if left_name is None or left_name != right_name:
                raise AssertionError(f"malformed singleton archive token {item}")
            value = identifier(left_name)
            tokens.append((value, value))
            endpoint_names[left_name] = value
            token_of_name[left_name] = token_index
            continue
        left = identifier(left_name)
        right = identifier(right_name)
        if left == right:
            right = identifier(None)
        tokens.append((left, right))
        if left_name is not None:
            endpoint_names[left_name] = left
            token_of_name[left_name] = token_index
        if right_name is not None:
            endpoint_names[right_name] = right
            token_of_name[right_name] = token_index

    declared: set[tuple[int, int]] = set()
    for left_name in sorted(endpoint_names):
        right_name = chr(ord(left_name) + 1)
        if right_name not in endpoint_names:
            continue
        if token_of_name[left_name] == token_of_name[right_name]:
            continue
        declared.add(edge(endpoint_names[left_name], endpoint_names[right_name]))
    # Identifier assignment is already first-occurrence canonical.  Do not
    # call ``canonical`` here: two archived leaves encode a proper target
    # subcycle and are rejected below precisely because they are impossible.
    return Case(tuple(tokens), frozenset(declared), False)


def load_result_rows(path: Path) -> dict[str, dict[str, str]]:
    rows: dict[str, dict[str, str]] = {}
    with path.open(newline="") as handle:
        for line_number, row in enumerate(csv.DictReader(handle, delimiter="\t"), 2):
            case_id = row.get("id", "")
            if not case_id:
                raise AssertionError(f"{path}:{line_number}: missing id")
            if case_id in rows:
                raise AssertionError(f"{path}:{line_number}: duplicate id {case_id}")
            rows[case_id] = row
    return rows


def load_manifest(path: Path, key: str) -> dict[str, dict[str, object]]:
    value = json.loads(path.read_text(encoding="utf-8"))
    if not isinstance(value, list):
        raise AssertionError(f"{path}: manifest must be a list")
    result: dict[str, dict[str, object]] = {}
    for row in value:
        if not isinstance(row, dict) or not isinstance(row.get(key), str):
            raise AssertionError(f"{path}: malformed manifest row")
        name = str(row[key])
        if name in result:
            raise AssertionError(f"{path}: duplicate manifest key {name}")
        result[name] = row
    return result


def fingerprint(case: Case | CaseRow) -> tuple[object, object]:
    return case.tokens, case.edges


def independent_normalize(case: Case) -> Case:
    """Canonicalize without calling the observation generator's normalizer."""
    mapping: dict[int, int] = {}
    next_id = 0
    tokens: list[tuple[int, int] | None] = []
    for token in case.tokens:
        if token is None:
            if case.cycle:
                continue
            if not tokens or tokens[-1] is None:
                continue
            tokens.append(None)
            continue
        left, right = token
        if left not in mapping:
            mapping[left] = next_id
            next_id += 1
        if right not in mapping:
            mapping[right] = next_id
            next_id += 1
        tokens.append((mapping[left], mapping[right]))
    if not tokens:
        raise AssertionError("observation outcome normalized to an empty state")
    edges = frozenset(edge(mapping[left], mapping[right]) for left, right in case.edges)
    return Case(tuple(tokens), edges, case.cycle)


def independent_capacities(case: Case) -> dict[int, int]:
    capacity: dict[int, int] = {}
    for token in case.tokens:
        if token is None:
            continue
        left, right = token
        capacity[left] = 2 if left == right else 1
        capacity[right] = 2 if left == right else 1
    for left, right in case.edges:
        capacity[left] -= 1
        capacity[right] -= 1
    return capacity


def independent_graph(case: Case, extra: tuple[int, int]) -> tuple[int, int]:
    nodes = {value for token in case.tokens if token is not None for value in token}
    adjacency = {node: [] for node in nodes}
    graph_edges = list(case.edges) + [extra]
    graph_edges.extend(
        (left, right)
        for token in case.tokens
        if token is not None
        for left, right in (token,)
        if left != right
    )
    for index, (left, right) in enumerate(graph_edges):
        adjacency[left].append((right, index))
        adjacency[right].append((left, index))
    seen: set[int] = set()
    components = cycles = 0
    for start in sorted(nodes):
        if start in seen:
            continue
        components += 1
        stack = [start]
        vertices = edges_seen = 0
        component_edge_ids: set[int] = set()
        while stack:
            node = stack.pop()
            if node in seen:
                continue
            seen.add(node)
            vertices += 1
            for neighbor, edge_id in adjacency[node]:
                component_edge_ids.add(edge_id)
                if neighbor not in seen:
                    stack.append(neighbor)
        edges_seen = len(component_edge_ids)
        cycles += edges_seen - vertices + 1
    return components, cycles


def independent_free_endpoints(case: Case) -> tuple[int, ...]:
    return tuple(sorted(node for node, room in independent_capacities(case).items() if room > 0))


def independent_expand_at(case: Case, endpoint: int) -> tuple[Case, ...]:
    """Reimplement the full target-neighbor observation disjunction."""
    room = independent_capacities(case)
    if case.cycle or room.get(endpoint, 0) <= 0:
        raise AssertionError("observation endpoint is not free")
    children: dict[tuple[object, object], Case] = {}

    for other in sorted(room):
        if other == endpoint or room[other] <= 0:
            continue
        joining = edge(endpoint, other)
        if joining in case.edges:
            continue
        components, cycles = independent_graph(case, joining)
        if cycles:
            if cycles != 1 or components != 1:
                continue
            tokens = tuple(token for token in case.tokens if token is not None)
            child = independent_normalize(Case(tokens, case.edges | {joining}, True))
        else:
            child = independent_normalize(
                Case(case.tokens, case.edges | {joining}, False)
            )
        children[fingerprint(child)] = child

    ids = {value for token in case.tokens if token is not None for value in token}
    fresh = max(ids) + 1
    pair = fresh + 1
    for index, token in enumerate(case.tokens):
        if token is not None:
            continue
        for shape in ((fresh, fresh), (fresh, pair), (pair, fresh)):
            tokens = case.tokens[:index] + (None, shape, None) + case.tokens[index + 1 :]
            child = independent_normalize(
                Case(tokens, case.edges | {edge(endpoint, fresh)}, False)
            )
            children[fingerprint(child)] = child

    def order_key(child: Case) -> tuple[object, ...]:
        token_key = tuple((-1, -1) if token is None else token for token in child.tokens)
        return token_key, tuple(sorted(child.edges)), child.cycle

    return tuple(sorted(children.values(), key=order_key))


def replay_positive(
    case_id: str,
    cases: dict[str, CaseRow],
    rows: dict[str, dict[str, str]],
) -> PathWitness | None:
    row = rows.get(case_id)
    if row is None or row.get("status") != "pass":
        return None
    if case_id not in cases:
        raise AssertionError(f"positive result has no source case: {case_id}")
    cuts = parse_path(row.get("path", ""))
    if not cuts or int(row.get("depth", "0")) != len(cuts):
        raise AssertionError(f"{case_id}: malformed positive path")
    source = cases[case_id]
    replay = verify_path(
        source.tokens,
        source.edges,
        cuts,
        singleton_weight=A,
        block_weight=B,
        end_credit=0,
        flip_cost=C,
    )
    if replay.slack < 0:
        raise AssertionError(f"{case_id}: negative replay slack {replay.slack}")
    before = sum(token is not None for token in source.tokens)
    after = sum(obj[0] == "t" for obj in replay.final_objects)
    contractions = before - after
    if contractions < 1:
        raise AssertionError(f"{case_id}: replacement does not contract a component")
    return PathWitness(case_id, cuts, replay.slack, contractions)


def derive_observation_rows(
    parent: str,
    source: CaseRow,
    manifest: dict[str, object],
    cases: dict[str, CaseRow],
) -> dict[int, tuple[str, ...]]:
    probe = canonical(Case(source.tokens, source.edges, False))
    validate(probe)
    raw_endpoints = manifest.get("endpoints")
    if not isinstance(raw_endpoints, list):
        raise AssertionError(f"{parent}: endpoint manifest is not a list")
    if manifest.get("infeasible") not in (None, False):
        raise AssertionError(f"{parent}: a valid case is marked infeasible")
    entries: dict[int, tuple[str, ...]] = {}
    for item in raw_endpoints:
        if not isinstance(item, dict) or not isinstance(item.get("endpoint"), int):
            raise AssertionError(f"{parent}: malformed endpoint row")
        endpoint = int(item["endpoint"])
        if endpoint in entries:
            raise AssertionError(f"{parent}: duplicate endpoint {endpoint}")
        expected = independent_expand_at(probe, endpoint)
        names = item.get("children")
        if not isinstance(names, list) or any(not isinstance(name, str) for name in names):
            raise AssertionError(f"{parent}@{endpoint}: malformed child list")
        expected_names = [f"{parent}@{endpoint}@{index}" for index in range(len(expected))]
        if names != expected_names:
            raise AssertionError(f"{parent}@{endpoint}: child numbering is incomplete")
        expected_by_key = {fingerprint(child): child for child in expected}
        if len(expected_by_key) != len(expected):
            raise AssertionError(f"{parent}@{endpoint}: duplicate derived outcome")
        seen_keys: set[tuple[object, object]] = set()
        expected_terminal: list[int] = []
        for index, name in enumerate(names):
            if name not in cases:
                raise AssertionError(f"{parent}@{endpoint}: missing child case {name}")
            key = fingerprint(cases[name])
            child = expected_by_key.get(key)
            if child is None or key in seen_keys:
                raise AssertionError(f"{parent}@{endpoint}: child {name} does not replay")
            seen_keys.add(key)
            if child.cycle:
                expected_terminal.append(index)
        if seen_keys != set(expected_by_key):
            raise AssertionError(f"{parent}@{endpoint}: observation outcome set is incomplete")
        terminal = item.get("terminal", [])
        if terminal != expected_terminal:
            raise AssertionError(f"{parent}@{endpoint}: cycle outcome list changed")
        entries[endpoint] = tuple(names)
    if set(entries) != set(independent_free_endpoints(probe)):
        raise AssertionError(f"{parent}: observation endpoint set is incomplete")
    return entries


def structurally_impossible(case: CaseRow) -> bool:
    probe = Case(case.tokens, case.edges, False)
    components, cycles = graph_components(probe)
    return cycles > 0 and len(components) > 1


def choose_second_observation(
    parent: str,
    source: CaseRow,
    second_manifest: dict[str, dict[str, object]],
    second_cases: dict[str, CaseRow],
    second_rows: dict[str, dict[str, str]],
    budget: int = 2,
) -> tuple[int, list[PathWitness]] | None:
    """Close ``parent`` with one more observation, nesting up to ``budget``.

    Every nested level is one more zero-flip endpoint observation whose
    outcome disjunction is independently re-derived; each additional level
    consumes one unit of ``budget``, so the observation tree stays finite and
    the strict remaining-tree termination rank is preserved.
    """
    manifest = second_manifest.get(parent)
    if manifest is None or budget <= 0:
        return None
    entries = derive_observation_rows(
        parent, source, manifest, second_cases
    )
    for endpoint in sorted(entries):
        witnesses: list[PathWitness] = []
        for child in entries[endpoint]:
            witness = replay_positive(child, second_cases, second_rows)
            if witness is not None:
                witnesses.append(witness)
                continue
            nested = choose_second_observation(
                child,
                second_cases[child],
                second_manifest,
                second_cases,
                second_rows,
                budget - 1,
            )
            if nested is None:
                break
            witnesses.extend(nested[1])
        else:
            return endpoint, witnesses
    return None


def choose_first_observation(
    leaf: str,
    source: CaseRow,
    first_manifest: dict[str, dict[str, object]],
    first_cases: dict[str, CaseRow],
    first_rows: dict[str, dict[str, str]],
    second_manifest: dict[str, dict[str, object]],
    second_cases: dict[str, CaseRow],
    second_rows: dict[str, dict[str, str]],
) -> tuple[int, list[PathWitness], int] | None:
    manifest = first_manifest.get(leaf)
    if manifest is None:
        return None
    entries = derive_observation_rows(leaf, source, manifest, first_cases)
    for endpoint in sorted(entries):
        witnesses: list[PathWitness] = []
        nested_count = 0
        for child in entries[endpoint]:
            witness = replay_positive(child, first_cases, first_rows)
            if witness is not None:
                witnesses.append(witness)
                continue
            nested = choose_second_observation(
                child,
                first_cases[child],
                second_manifest,
                second_cases,
                second_rows,
            )
            if nested is None:
                break
            _nested_endpoint, nested_witnesses = nested
            nested_count += 1
            witnesses.extend(nested_witnesses)
        else:
            return endpoint, witnesses, nested_count
    return None


def verify(
    certificate: Path,
    roots_path: Path,
    fixed_path: Path,
    first_manifest_path: Path,
    first_cases_path: Path,
    first_paths_path: Path,
    second_manifest_path: Path,
    second_cases_path: Path,
    second_paths_path: Path,
) -> dict[str, object]:
    archive = parse_certificate(read_certificate(certificate).decode("ascii"))
    deficient_archive = {
        case.name: case
        for case in archive
        if case.name != EXPECTED_STAR_CASE and near_record_score(case) > 0
    }
    if len(deficient_archive) != EXPECTED_DEFICIENT:
        raise AssertionError("archive deficient census changed")
    if Counter(near_record_score(case) for case in deficient_archive.values()) != Counter(
        {11: 307, 22: 1}
    ):
        raise AssertionError("archive deficient debt census changed")

    roots = load_cases(roots_path)
    if set(roots) != set(deficient_archive):
        raise AssertionError("source root set does not equal the archive deficient set")
    for name, archived in deficient_archive.items():
        translated = archive_source_case(archived.states[0])
        if fingerprint(roots[name]) != fingerprint(translated):
            raise AssertionError(f"{name}: source root does not match archive prestate")

    fixed_rows = load_result_rows(fixed_path)
    first_manifest = load_manifest(first_manifest_path, "leaf")
    first_cases = load_cases(first_cases_path)
    first_rows = load_result_rows(first_paths_path)
    second_manifest = load_manifest(second_manifest_path, "parent")
    second_cases = load_cases(second_cases_path)
    second_rows = load_result_rows(second_paths_path)

    method_counts: Counter[str] = Counter()
    selected_witnesses: list[PathWitness] = []
    open_leaves: list[str] = []
    observation_branches = 0
    nested_observations = 0

    for leaf in sorted(roots):
        if structurally_impossible(roots[leaf]):
            # A proper target subcycle cannot embed in the single target C_n.
            # Two of these rows also happen to have search paths, but no path
            # is needed or trusted for an impossible archive branch.
            method_counts["structurally_impossible"] += 1
            continue

        fixed = replay_positive(leaf, roots, fixed_rows)
        if fixed is not None:
            method_counts["fixed"] += 1
            selected_witnesses.append(fixed)
            continue

        strategy = choose_first_observation(
            leaf,
            roots[leaf],
            first_manifest,
            first_cases,
            first_rows,
            second_manifest,
            second_cases,
            second_rows,
        )
        if strategy is None:
            open_leaves.append(leaf)
            continue
        _endpoint, witnesses, nested_count = strategy
        method = "two_observations" if nested_count else "one_observation"
        method_counts[method] += 1
        selected_witnesses.extend(witnesses)
        observation_branches += len(witnesses)
        nested_observations += nested_count

    if set(open_leaves) != EXPECTED_OPEN:
        raise AssertionError(f"unexpected open source leaves: {open_leaves}")
    if method_counts != Counter(
        {
            "fixed": 254,
            "one_observation": 46,
            "two_observations": 2,
            "structurally_impossible": 4,
        }
    ):
        raise AssertionError(f"source replacement census changed: {method_counts}")
    impossible = {
        leaf for leaf in roots if structurally_impossible(roots[leaf])
    }
    if impossible != EXPECTED_IMPOSSIBLE:
        raise AssertionError(f"unexpected structurally impossible roots: {impossible}")

    return {
        "status": "306 source cases closed; 2 hard source cases remain",
        "weights": {"singleton": A, "block": B, "flip": C},
        "archive_deficient_leaves": len(deficient_archive),
        "closed_source_leaves": len(deficient_archive) - len(open_leaves),
        "methods": dict(sorted(method_counts.items())),
        "open_source_leaves": open_leaves,
        "selected_positive_paths": len(selected_witnesses),
        "selected_observation_branches": observation_branches,
        "nested_observations": nested_observations,
        "minimum_path_slack": min(witness.slack for witness in selected_witnesses),
        "maximum_path_depth": max(len(witness.cuts) for witness in selected_witnesses),
        "minimum_component_contractions": min(
            witness.contractions for witness in selected_witnesses
        ),
        "negative_search_results_used": False,
        "record_theorem_proved": False,
    }


def main() -> int:
    root = Path(__file__).resolve().parents[1]
    parser = argparse.ArgumentParser()
    parser.add_argument(
        "--certificate", default=root / "data/published_18_11_certificate.txt.gz", type=Path
    )
    parser.add_argument("--json-out", type=Path)
    args = parser.parse_args()
    report = verify(
        args.certificate,
        root / "data/record_source_roots.tsv",
        root / "data/record_source_fixed_paths.tsv",
        root / "data/record_source_observation_manifest.json",
        root / "data/record_source_observation_cases.tsv",
        root / "data/record_source_observation_paths.tsv",
        root / "data/record_source_second_observation_manifest.json",
        root / "data/record_source_second_observation_cases.tsv",
        root / "data/record_source_second_observation_paths.tsv",
    )
    rendered = json.dumps(report, indent=2, sort_keys=True) + "\n"
    print(rendered, end="")
    if args.json_out is not None:
        args.json_out.write_text(rendered, encoding="utf-8")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
