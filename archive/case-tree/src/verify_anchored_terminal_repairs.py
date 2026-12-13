#!/usr/bin/env python3
"""Independently audit the two anchored terminal-repair policies.

The certificates were discovered by ``reveal_core`` but this verifier does
not import that searcher.  It reconstructs every observation, forgetting
step, and prefix reversal with the separate reveal-game implementation.

The bounded symbolic window forgets old components, so its zero-cost scan has
abstract cycles.  Reaching the retained target-cycle anchor proves that the
target-component walk wrapped around.  It does *not* prove that the physical
runs represented by that walk are contiguous in the stack.  In particular,
the raw states ``8-8c-a:s4989`` and ``8-8c-n:s4976`` still contain three
visible singleton runs separated by opaque gaps.  Observation changes no
physical adjacency, so redirecting either outcome to a one-run sink is
unsound.

Instead of terminalizing that observation, the verifier appends a concrete
one-, two-, or three-flip physical word which contracts a known target bond,
preserves every opaque gap as an interval, and then root-resets.  The separate
typed ``9-1c-p`` route is deliberately outside this finite bundle.
"""

from __future__ import annotations

import argparse
import csv
import gzip
import hashlib
import json
import subprocess
import sys
from collections import defaultdict, deque
from dataclasses import dataclass
from functools import lru_cache
from pathlib import Path
from typing import Iterable, TextIO

sys.path.insert(0, str(Path(__file__).resolve().parent))

from cyclic_cases import Case, edge, graph_components, token_ids, validate
from verify_published_certificate import parse_certificate, read_certificate
from verify_reveal_game import derive_flip


ARCHIVE_SHA256 = "2803b31bab51d5748047374bd5944cf6848d9b0f3246da1add2385573c81b982"
SINGLETON = 1799
BLOCK = 2395
FLIP_COST = 1100
SCALE = 64
TOKEN_CAP = 3
ALLOWANCE = 2 * FLIP_COST * SCALE
POLICY_CREDIT_CAP = ALLOWANCE + 607 * SCALE
ANCHORED_SCAN_PROOF_SHA256 = (
    "0603a5583ab61164f8409a87c321ab2987fd89a24bfe9e016dfe46ca4d6b2caf"
)


@dataclass(frozen=True, slots=True)
class MarkedCase:
    base: Case
    cursor: int = -1
    anchor: int = -1
    phase: int = 0


@dataclass(frozen=True, slots=True)
class PolicySpec:
    leaf: str
    filename: str
    archive_flips: int
    content_sha256: str


POLICIES = (
    PolicySpec(
        "8-8c-a",
        "anchored_terminal_8_8c_a_closed.tsv.gz",
        6,
        "50ce394d9ef72281c373d846e24eb882cafad8d2d664624a7b0e377330289563",
    ),
    PolicySpec(
        "8-8c-n",
        "anchored_terminal_8_8c_n_closed.tsv.gz",
        6,
        "639b3e4570ffcc3c1ce933df175dfa7371deb3a7674cbcc668abd5e521818319",
    ),
)
ANCHOR_CLOSE_WITNESS_SHA256 = {
    "8-8c-a": "371c4e58868f80a7c6c1f7220922dbe2bcedfa4ac839ee9a306fcd3257aa8f29",
    "8-8c-n": "f848eaa0b077b01528b406ca8a7afcc2232023521c862748f0a8bdeb3216a934",
}


@dataclass(frozen=True, slots=True)
class PhysicalClosureState:
    """Physical component order plus known, not necessarily committed, bonds."""

    tokens: tuple[tuple[int, int] | None, ...]
    edges: frozenset[tuple[int, int]]


def _opposite_port(token: tuple[int, int], entry: int) -> int:
    left, right = token
    if left == right == entry:
        return entry
    if left == entry:
        return right
    if right == entry:
        return left
    raise AssertionError("anchor entry port is absent from its physical run")


def _closure_potential(tokens: Iterable[tuple[int, int] | None]) -> int:
    return sum(
        SINGLETON if left == right else BLOCK
        for token in tokens
        if token is not None
        for left, right in (token,)
    )


def _closure_components(tokens: Iterable[tuple[int, int] | None]) -> int:
    return sum(token is not None for token in tokens)


def _physical_closure_flip(
    state: PhysicalClosureState,
    cut: int,
) -> tuple[PhysicalClosureState, int]:
    """Replay one physical prefix flip at a complete object boundary.

    Gaps are reversed as whole opaque physical intervals. Only the cut
    boundary changes its undirected adjacency, so at most one known target
    bond contracts.
    """
    if not 1 <= cut <= len(state.tokens):
        raise AssertionError("physical continuation cut is outside the stack")
    prefix = tuple(
        None if token is None else (token[1], token[0])
        for token in reversed(state.tokens[:cut])
    )
    following = prefix + state.tokens[cut:]
    remaining = set(state.edges)
    contractions = 0
    if (
        cut < len(following)
        and following[cut - 1] is not None
        and following[cut] is not None
    ):
        upper = following[cut - 1]
        lower = following[cut]
        assert upper is not None and lower is not None
        joining = edge(upper[1], lower[0])
        if joining in remaining:
            following = (
                following[: cut - 1]
                + ((upper[0], lower[1]),)
                + following[cut + 1 :]
            )
            remaining.remove(joining)
            contractions = 1
    return PhysicalClosureState(following, frozenset(remaining)), contractions


def _discover_closure_word(
    initial: PhysicalClosureState,
    *,
    maximum_flips: int = 3,
) -> tuple[int, ...]:
    """Find a short positive witness; no negative search result is trusted."""
    pending = deque([(initial, ())])
    seen = {initial}
    while pending:
        state, word = pending.popleft()
        if len(word) == maximum_flips:
            continue
        for cut in range(1, len(state.tokens) + 1):
            following, contractions = _physical_closure_flip(state, cut)
            candidate = word + (cut,)
            if contractions:
                return candidate
            if following != state and following not in seen:
                seen.add(following)
                pending.append((following, candidate))
    raise AssertionError("anchor-close state has no three-flip contraction witness")


def _replay_closure_word(
    initial: PhysicalClosureState,
    cuts: tuple[int, ...],
) -> dict[str, object]:
    """Independently replay one retained positive contraction witness."""
    if not cuts or len(cuts) > 3:
        raise AssertionError("physical closure word must use one to three flips")
    before_components = _closure_components(initial.tokens)
    before_potential = _closure_potential(initial.tokens)
    gap_count = sum(token is None for token in initial.tokens)
    state = initial
    total_contractions = 0
    for index, cut in enumerate(cuts):
        state, contractions = _physical_closure_flip(state, cut)
        if contractions and index != len(cuts) - 1:
            raise AssertionError("closure word continued after its contraction")
        total_contractions += contractions
    after_components = _closure_components(state.tokens)
    after_potential = _closure_potential(state.tokens)
    gain = before_potential - after_potential - FLIP_COST * len(cuts)
    if total_contractions != 1 or after_components != before_components - 1:
        raise AssertionError("physical anchor-close word lacks strict descent")
    if sum(token is None for token in state.tokens) != gap_count:
        raise AssertionError("physical anchor-close word did not preserve opaque gaps")
    deficit = max(0, -gain)
    if deficit * SCALE > POLICY_CREDIT_CAP:
        raise AssertionError("physical anchor-close word exceeds policy credit")
    return {
        "cuts": list(cuts),
        "flips": len(cuts),
        "before_components": before_components,
        "after_components": after_components,
        "before_potential": before_potential,
        "after_potential": after_potential,
        "gain": gain,
        "deficit": deficit,
        "after_tokens": [
            None if token is None else list(token) for token in state.tokens
        ],
        "remaining_edges": [list(pair) for pair in sorted(state.edges)],
    }


def _anchor_close_continuation(
    source: MarkedCase,
    observed_endpoint: int,
) -> dict[str, object]:
    anchor_token = next(
        token
        for token in source.base.tokens
        if token is not None and source.anchor in token
    )
    return_endpoint = _opposite_port(anchor_token, source.anchor)
    joining = edge(observed_endpoint, return_endpoint)
    components, cycles = graph_components(source.base, joining)
    if cycles == 0:
        closure_class = "forest"
    elif cycles == 1 and len(components) == 1:
        closure_class = "spanning-cycle"
    else:
        closure_class = "proper-visible-subcycle-infeasible"
    initial = PhysicalClosureState(
        source.base.tokens,
        source.base.edges | {joining},
    )
    cuts = _discover_closure_word(initial)
    replay = _replay_closure_word(initial, cuts)
    replay.update(
        {
            "observed_endpoint": observed_endpoint,
            "anchor_return_endpoint": return_endpoint,
            "added_target_edge": list(joining),
            "closure_class": closure_class,
        }
    )
    return replay


@lru_cache(maxsize=1)
def verify_formal_scan_rank() -> dict[str, object]:
    root = Path(__file__).resolve().parents[1]
    source = root / "proof/AnchoredScan.lean"
    digest = hashlib.sha256(source.read_bytes()).hexdigest()
    if digest != ANCHORED_SCAN_PROOF_SHA256:
        raise AssertionError("formal anchored-scan proof changed without review")
    checked = subprocess.run(
        ["lean", str(source)],
        cwd=root,
        text=True,
        capture_output=True,
        check=False,
    )
    if checked.returncode != 0:
        raise AssertionError(
            "Lean rejected the anchored-scan rank proof:\n"
            + checked.stdout
            + checked.stderr
        )
    version = subprocess.run(
        ["lean", "--version"],
        cwd=root,
        text=True,
        capture_output=True,
        check=True,
    ).stdout.strip()
    return {
        "status": "verified",
        "source": "proof/AnchoredScan.lean",
        "sha256": digest,
        "toolchain": version,
        "theorems": [
            "scan_prefix_nodup",
            "anchor_not_revisited_before_wrap",
            "unvisited_rank_strict",
        ],
    }


def marked_key(case: MarkedCase) -> tuple:
    return (
        case.base.tokens,
        tuple(sorted(case.base.edges)),
        case.base.cycle,
        case.cursor,
        case.anchor,
        case.phase,
    )


def parse_tokens(text: str) -> tuple[tuple[int, int] | None, ...]:
    if not text:
        return ()
    return tuple(
        None if item == "g" else tuple(map(int, item.split(",")))
        for item in text.split(";")
    )


def parse_edges(text: str) -> frozenset[tuple[int, int]]:
    if not text:
        return frozenset()
    return frozenset(edge(*map(int, item.split("-"))) for item in text.split(","))


def parse_marker(text: str) -> tuple[bool, int, int]:
    fields = text.split(",") if text else []
    cycle = "cycle" in fields
    cursor = anchor = -1
    for field in fields:
        if field.startswith("p"):
            cursor = int(field[1:])
        elif field.startswith("a"):
            anchor = int(field[1:])
        elif field and field != "cycle":
            raise AssertionError(f"unknown marker field {field}")
    if (cursor < 0) != (anchor < 0):
        raise AssertionError("cursor and anchor must be present together")
    return cycle, cursor, anchor


def canonical_marked(
    tokens: Iterable[tuple[int, int] | None],
    edges: Iterable[tuple[int, int]],
    cycle: bool,
    cursor: int = -1,
    anchor: int = -1,
    phase: int = 0,
) -> MarkedCase:
    mapping: dict[int, int] = {}
    next_id = 0
    normalized_tokens: list[tuple[int, int] | None] = []
    for token in tokens:
        if token is None:
            if cycle:
                continue
            if not normalized_tokens or normalized_tokens[-1] is None:
                continue
            normalized_tokens.append(None)
            continue
        left, right = token
        if left not in mapping:
            mapping[left] = next_id
            next_id += 1
        if right not in mapping:
            mapping[right] = next_id
            next_id += 1
        normalized_tokens.append((mapping[left], mapping[right]))
    if not normalized_tokens:
        raise AssertionError("ordinary policy state canonicalized to empty")
    normalized_edges = frozenset(
        edge(mapping[left], mapping[right]) for left, right in edges
    )
    base = Case(tuple(normalized_tokens), normalized_edges, cycle)
    validate(base)
    if cursor >= 0 and cursor not in mapping:
        raise AssertionError("cursor was discarded")
    if anchor >= 0 and anchor not in mapping:
        raise AssertionError("anchor was discarded")
    if phase not in (0, 1):
        raise AssertionError("invalid physical-flip phase")
    return MarkedCase(
        base,
        mapping[cursor] if cursor >= 0 else -1,
        mapping[anchor] if anchor >= 0 else -1,
        phase,
    )


def archive_physical_case(state: str) -> MarkedCase:
    """Translate one archive prestate without importing any search module."""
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
        if "*" in item:
            raise AssertionError("typed star token is outside the terminal bundle")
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
    return canonical_marked(tokens, declared, False)


def capacities(case: Case) -> dict[int, int]:
    room: dict[int, int] = {}
    for token in case.tokens:
        if token is None:
            continue
        left, right = token
        room[left] = 2 if left == right else 1
        room[right] = 2 if left == right else 1
    for left, right in case.edges:
        room[left] -= 1
        room[right] -= 1
    return room


def deduplicate(
    rows: Iterable[tuple[MarkedCase, int]],
) -> dict[tuple, tuple[MarkedCase, int]]:
    result: dict[tuple, tuple[MarkedCase, int]] = {}
    for child, drop in rows:
        key = marked_key(child)
        previous = result.get(key)
        if previous is None or drop < previous[1]:
            result[key] = child, drop
    return result


def derive_observation(
    source: MarkedCase, endpoint: int
) -> dict[tuple, tuple[MarkedCase, int]]:
    base = source.base
    room = capacities(base)
    if base.cycle or room.get(endpoint, 0) <= 0:
        raise AssertionError("invalid observation endpoint")
    if source.cursor >= 0:
        cursor_token = next(
            token
            for token in base.tokens
            if token is not None and source.cursor in token
        )
        if endpoint not in cursor_token:
            raise AssertionError("anchored scan observed away from the cursor token")
    anchor = source.anchor if source.anchor >= 0 else endpoint
    outcomes: list[tuple[MarkedCase, int]] = []

    for other in sorted(room):
        if (
            other == endpoint
            or room[other] <= 0
            or edge(endpoint, other) in base.edges
        ):
            continue
        joining = edge(endpoint, other)
        if (
            source.cursor >= 0
            and source.anchor >= 0
            and other == source.anchor
            and source.cursor != source.anchor
        ):
            # This is target-cycle closure, not a physical terminal stack.
            # ``verify_policy`` checks a concrete contraction continuation for
            # this branch separately and then root-resets.
            continue
        components, cycles = graph_components(base, joining)
        if cycles:
            if cycles != 1 or len(components) != 1:
                continue
            tokens = tuple(token for token in base.tokens if token is not None)
            outcomes.append(
                (
                    canonical_marked(
                        tokens,
                        base.edges | {joining},
                        True,
                        other,
                        anchor,
                        source.phase,
                    ),
                    0,
                )
            )
        else:
            outcomes.append(
                (
                    canonical_marked(
                        base.tokens,
                        base.edges | {joining},
                        False,
                        other,
                        anchor,
                        source.phase,
                    ),
                    0,
                )
            )

    ids = token_ids(base.tokens)
    fresh, other_end = max(ids) + 1, max(ids) + 2
    for gap_index, token in enumerate(base.tokens):
        if token is not None:
            continue
        for shape in ((fresh, fresh), (fresh, other_end), (other_end, fresh)):
            tokens = (
                base.tokens[:gap_index]
                + (None, shape, None)
                + base.tokens[gap_index + 1 :]
            )
            outcomes.append(
                (
                    canonical_marked(
                        tokens,
                        base.edges | {edge(endpoint, fresh)},
                        False,
                        fresh,
                        anchor,
                        source.phase,
                    ),
                    0,
                )
            )
    return deduplicate(outcomes)


def cursor_predecessors(source: MarkedCase) -> set[int]:
    if source.cursor < 0:
        return set()
    result: set[int] = set()
    for left, right in source.base.edges:
        if left == source.cursor:
            result.add(right)
        elif right == source.cursor:
            result.add(left)
    return result


def derive_forgetting(
    source: MarkedCase, index: int
) -> dict[tuple, tuple[MarkedCase, int]]:
    base = source.base
    if not 0 < index < len(base.tokens) or base.tokens[index] is None:
        raise AssertionError("forget must name a non-top tracked token")
    dropped = base.tokens[index]
    assert dropped is not None
    dropped_ids = set(dropped)
    if source.cursor in dropped_ids or source.anchor in dropped_ids:
        raise AssertionError("forget removed the scan cursor or anchor")
    if dropped_ids & cursor_predecessors(source):
        raise AssertionError("forget removed the cursor predecessor")
    tokens = list(base.tokens)
    tokens[index] = None
    edges = frozenset(
        pair for pair in base.edges if not (set(pair) & dropped_ids)
    )
    child = canonical_marked(
        tokens, edges, False, source.cursor, source.anchor, source.phase
    )
    return {marked_key(child): (child, 0)}


def derive_reversal(
    source: MarkedCase, cut: int
) -> dict[tuple, tuple[MarkedCase, int]]:
    outcomes = derive_flip(source.base, cut, SINGLETON, BLOCK, SCALE)
    if outcomes is None:
        raise AssertionError("policy selected a symbolic no-op flip")
    return deduplicate(
        (MarkedCase(child, -1, -1, 1), drop)
        for child, drop in outcomes.values()
    )


def tarjan(
    vertices: Iterable[str], edges: dict[str, set[str]]
) -> list[list[str]]:
    sys.setrecursionlimit(100_000)
    indices: dict[str, int] = {}
    low: dict[str, int] = {}
    stack: list[str] = []
    active: set[str] = set()
    components: list[list[str]] = []

    def visit(vertex: str) -> None:
        indices[vertex] = low[vertex] = len(indices)
        stack.append(vertex)
        active.add(vertex)
        for target in edges.get(vertex, ()):
            if target not in indices:
                visit(target)
                low[vertex] = min(low[vertex], low[target])
            elif target in active:
                low[vertex] = min(low[vertex], indices[target])
        if low[vertex] != indices[vertex]:
            return
        component: list[str] = []
        while True:
            item = stack.pop()
            active.remove(item)
            component.append(item)
            if item == vertex:
                break
        components.append(component)

    for vertex in vertices:
        if vertex not in indices:
            visit(vertex)
    return components


def cyclic_components(
    vertices: Iterable[str], edges: dict[str, set[str]]
) -> list[list[str]]:
    return [
        component
        for component in tarjan(vertices, edges)
        if len(component) > 1
        or component[0] in edges.get(component[0], set())
    ]


def longest_dag_path(
    vertices: Iterable[str], edges: dict[str, set[str]]
) -> int:
    """Return the maximum edge count in a DAG, rejecting any cycle."""
    vertex_set = set(vertices)
    indegree = {vertex: 0 for vertex in vertex_set}
    for source in vertex_set:
        for target in edges.get(source, ()):
            if target not in vertex_set:
                raise AssertionError("rank graph points outside the policy")
            indegree[target] += 1
    pending = deque(vertex for vertex, degree in indegree.items() if degree == 0)
    distance = {vertex: 0 for vertex in vertex_set}
    visited = 0
    while pending:
        source = pending.popleft()
        visited += 1
        for target in edges.get(source, ()):
            distance[target] = max(distance[target], distance[source] + 1)
            indegree[target] -= 1
            if indegree[target] == 0:
                pending.append(target)
    if visited != len(vertex_set):
        raise AssertionError("constant-energy nonfresh scan graph is cyclic")
    return max(distance.values(), default=0)


def open_policy(path: Path) -> TextIO:
    if path.suffix == ".gz":
        return gzip.open(path, "rt", encoding="ascii", newline="")
    return path.open("r", encoding="ascii", newline="")


def policy_content_sha256(path: Path) -> str:
    if path.suffix == ".gz":
        with gzip.open(path, "rb") as handle:
            payload = handle.read()
    else:
        payload = path.read_bytes()
    return hashlib.sha256(payload).hexdigest()


def verify_policy(path: Path, root: MarkedCase, leaf: str) -> dict[str, object]:
    with open_policy(path) as handle:
        reader = csv.DictReader(handle, delimiter="\t")
        expected_header = [
            "state",
            "tokens",
            "edges",
            "marker",
            "phase",
            "rank",
            "credit",
            "action",
            "outcome_index",
            "target",
            "drop",
            "cost",
            "tag",
        ]
        if reader.fieldnames != expected_header:
            raise AssertionError(f"{path}: unexpected policy header")
        raw_rows = list(reader)
    if not raw_rows:
        raise AssertionError(f"{path}: empty policy")

    states: dict[str, MarkedCase] = {}
    names_by_key: dict[tuple, str] = {}
    credits: dict[str, int] = {}
    action_of: dict[str, str] = {}
    outcomes_by_action: dict[tuple[str, str], list[dict[str, str]]] = defaultdict(list)
    terminals: set[str] = set()
    anchor_close_rows: list[dict[str, str]] = []
    for row in raw_rows:
        name = row["state"]
        if row["action"] == "terminal" and not row["tokens"]:
            raise AssertionError("artificial paying-stop state leaked into policy")
        cycle, cursor, anchor = parse_marker(row["marker"])
        case = canonical_marked(
            parse_tokens(row["tokens"]),
            parse_edges(row["edges"]),
            cycle,
            cursor,
            anchor,
            int(row["phase"]),
        )
        if name in states and states[name] != case:
            raise AssertionError(f"{name}: state definition varies")
        states[name] = case
        old_name = names_by_key.setdefault(marked_key(case), name)
        if old_name != name:
            raise AssertionError(f"duplicate canonical states {old_name}/{name}")
        credit = int(row["credit"])
        if not 0 <= credit <= POLICY_CREDIT_CAP:
            raise AssertionError(f"{name}: credit outside certified cap")
        if name in credits and credits[name] != credit:
            raise AssertionError(f"{name}: credit varies")
        credits[name] = credit
        if row["action"] == "terminal":
            terminals.add(name)
            continue
        previous = action_of.setdefault(name, row["action"])
        if previous != row["action"]:
            raise AssertionError(f"{name}: multiple selected actions")
        outcomes_by_action[(name, row["action"])].append(row)

    root_name = names_by_key.get(marked_key(root))
    if root_name is None:
        raise AssertionError(f"{leaf}: archive prestate is not the policy root")
    if credits[root_name] > ALLOWANCE:
        raise AssertionError(f"{leaf}: terminal escape exceeds two-flip allowance")

    all_edges: dict[str, set[str]] = defaultdict(set)
    constant_zero_edges: dict[str, set[str]] = defaultdict(set)
    constant_zero_nonfresh_edges: dict[str, set[str]] = defaultdict(set)
    fresh_observation_pairs: set[tuple[str, str]] = set()
    fresh_observation_edges = 0
    checked_actions = checked_outcomes = 0
    for name, label in action_of.items():
        source = states[name]
        kind, argument_text = label.split(":", 1)
        argument = int(argument_text)
        tracked = sum(token is not None for token in source.base.tokens)
        if tracked > TOKEN_CAP and kind != "forget":
            raise AssertionError(f"{name}: cap overflow did not force forgetting")
        if tracked <= TOKEN_CAP and kind == "forget":
            raise AssertionError(f"{name}: controller forgot below the cap")
        if kind == "observe":
            derived = derive_observation(source, argument)
            expected_cost = 0
        elif kind == "forget":
            derived = derive_forgetting(source, argument)
            expected_cost = 0
        elif kind == "flip":
            derived = derive_reversal(source, argument)
            expected_cost = FLIP_COST * SCALE
        else:
            raise AssertionError(f"{name}: unsupported action {label}")

        declared: dict[tuple, tuple[str, int]] = {}
        rows = outcomes_by_action[(name, label)]
        indices = sorted(int(row["outcome_index"]) for row in rows)
        if indices != list(range(len(rows))):
            raise AssertionError(f"{name}: outcome indices are not contiguous")
        for row in rows:
            if row["tag"] == "anchor-close":
                if kind != "observe" or int(row["cost"]) != 0 or int(row["drop"]) != 0:
                    raise AssertionError(f"{leaf}:{name}: malformed anchor-close row")
                anchor_close_rows.append(row)
                continue
            target = row["target"]
            if target not in states:
                raise AssertionError(f"{name}: unknown target {target}")
            key = marked_key(states[target])
            if key in declared:
                raise AssertionError(f"{name}: duplicate canonical outcome")
            drop, cost = int(row["drop"]), int(row["cost"])
            if cost != expected_cost:
                raise AssertionError(f"{name}: wrong action cost")
            if credits[name] + drop - cost < credits[target]:
                raise AssertionError(f"{name}->{target}: energy inequality failed")
            declared[key] = target, drop
            all_edges[name].add(target)
            if cost == 0 and credits[name] == credits[target]:
                constant_zero_edges[name].add(target)
                source_ids = len(token_ids(source.base.tokens))
                target_ids = len(token_ids(states[target].base.tokens))
                fresh_observation = kind == "observe" and target_ids > source_ids
                if fresh_observation:
                    if target_ids - source_ids not in (1, 2):
                        raise AssertionError(
                            f"{name}->{target}: malformed fresh observation"
                        )
                    fresh_observation_edges += 1
                    fresh_observation_pairs.add((name, target))
                else:
                    constant_zero_nonfresh_edges[name].add(target)
        if set(declared) != set(derived):
            raise AssertionError(f"{name} {label}: adversarial fanout is incomplete")
        for key, (_target, drop) in declared.items():
            if drop != derived[key][1]:
                raise AssertionError(f"{name} {label}: potential drop is wrong")
        checked_actions += 1
        checked_outcomes += len(rows)

    for name, case in states.items():
        terminal = (
            case.base.cycle
            and len(case.base.tokens) == 1
            and case.base.tokens[0] is not None
        )
        if (name in terminals) != terminal:
            raise AssertionError(f"{name}: physical terminal classification is wrong")
        if terminal:
            if credits[name] != 0:
                raise AssertionError(f"{name}: terminal policy sink must have zero credit")
            if name in action_of:
                raise AssertionError(f"{name}: terminal sink has an action")
        elif name not in action_of:
            raise AssertionError(f"{name}: open state lacks an action")

    reachable = {root_name}
    pending = deque([root_name])
    while pending:
        source = pending.popleft()
        for target in all_edges.get(source, ()):
            if target not in reachable:
                reachable.add(target)
                pending.append(target)
    # The compiled one-token row is only the old table's redirection target.
    # It is deliberately unreachable in the physical root-reset policy.
    missing = sorted(set(states) - terminals - reachable)
    unexpected = sorted(reachable - set(states))
    if missing or unexpected:
        raise AssertionError(
            f"{leaf}: policy reachability mismatch: missing={missing[:20]} "
            f"unexpected={unexpected[:20]}"
        )

    closure_witnesses: list[dict[str, object]] = []
    seen_closure_sources: set[str] = set()
    for row in anchor_close_rows:
        name = row["state"]
        if name in seen_closure_sources:
            raise AssertionError(f"{leaf}:{name}: duplicate anchor-close outcome")
        seen_closure_sources.add(name)
        source = states[name]
        observed_endpoint = int(row["action"].split(":", 1)[1])
        witness = _anchor_close_continuation(source, observed_endpoint)
        witness["state"] = name
        witness["opaque_gaps"] = sum(
            token is None for token in source.base.tokens
        )
        closure_witnesses.append(witness)
    if len(closure_witnesses) != 69:
        raise AssertionError(
            f"{leaf}: expected 69 unique anchor-close predecessors, "
            f"found {len(closure_witnesses)}"
        )
    three_flip_states = sorted(
        str(witness["state"])
        for witness in closure_witnesses
        if witness["flips"] == 3
    )
    expected_three_flip = {
        "8-8c-a": ["s9422", "s9428", "s9434", "s9437"],
        "8-8c-n": ["s9085", "s9091", "s9097", "s9100"],
    }
    if three_flip_states != expected_three_flip[leaf]:
        raise AssertionError(
            f"{leaf}: three-flip contraction frontier changed: {three_flip_states}"
        )
    closure_class_counts = {
        name: sum(
            witness["closure_class"] == name for witness in closure_witnesses
        )
        for name in (
            "forest",
            "spanning-cycle",
            "proper-visible-subcycle-infeasible",
        )
    }
    if closure_class_counts != {
        "forest": 56,
        "spanning-cycle": 9,
        "proper-visible-subcycle-infeasible": 4,
    }:
        raise AssertionError(
            f"{leaf}: anchor-close graph classes changed: {closure_class_counts}"
        )
    witness_fields = (
        "state",
        "added_target_edge",
        "cuts",
        "flips",
        "before_components",
        "after_components",
        "before_potential",
        "after_potential",
        "gain",
        "deficit",
    )
    retained_witnesses = [
        {field: witness[field] for field in witness_fields}
        for witness in sorted(
            closure_witnesses, key=lambda witness: str(witness["state"])
        )
    ]
    witness_digest = hashlib.sha256(
        json.dumps(
            retained_witnesses,
            sort_keys=True,
            separators=(",", ":"),
        ).encode("ascii")
    ).hexdigest()
    if witness_digest != ANCHOR_CLOSE_WITNESS_SHA256[leaf]:
        raise AssertionError(f"{leaf}: retained anchor-close witnesses changed")

    scan_sccs = cyclic_components(states, constant_zero_edges)
    scan_predecessor_checks = 0
    scan_outward_slot_checks = 0
    for component in scan_sccs:
        for name in component:
            case = states[name]
            if case.anchor < 0 or case.cursor < 0:
                raise AssertionError("recurrent zero-cost scan lost its markers")
            if case.anchor == case.cursor:
                raise AssertionError("anchor return was not compiled to a close marker")
            predecessors = cursor_predecessors(case)
            if len(predecessors) != 1:
                raise AssertionError(
                    "anchored scan cursor does not retain exactly one predecessor"
                )
            scan_predecessor_checks += 1
            label = action_of[name]
            if label.startswith("observe:"):
                endpoint = int(label.split(":", 1)[1])
                cursor_token = next(
                    token
                    for token in case.base.tokens
                    if token is not None and case.cursor in token
                )
                if endpoint not in cursor_token:
                    raise AssertionError("recurrent scan observed off the cursor token")
                if capacities(case.base).get(endpoint, 0) != 1:
                    raise AssertionError(
                        "anchored scan did not use the unique outward target slot"
                    )
                scan_outward_slot_checks += 1
            elif not label.startswith("forget:"):
                raise AssertionError("recurrent zero-cost SCC has an unknown action")

    # Every abstract zero-cost cycle must use a fresh observation.  Physically
    # that edge extends the retained, nonbacktracking target-cycle walk by one
    # component.  The formal lemma proves those components cannot repeat before
    # the retained anchor is reached; the anchor outcome is tracked, not fresh.
    residual_scan_sccs = cyclic_components(
        states, constant_zero_nonfresh_edges
    )
    if residual_scan_sccs:
        raise AssertionError(
            "a constant-energy scan cycle contains no fresh observation"
        )
    residual_scan_longest_path = longest_dag_path(
        states, constant_zero_nonfresh_edges
    )
    if scan_sccs and fresh_observation_edges == 0:
        raise AssertionError("recurrent scan has no decreasing fresh edge")
    for component in scan_sccs:
        members = set(component)
        if not any(
            source in members and target in members
            for source, target in fresh_observation_pairs
        ):
            raise AssertionError("a recurrent scan component has no fresh advance")
    formal_scan_rank = verify_formal_scan_rank()

    return {
        "leaf": leaf,
        "states": len(states),
        "actions": checked_actions,
        "outcomes": checked_outcomes,
        "root_credit_micro": credits[root_name],
        "terminal_sinks": len(terminals),
        "compiled_terminal_artifacts": len(terminals),
        "physical_terminal_sinks": len(terminals & reachable),
        "anchor_close_physical_sinks": 0,
        "anchor_close_predecessors": len(closure_witnesses),
        "physical_contraction_witnesses": len(closure_witnesses),
        "maximum_continuation_flips": max(
            int(witness["flips"]) for witness in closure_witnesses
        ),
        "maximum_continuation_deficit": max(
            int(witness["deficit"]) for witness in closure_witnesses
        ),
        "strict_component_descent": all(
            int(witness["after_components"])
            == int(witness["before_components"]) - 1
            for witness in closure_witnesses
        ),
        "opaque_gaps_preserved": True,
        "root_reset_after_contraction": True,
        "requires_no_repeat_contract": True,
        "no_repeat_proved_locally": False,
        "three_flip_states": three_flip_states,
        "closure_class_counts": closure_class_counts,
        "anchor_close_witness_sha256": witness_digest,
        "anchor_close_witnesses": sorted(
            closure_witnesses, key=lambda witness: str(witness["state"])
        ),
        "scan_sccs": len(scan_sccs),
        "scan_scc_sizes": sorted(len(component) for component in scan_sccs),
        "fresh_observation_edges": fresh_observation_edges,
        "scan_predecessor_checks": scan_predecessor_checks,
        "scan_outward_slot_checks": scan_outward_slot_checks,
        "residual_scan_sccs_without_fresh": len(residual_scan_sccs),
        "residual_scan_longest_path": residual_scan_longest_path,
        "anchored_scan_rank_proved": bool(scan_sccs) and not residual_scan_sccs,
        "formal_scan_rank": formal_scan_rank,
        "termination_rank": [
            "full committed potential plus certificate credit",
            "unvisited target components in the current anchored scan",
            "finite DAG distance after fresh observations are removed",
        ],
    }


def verify(certificate: Path, policy_dir: Path) -> dict[str, object]:
    archive_bytes = read_certificate(certificate)
    if hashlib.sha256(archive_bytes).hexdigest() != ARCHIVE_SHA256:
        raise AssertionError("published archive hash changed")
    archive = {case.name: case for case in parse_certificate(archive_bytes.decode("ascii"))}
    if set(spec.leaf for spec in POLICIES) - set(archive):
        raise AssertionError("a terminal-repair leaf is missing from the archive")

    reports: list[dict[str, object]] = []
    for spec in POLICIES:
        case = archive[spec.leaf]
        if case.flips != spec.archive_flips:
            raise AssertionError(f"{spec.leaf}: archived macro length changed")
        archive_debt = (
            BLOCK * case.delta_blocks
            + SINGLETON * case.delta_singletons
            + FLIP_COST * case.flips
        )
        if spec.leaf.startswith("8-8c-") and archive_debt != 11:
            raise AssertionError(f"{spec.leaf}: expected debt 11 changed")
        root = archive_physical_case(case.states[0])
        policy_path = policy_dir / spec.filename
        digest = policy_content_sha256(policy_path)
        if digest != spec.content_sha256:
            raise AssertionError(f"{spec.leaf}: compiled policy hash changed")
        report = verify_policy(policy_path, root, spec.leaf)
        report["policy_sha256"] = digest
        report["replaces_complete_archive_macro"] = True
        report["archive_macro_flips_replaced"] = case.flips
        reports.append(report)

    maximum_credit = max(int(report["root_credit_micro"]) for report in reports)
    if maximum_credit != 96_064:
        raise AssertionError("terminal-repair root credit changed")
    terminal_deficit = (maximum_credit + SCALE - 1) // SCALE
    maximum_continuation_deficit = max(
        int(report["maximum_continuation_deficit"]) for report in reports
    )
    if maximum_continuation_deficit != 905:
        raise AssertionError("anchor-close continuation deficit changed")
    if not all(bool(report["strict_component_descent"]) for report in reports):
        raise AssertionError("anchor-close continuation lost component descent")
    return {
        "schema": "anchored-terminal-repairs-v2",
        "status": "verified-local-no-repeat-contract-open",
        "archive_sha256": ARCHIVE_SHA256,
        "weights": [SINGLETON, BLOCK, FLIP_COST],
        "scale": SCALE,
        "policies": reports,
        "maximum_one_time_terminal_deficit": terminal_deficit,
        "maximum_anchor_close_continuation_deficit": maximum_continuation_deficit,
        "terminal_canonicalization_flips": 4,
        "additive_potential_constant": terminal_deficit + 4 * FLIP_COST,
        "anchor_close_terminal_sink_used": False,
        "anchor_close_root_resets": True,
        "requires_no_repeat_contract": True,
        "no_repeat_proved_locally": False,
        "record_theorem_use_permitted": False,
    }


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument(
        "--certificate",
        type=Path,
        default=Path("data/published_18_11_certificate.txt.gz"),
    )
    parser.add_argument("--policy-dir", type=Path, default=Path("data"))
    parser.add_argument("--json-out", type=Path)
    args = parser.parse_args()
    report = verify(args.certificate, args.policy_dir)
    text = json.dumps(report, indent=2, sort_keys=True) + "\n"
    if args.json_out is not None:
        args.json_out.parent.mkdir(parents=True, exist_ok=True)
        args.json_out.write_text(text, encoding="utf-8")
    print(text, end="")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
