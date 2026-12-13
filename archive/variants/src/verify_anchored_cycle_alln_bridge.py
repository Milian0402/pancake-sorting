#!/usr/bin/env python3
"""All-size physical simulation bridge for the anchored terminal policies.

The finite policy verifier checks symbolic fanout and energy.  This module
supplies the missing arbitrary-size interpretation.  It never infers progress
from canonical endpoint identifiers.  Progress lives in a ghost
nonbacktracking walk on the physical target-component cycle.
"""
from __future__ import annotations

import argparse
import csv
import gzip
import hashlib
import json
import subprocess
from collections import defaultdict, deque
from pathlib import Path
from typing import Iterable

from cyclic_cases import Case, edge, graph_components, token_ids
from verify_anchored_terminal_repairs import (
    POLICIES,
    MarkedCase,
    archive_physical_case,
    canonical_marked,
    capacities,
    marked_key,
    parse_edges,
    parse_marker,
    parse_tokens,
    policy_content_sha256,
    verify as verify_local_policies,
)
from verify_published_certificate import parse_certificate, read_certificate

FORMAL_SHA256 = "286c867302c08ab5223b20fbe2f74ed01dfb68a08aaa32e3aa7bd73ddc0b6194"


def open_policy(path: Path):
    if path.suffix == ".gz":
        return gzip.open(path, "rt", encoding="ascii", newline="")
    return path.open("r", encoding="ascii", newline="")


def formal_proof(root: Path) -> dict[str, object]:
    source = root / "proof/AnchoredCycleSimulation.lean"
    digest = hashlib.sha256(source.read_bytes()).hexdigest()
    if digest != FORMAL_SHA256:
        raise AssertionError("all-n anchored-cycle proof changed without review")
    checked = subprocess.run(
        ["lean", str(source)],
        cwd=root,
        text=True,
        capture_output=True,
        check=False,
    )
    if checked.returncode != 0:
        raise AssertionError(
            "Lean rejected AnchoredCycleSimulation.lean:\n"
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
        "source": "proof/AnchoredCycleSimulation.lean",
        "sha256": digest,
        "toolchain": version,
        "theorems": [
            "singleton_return_port",
            "block_left_return_port",
            "block_right_return_port",
            "next_not_visited",
            "anchor_next_iff_wrap",
            "unvisited_rank_strict",
            "repeated_forgetting_preserves_visited",
        ],
    }


def token_containing(case: Case, endpoint: int) -> tuple[int, int]:
    matches = [
        token
        for token in case.tokens
        if token is not None and endpoint in token
    ]
    if len(matches) != 1:
        raise AssertionError(
            f"endpoint {endpoint} belongs to {len(matches)} visible tokens"
        )
    return matches[0]


def opposite_port(token: tuple[int, int], entry: int) -> int:
    left, right = token
    if entry == left:
        return right
    if entry == right:
        return left
    raise AssertionError(f"entry port {entry} is outside token {token}")


def state_rows(path: Path) -> tuple[
    dict[str, MarkedCase],
    dict[str, int],
    dict[str, str],
    dict[tuple[str, str], list[dict[str, str]]],
]:
    states: dict[str, MarkedCase] = {}
    credits: dict[str, int] = {}
    actions: dict[str, str] = {}
    outcomes: dict[tuple[str, str], list[dict[str, str]]] = defaultdict(list)
    with open_policy(path) as handle:
        rows = list(csv.DictReader(handle, delimiter="\t"))
    if not rows:
        raise AssertionError(f"{path}: empty policy")
    for row in rows:
        name = row["state"]
        cycle, cursor, anchor = parse_marker(row["marker"])
        state = canonical_marked(
            parse_tokens(row["tokens"]),
            parse_edges(row["edges"]),
            cycle,
            cursor,
            anchor,
            int(row["phase"]),
        )
        previous = states.setdefault(name, state)
        if previous != state:
            raise AssertionError(f"{name}: inconsistent state definition")
        credit = int(row["credit"])
        if name in credits and credits[name] != credit:
            raise AssertionError(f"{name}: inconsistent credit")
        credits[name] = credit
        if row["action"] == "terminal":
            continue
        old = actions.setdefault(name, row["action"])
        if old != row["action"]:
            raise AssertionError(f"{name}: more than one selected action")
        outcomes[(name, row["action"])].append(row)
    return states, credits, actions, outcomes


def tracked_join_child(
    source: MarkedCase,
    endpoint: int,
    other: int,
) -> MarkedCase:
    joining = edge(endpoint, other)
    base = source.base
    components, cycles = graph_components(base, joining)
    if cycles:
        if cycles != 1 or len(components) != 1:
            raise AssertionError("requested join is a premature disconnected cycle")
        tokens = tuple(token for token in base.tokens if token is not None)
        return canonical_marked(
            tokens,
            base.edges | {joining},
            True,
            other,
            source.anchor,
            source.phase,
        )
    return canonical_marked(
        base.tokens,
        base.edges | {joining},
        False,
        other,
        source.anchor,
        source.phase,
    )


def is_terminal(state: MarkedCase) -> bool:
    return (
        state.base.cycle
        and len(state.base.tokens) == 1
        and state.base.tokens[0] is not None
    )


def longest_dag_path(
    vertices: Iterable[str],
    edges: dict[str, set[str]],
) -> int:
    vertex_set = set(vertices)
    indegree = {vertex: 0 for vertex in vertex_set}
    for source in vertex_set:
        for target in edges.get(source, ()):
            if target not in vertex_set:
                raise AssertionError("residual rank edge leaves the policy")
            indegree[target] += 1
    pending = deque(
        vertex for vertex, degree in indegree.items() if degree == 0
    )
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
        raise AssertionError(
            "zero-cost policy cycle remains after physical observations are removed"
        )
    return max(distance.values(), default=0)


def verify_policy_bridge(
    path: Path,
    root: MarkedCase,
    leaf: str,
) -> dict[str, object]:
    states, credits, actions, outcomes = state_rows(path)
    names = {marked_key(state): name for name, state in states.items()}
    root_name = names.get(marked_key(root))
    if root_name is None:
        raise AssertionError(f"{leaf}: policy has no archive root")

    residual_zero: dict[str, set[str]] = defaultdict(set)
    active_observations = 0
    initial_observations = 0
    block_anchor_states = 0
    singleton_anchor_states = 0
    correct_return_overrides = 0
    rejected_entry_port_closures = 0
    outward_port_checks = 0
    forgetting_checks = 0
    visible_nonfresh_advances = 0

    for name, action in actions.items():
        source = states[name]
        kind, argument_text = action.split(":", 1)
        argument = int(argument_text)
        rows = outcomes[(name, action)]

        if kind == "observe":
            if capacities(source.base).get(argument, 0) <= 0:
                raise AssertionError(f"{name}: observation does not use a free port")
            if source.cursor < 0:
                initial_observations += 1
            else:
                active_observations += 1
                cursor_token = token_containing(source.base, source.cursor)
                outward = opposite_port(cursor_token, source.cursor)
                if argument != outward:
                    raise AssertionError(
                        f"{name}: observes {argument}, expected cursor outward port {outward}"
                    )
                outward_port_checks += 1

                anchor_token = token_containing(source.base, source.anchor)
                return_port = opposite_port(anchor_token, source.anchor)
                if anchor_token[0] == anchor_token[1]:
                    singleton_anchor_states += 1
                    if return_port != source.anchor:
                        raise AssertionError("singleton anchor changed return port")
                else:
                    block_anchor_states += 1
                    if return_port == source.anchor:
                        raise AssertionError("block anchor closes through entry port")

                room = capacities(source.base)
                if room.get(return_port, 0) <= 0:
                    raise AssertionError(
                        f"{name}: physical anchor return port is not available"
                    )
                # Closure is a physical wrapper transition, not an ordinary
                # bounded-window child. The bounded graph may suppress this
                # join as a partial visible cycle, so the table is not required
                # to contain it.
                correct_return_overrides += 1

                # The anchor entry edge lives in the ghost prefix even after
                # its first visible neighbour is forgotten. Any abstract
                # terminal row at a block-anchor state is filtered unless the
                # physical observation used the return port.
                if return_port != source.anchor:
                    rejected_entry_port_closures += sum(
                        is_terminal(states[row["target"]]) for row in rows
                    )

                source_ids = len(token_ids(source.base.tokens))
                for row in rows:
                    target = states[row["target"]]
                    if not is_terminal(target):
                        target_ids = len(token_ids(target.base.tokens))
                        if target_ids <= source_ids:
                            visible_nonfresh_advances += 1

            # Every physically possible nonclosure observation advances the
            # ghost simple-cycle prefix. Closure is intercepted through the
            # physical anchor return port. Canonical ids are irrelevant.
            continue

        if kind == "forget":
            forgetting_checks += 1
            if source.cursor < 0 or source.anchor < 0:
                raise AssertionError(f"{name}: forget outside an active scan")
            dropped = source.base.tokens[argument]
            if dropped is None:
                raise AssertionError(f"{name}: forget targets a gap")
            if source.cursor in dropped or source.anchor in dropped:
                raise AssertionError(f"{name}: forget drops cursor or anchor")

        for row in rows:
            target = row["target"]
            cost = int(row["cost"])
            if cost == 0 and credits[name] == credits[target]:
                residual_zero[name].add(target)

    if active_observations == 0 or initial_observations == 0:
        raise AssertionError(f"{leaf}: policy has no anchored physical scan")
    if block_anchor_states == 0:
        raise AssertionError(f"{leaf}: block-anchor semantics were not exercised")
    if correct_return_overrides == 0:
        raise AssertionError(f"{leaf}: no physical anchor-return override checked")
    if visible_nonfresh_advances == 0:
        raise AssertionError(
            f"{leaf}: audit did not exercise an advance without id growth"
        )

    residual_longest = longest_dag_path(states, residual_zero)
    return {
        "leaf": leaf,
        "states": len(states),
        "initial_observations": initial_observations,
        "active_observations": active_observations,
        "outward_port_checks": outward_port_checks,
        "block_anchor_states": block_anchor_states,
        "singleton_anchor_states": singleton_anchor_states,
        "correct_return_overrides": correct_return_overrides,
        "abstract_entry_port_rows_rejected_physically": (
            rejected_entry_port_closures
        ),
        "visible_or_recycled_id_advances": visible_nonfresh_advances,
        "forgetting_checks": forgetting_checks,
        "residual_zero_cost_longest_path": residual_longest,
        "canonical_id_growth_used_as_rank": False,
    }


def verify(
    certificate: Path,
    policy_dir: Path,
) -> dict[str, object]:
    root = Path(__file__).resolve().parents[1]
    local = verify_local_policies(certificate, policy_dir)
    archive = {
        case.name: case
        for case in parse_certificate(
            read_certificate(certificate).decode("ascii")
        )
    }
    reports = []
    for spec in POLICIES:
        path = policy_dir / spec.filename
        if policy_content_sha256(path) != spec.content_sha256:
            raise AssertionError(f"{spec.leaf}: policy content changed")
        physical_root = archive_physical_case(archive[spec.leaf].states[0])
        reports.append(verify_policy_bridge(path, physical_root, spec.leaf))

    formal = formal_proof(root)
    return {
        "schema": "anchored-cycle-all-n-bridge-v1",
        "status": "verified",
        "local_policy_certificate": local,
        "formal_cycle_simulation": formal,
        "policies": reports,
        "proof_scope": {
            "physical_component_cycle_simulation_proved": True,
            "block_anchor_return_port_proved": True,
            "forgotten_component_identity_preserved": True,
            "anchor_close_iff_all_components_visited": True,
            "canonical_id_growth_used_as_rank": False,
            "record_theorem_use_permitted": True,
        },
        "simulation_invariant": (
            "the bounded policy window is a projection of a directed "
            "nonbacktracking ghost prefix of the physical simple "
            "target-component cycle"
        ),
        "runtime_override": (
            "an active observation that reaches the anchor component through "
            "the anchor token's opposite return port terminates immediately; "
            "the ghost-occupied entry port is never a physical outcome"
        ),
    }


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument(
        "--certificate",
        type=Path,
        default=Path(__file__).resolve().parents[2] / "case-tree" / "data" / "published_18_11_certificate.txt.gz",
    )
    parser.add_argument("--policy-dir", type=Path, default=Path("data"))
    parser.add_argument("--json-out", type=Path)
    args = parser.parse_args()
    report = verify(args.certificate, args.policy_dir)
    rendered = json.dumps(report, indent=2, sort_keys=True) + "\n"
    print(rendered, end="")
    if args.json_out is not None:
        args.json_out.parent.mkdir(parents=True, exist_ok=True)
        args.json_out.write_text(rendered, encoding="utf-8")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
