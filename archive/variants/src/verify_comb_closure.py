#!/usr/bin/env python3
"""Independently verify the comb-walk closure certificates.

The certificate for a spine root (an observation child of a hard `8-8c`
leaf that no finite word closes) is a finite automaton of marked cases.  The
soundness argument, in full:

* The walk head is a singleton token whose unique case edge (head, tail) is
  interpreted as a TARGET PATH: head reaches tail along the fixed target
  cycle through hidden, already-walked elements.  At entry the edge was
  revealed by an actual observation, a length-one path, so the
  interpretation is initially valid.  Target adjacency is intrinsic to the
  fixed target cycle: no prefix reversal can create or destroy it, so the
  path invariant is permanent.
* Observing the head's free side has the same outcome disjunction as the
  unmarked case (the disjunction is exhaustive for the unmarked case and
  every marked instance is an unmarked instance), so branching over the
  re-derived expansion is sound.
* An outcome that reveals exactly one fresh element attached to the head
  extends the walk: forgetting the head and composing the path onto the
  fresh element (add (fresh, tail)) lands, by exact canonical equality, on
  another automaton state whose cursor is the fresh element.  Each traversal
  consumes one hidden element of the physical stack, so any instance of
  size n exits the loop within n observations: the zero-flip prefix is
  ranked by hidden-element consumption, the same walk rank as the anchored
  target-cycle scan.
* Every other outcome is an exit and must carry a paying word, replayed on
  the TERMINAL outcome case: the whole walk token, its revealed exit edge
  and its path edge are forgotten, so the walk apparatus and the walked
  interior become opaque gap content, which the replay already treats as
  elastic and opaque.  Forgetting is pure information discard, so the
  terminal word's payment carries to every physical instance.

This verifier trusts nothing from the builder: it re-derives the base case
from the parent expansion, re-derives every outcome, recomputes every rewire
target and every weakened exit case, and replays every witness through
verify_gap_end_certificates.verify_path.
"""
from __future__ import annotations

import argparse
import json
import sys
from itertools import combinations
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))

from cyclic_cases import (  # noqa: E402
    Case,
    canonical,
    case_key,
    edge,
    format_edges,
    format_tokens,
    parse_edges,
    parse_tokens,
    validate,
)
from verify_gap_end_certificates import load_cases, verify_path  # noqa: E402
from verify_record_source_replacements import (  # noqa: E402
    independent_expand_at,
)

A, B, C = 1799, 2395, 1100
EXPECTED_SPINES = {
    "8-8c-n@7@9@2@1",
    "8-8c-a@8@9@10@9",
    "8-8c-a@8@9@10@10",
    "8-8c-a@8@9@10@13",
}


def walk_frame(case: Case, cursor: int) -> tuple[int, int, int] | None:
    """Return (cursor, near, tail) for the walk token holding the cursor.

    The walk token's cursor end is observed; its other end (near, equal to
    the cursor for singleton tokens) carries the unique path edge to the
    tail.  The cursor end itself must be free.
    """
    token = next(
        (t for t in case.tokens if t is not None and cursor in t), None
    )
    if token is None:
        return None
    near = token[1] if token[0] == cursor else token[0]
    if any(cursor in e for e in case.edges) and near != cursor:
        return None
    incident = [e for e in case.edges if near in e]
    if near == cursor:
        if len(incident) != 1:
            return None
    else:
        if len(incident) != 1:
            return None
    tail = incident[0][0] if incident[0][1] == near else incident[0][1]
    return cursor, near, tail


def alignments(base: Case, child: Case):
    base_labels = sorted({v for tk in base.tokens if tk for v in tk})
    child_labels = sorted({v for tk in child.tokens if tk for v in tk})
    delta = len(child_labels) - len(base_labels)
    if delta < 0 or delta > 3:
        return
    for skipped in combinations(range(len(child_labels)), delta):
        kept = [
            child_labels[i]
            for i in range(len(child_labels))
            if i not in skipped
        ]
        phi = dict(zip(base_labels, kept))
        mapped = {tuple(sorted((phi[a], phi[b]))) for a, b in base.edges}
        if not mapped <= set(child.edges):
            continue
        new_labels = {child_labels[i] for i in skipped}
        extras = set(child.edges) - mapped
        if all(e[0] in new_labels or e[1] in new_labels for e in extras):
            yield phi, sorted(new_labels)


def rewire(state: Case, cursor: int, near: int, tail: int, child: Case):
    """The walk transition, or None when the outcome is an exit.

    The fresh element or elements must form exactly one new token attached to
    the walk cursor by exactly one revealed edge.  The successor forgets the
    whole walk token, splices the fresh token's attached end onto the tail
    (the path composes through the forgotten walk token), and the fresh
    token's other end becomes the next cursor.
    """
    results = set()
    payloads = []
    for phi, new_labels in alignments(state, child):
        if len(new_labels) not in (1, 2):
            continue
        fresh_token = None
        many = False
        for token in child.tokens:
            if token is not None and any(v in new_labels for v in token):
                if fresh_token is not None and token != fresh_token:
                    many = True
                    break
                fresh_token = token
        if many or fresh_token is None:
            continue
        if sorted(set(fresh_token)) != new_labels:
            continue
        extras = [
            e for e in child.edges if e[0] in new_labels or e[1] in new_labels
        ]
        if len(extras) != 1:
            continue
        fresh_near = extras[0][0] if extras[0][0] in new_labels else extras[0][1]
        partner = extras[0][1] if extras[0][0] in new_labels else extras[0][0]
        if partner != phi[cursor]:
            continue
        fresh_far = (
            fresh_token[1] if fresh_token[0] == fresh_near else fresh_token[0]
        )
        walk_labels = {phi[cursor], phi[near]}
        tokens = []
        for token in child.tokens:
            if token is not None and any(v in walk_labels for v in token):
                tokens.append(None)
            else:
                tokens.append(token)
        edges = frozenset(
            e
            for e in child.edges
            if e[0] not in walk_labels and e[1] not in walk_labels
        ) | {edge(fresh_near, phi[tail])}
        try:
            successor = canonical(Case(tuple(tokens), edges, child.cycle))
            validate(successor)
        except ValueError:
            continue
        remap: dict[int, int] = {}
        next_id = 0
        for token in tokens:
            if token is None:
                continue
            for value in token:
                if value not in remap:
                    remap[value] = next_id
                    next_id += 1
        results.add((case_key(successor), remap.get(fresh_far)))
        payloads.append((successor, remap.get(fresh_far)))
    if len(results) == 1 and payloads[0][1] is not None:
        return payloads[0]
    return None
def lax_alignments(base: Case, child: Case):
    """Order-preserving injections; extra child edges are unconstrained.

    Used only to locate the path edge's image inside an exit outcome, where
    the revealed material may be an edge between existing labels.
    """
    base_labels = sorted({v for tk in base.tokens if tk for v in tk})
    child_labels = sorted({v for tk in child.tokens if tk for v in tk})
    delta = len(child_labels) - len(base_labels)
    if delta < 0 or delta > 3:
        return
    for skipped in combinations(range(len(child_labels)), delta):
        kept = [
            child_labels[i]
            for i in range(len(child_labels))
            if i not in skipped
        ]
        phi = dict(zip(base_labels, kept))
        mapped = {tuple(sorted((phi[a], phi[b]))) for a, b in base.edges}
        if mapped <= set(child.edges):
            yield phi


def terminal_exit_case(state: Case, cursor: int, near: int, child: Case):
    """The exit case: the walk token and its edges are forgotten.

    On exit the walk apparatus is discarded wholesale: the walk token (and
    with it the revealed exit edge and the path edge) becomes opaque gap
    content, which is pure information discard and therefore sound.  The
    result must be unique across label alignments.
    """
    strips = set()
    payload = []
    for phi in lax_alignments(state, child):
        walk_labels = {phi[cursor], phi[near]}
        tokens = []
        for token in child.tokens:
            if token is not None and any(v in walk_labels for v in token):
                tokens.append(None)
            else:
                tokens.append(token)
        edges = frozenset(
            e
            for e in child.edges
            if e[0] not in walk_labels and e[1] not in walk_labels
        )
        try:
            stripped = canonical(Case(tuple(tokens), edges, child.cycle))
            validate(stripped)
        except ValueError:
            continue
        strips.add(case_key(stripped))
        payload.append(stripped)
    if len(strips) == 1:
        return payload[0]
    return None
def spine_case(stored, cid: str) -> Case:
    parent_id, ep, idx = cid.rsplit("@", 2)
    prow = stored[parent_id]
    probe = canonical(Case(prow.tokens, prow.edges, False))
    case = canonical(independent_expand_at(probe, int(ep))[int(idx)])
    validate(case)
    return case


def verify(
    certificates_path: Path | None = None,
    data_dir: Path | None = None,
) -> dict[str, object]:
    data = data_dir or (ROOT / "data")
    path = certificates_path or (data / "comb_closure_certificates.json")
    certificates = json.loads(path.read_text())
    if set(certificates) != EXPECTED_SPINES:
        raise AssertionError("comb certificate spine set changed")

    stored = {}
    for table in (
        "record_source_observation_cases.tsv",
        "record_source_second_observation_cases.tsv",
    ):
        stored.update(load_cases(data / table))

    report_spines = {}
    witness_rows: list[dict[str, object]] = []
    total_states = total_transitions = total_witnesses = 0
    minimum_slack: int | None = None
    for cid, cert in sorted(certificates.items()):
        if cert.get("open_exits"):
            raise AssertionError(f"{cid}: certificate has open exits")
        base = spine_case(stored, cid)
        states: dict[str, tuple[Case, int]] = {}
        for name, payload in cert["states"].items():
            case = Case(
                parse_tokens(payload["tokens"]),
                parse_edges(payload["edges"]),
                False,
            )
            validate(case)
            states[name] = (case, int(payload["cursor"]))
        s0_case, s0_cursor = states["S0"]
        if case_key(s0_case) != case_key(base):
            raise AssertionError(f"{cid}: S0 differs from the re-derived root")

        transitions: dict[tuple[str, int], str] = {}
        for row in cert["transitions"]:
            name, _head, outcome, target = row
            transitions[(str(name), int(outcome))] = str(target)

        reachable = {"S0"}
        frontier = ["S0"]
        while frontier:
            current = frontier.pop()
            for (name, _o), target in transitions.items():
                if name == current and target not in reachable:
                    reachable.add(target)
                    frontier.append(target)
        if reachable != set(states):
            raise AssertionError(f"{cid}: unreachable automaton states")

        witnesses = cert["witnesses"]
        spine_witnesses = 0
        for name, (state, cursor) in states.items():
            frame = walk_frame(state, cursor)
            if frame is None:
                raise AssertionError(f"{cid} {name}: cursor lost its walk frame")
            _cursor, near, tail = frame
            children = independent_expand_at(state, cursor)
            declared_exits = set(cert["exits"][name])
            for i, child_raw in enumerate(children):
                child = canonical(child_raw)
                key = (name, i)
                if key in transitions:
                    if i in declared_exits:
                        raise AssertionError(
                            f"{cid} {name}@{i}: both transition and exit"
                        )
                    result = rewire(state, cursor, near, tail, child)
                    if result is None:
                        raise AssertionError(
                            f"{cid} {name}@{i}: declared transition does not rewire"
                        )
                    successor, new_cursor = result
                    target_case, target_cursor = states[transitions[key]]
                    if (
                        case_key(successor) != case_key(target_case)
                        or new_cursor != target_cursor
                    ):
                        raise AssertionError(
                            f"{cid} {name}@{i}: transition target mismatch"
                        )
                    continue
                if i not in declared_exits:
                    raise AssertionError(
                        f"{cid} {name}@{i}: outcome is neither transition nor exit"
                    )
                witness = witnesses.get(f"{name}@{i}")
                if witness is None:
                    raise AssertionError(f"{cid} {name}@{i}: exit lacks a witness")
                weak = terminal_exit_case(state, cursor, near, child)
                replay = verify_path(
                    weak.tokens,
                    weak.edges,
                    tuple(int(x) for x in witness["path"]),
                    singleton_weight=A,
                    block_weight=B,
                    end_credit=0,
                    flip_cost=C,
                )
                if replay.slack != int(witness["slack"]) or replay.slack < 0:
                    raise AssertionError(f"{cid} {name}@{i}: witness replay failed")
                before = sum(token is not None for token in weak.tokens)
                after = sum(obj[0] == "t" for obj in replay.final_objects)
                if before - after < 1:
                    raise AssertionError(
                        f"{cid} {name}@{i}: exit witness lacks a contraction"
                    )
                spine_witnesses += 1
                minimum_slack = (
                    replay.slack
                    if minimum_slack is None
                    else min(minimum_slack, replay.slack)
                )
                witness_rows.append(
                    {
                        "spine": cid,
                        "case_id": f"{cid}::comb::{name}@{i}",
                        "cuts": tuple(int(x) for x in witness["path"]),
                        "slack": replay.slack,
                        "contractions": before - after,
                    }
                )
        report_spines[cid] = {
            "states": len(states),
            "transitions": len(transitions),
            "exit_witnesses": spine_witnesses,
        }
        total_states += len(states)
        total_transitions += len(transitions)
        total_witnesses += spine_witnesses

    return {
        "schema": "comb-closure-v1",
        "status": "verified",
        "spines": report_spines,
        "witness_rows": witness_rows,
        "total_states": total_states,
        "total_transitions": total_transitions,
        "total_exit_witnesses": total_witnesses,
        "minimum_exit_slack": minimum_slack,
        "loop_rank": (
            "each walk transition consumes exactly one hidden element, so an"
            " instance of size n exits within n zero-flip observations; the"
            " path invariant is a fact about the fixed target cycle and no"
            " prefix reversal can affect it"
        ),
        "exit_semantics": (
            "exit words are replayed on the terminal case, with the walk"
            " token and all its edges forgotten: information discard, so the"
            " payment carries to every physical instance"
        ),
    }


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--certificates", type=Path, default=None)
    parser.add_argument("--json-out", type=Path, default=None)
    args = parser.parse_args()
    report = verify(args.certificates)
    rendered = json.dumps(report, indent=2, sort_keys=True) + "\n"
    print(rendered, end="")
    if args.json_out is not None:
        args.json_out.write_text(rendered, encoding="utf-8")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
