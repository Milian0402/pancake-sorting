#!/usr/bin/env python3
"""Build comb-walk closure certificates for the hard-leaf spine roots.

The two hard `8-8c` leaves resist finite replacement because the adversary
can answer every probe of a dangling singleton with one more hidden chain
element.  Physically every such answer walks the fixed target cycle, which
is finite, so the walk must end on tracked structure; and target adjacency
is intrinsic to the cycle, so nothing a prefix reversal does can revoke what
the walk has established.  This generator materializes that argument as a
finite automaton certificate per spine root.

STATES are marked cases (case, path-edge subset, cursor):

* ordinary edges are revealed target adjacencies;
* PATH edges assert "these two endpoints are joined by a target path through
  hidden or forgotten elements" - true at creation and permanent, but never
  a mergeable junction, so every word is searched and replayed on the case
  with all path edges removed (information the word must not use);
* the cursor names the walk token: one end free (the observed side), the
  other carrying exactly one incident edge (its connection toward the rest).

TRANSITIONS from a state, observing the cursor's free side:

* WALK (fresh material): the outcome reveals one fresh token attached to the
  cursor.  Forget the walk token, splice a path edge from the fresh token's
  attached end to the old tail (the path composes through the forgotten
  token), and the fresh token's other end becomes the cursor.  Consumes one
  or two hidden elements.
* COMPOSE (tracked coincidence): the outcome reveals that the cursor's
  partner is an already-tracked endpoint x.  Forget the walk token and add
  the composed path edge (x, tail).  Consumes two free endpoints; the walk
  resumes at the lowest-labeled token that still has a walkable frame.
* EXIT (everything else): the exit case keeps the walk token and the
  revealed material and drops only the path edges; a paying word is searched
  and independently replayed on it.

A walkless state (no frame to resume at) must pay directly: its word case is
the state minus its path edges.

The rank is lexicographic (free endpoints, hidden elements): COMPOSE
strictly decreases the first component and WALK the second with the first
unchanged, so every physical instance leaves the automaton after finitely
many zero-flip observations.

Nothing in this file is trusted by the proof: verify_comb_closure.py
re-derives every state, transition and exit case, and replays every witness.
"""
from __future__ import annotations

import argparse
import json
import subprocess
import sys
import time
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
    validate,
)
from verify_gap_end_certificates import load_cases, verify_path  # noqa: E402
from verify_record_source_replacements import (  # noqa: E402
    independent_expand_at,
)

A, B, C = 1799, 2395, 1100
SPINES = {
    "8-8c-n@7@9@2@1": 2,
    "8-8c-a@8@9@10@9": 2,
    "8-8c-a@8@9@10@10": 2,
    "8-8c-a@8@9@10@13": 2,
}
MAX_STATES = 400


def canonical_with_mapping(tokens, edges, cycle):
    mapping: dict[int, int] = {}
    next_id = 0
    out_tokens = []
    for token in tokens:
        if token is None:
            if not out_tokens or out_tokens[-1] is None:
                continue
            out_tokens.append(None)
            continue
        a, b = token
        for value in (a, b):
            if value not in mapping:
                mapping[value] = next_id
                next_id += 1
        out_tokens.append((mapping[a], mapping[b]))
    out_edges = frozenset(edge(mapping[a], mapping[b]) for a, b in edges)
    case = Case(tuple(out_tokens), out_edges, cycle)
    validate(case)
    return case, mapping


def walk_frame(case: Case, cursor: int) -> tuple[int, int] | None:
    """Return (near, tail) for the walk token holding the cursor."""
    token = next((t for t in case.tokens if t is not None and cursor in t), None)
    if token is None:
        return None
    near = token[1] if token[0] == cursor else token[0]
    if near != cursor and any(cursor in e for e in case.edges):
        return None
    incident = [e for e in case.edges if near in e]
    if len(incident) != 1:
        return None
    tail = incident[0][0] if incident[0][1] == near else incident[0][1]
    return near, tail


def resume_cursor(case: Case) -> int | None:
    """The lowest-labeled endpoint with a walkable frame, if any."""
    labels = sorted({v for tk in case.tokens if tk for v in tk})
    for label in labels:
        if walk_frame(case, label) is not None:
            return label
    return None


def strict_alignments(base: Case, child: Case):
    """Injections whose extra child edges all touch new labels."""
    base_labels = sorted({v for tk in base.tokens if tk for v in tk})
    child_labels = sorted({v for tk in child.tokens if tk for v in tk})
    delta = len(child_labels) - len(base_labels)
    if delta < 0 or delta > 3:
        return
    for skipped in combinations(range(len(child_labels)), delta):
        kept = [
            child_labels[i] for i in range(len(child_labels)) if i not in skipped
        ]
        phi = dict(zip(base_labels, kept))
        mapped = {tuple(sorted((phi[a], phi[b]))) for a, b in base.edges}
        if not mapped <= set(child.edges):
            continue
        new_labels = {child_labels[i] for i in skipped}
        extras = set(child.edges) - mapped
        if all(e[0] in new_labels or e[1] in new_labels for e in extras):
            yield phi, sorted(new_labels)


def coincidence_alignments(base: Case, child: Case):
    """Same-label injections with exactly one extra edge, anywhere."""
    base_labels = sorted({v for tk in base.tokens if tk for v in tk})
    child_labels = sorted({v for tk in child.tokens if tk for v in tk})
    if len(base_labels) != len(child_labels):
        return
    phi = dict(zip(base_labels, child_labels))
    mapped = {tuple(sorted((phi[a], phi[b]))) for a, b in base.edges}
    if not mapped <= set(child.edges):
        return
    extras = sorted(set(child.edges) - mapped)
    if len(extras) == 1:
        yield phi, extras[0]


def lax_alignments(base: Case, child: Case):
    """Injections; extra child edges are unconstrained."""
    base_labels = sorted({v for tk in base.tokens if tk for v in tk})
    child_labels = sorted({v for tk in child.tokens if tk for v in tk})
    delta = len(child_labels) - len(base_labels)
    if delta < 0 or delta > 3:
        return
    for skipped in combinations(range(len(child_labels)), delta):
        kept = [
            child_labels[i] for i in range(len(child_labels)) if i not in skipped
        ]
        phi = dict(zip(base_labels, kept))
        mapped = {tuple(sorted((phi[a], phi[b]))) for a, b in base.edges}
        if mapped <= set(child.edges):
            yield phi


class MarkedState:
    __slots__ = ("case", "paths", "cursor")

    def __init__(self, case: Case, paths: frozenset, cursor: int | None):
        if not paths <= case.edges:
            raise AssertionError("path edges must be case edges")
        self.case = case
        self.paths = paths
        self.cursor = cursor

    def key(self):
        return (case_key(self.case), tuple(sorted(self.paths)), self.cursor)


def forget_walk_token(state: MarkedState, child: Case, phi, new_path):
    """Forget the walk token's image; return (successor case, paths, remap)."""
    frame = walk_frame(state.case, state.cursor)
    near, _tail = frame
    walk_labels = {phi[state.cursor], phi[near]}
    tokens = tuple(
        None if (t is not None and any(v in walk_labels for v in t)) else t
        for t in child.tokens
    )
    kept_edges = frozenset(
        e for e in child.edges if e[0] not in walk_labels and e[1] not in walk_labels
    )
    mapped_paths = {
        edge(phi[a], phi[b])
        for a, b in state.paths
        if phi[a] not in walk_labels and phi[b] not in walk_labels
    }
    succ_case, remap = canonical_with_mapping(
        tokens, kept_edges | {new_path}, child.cycle
    )
    succ_paths = frozenset(
        edge(remap[a], remap[b]) for a, b in mapped_paths | {new_path}
    )
    return succ_case, succ_paths, remap


def classify_outcome(state: MarkedState, child: Case):
    """Return (kind, payload): walk/compose (successor) or exit (word case)."""
    cursor = state.cursor
    frame = walk_frame(state.case, cursor)
    if frame is None:
        raise AssertionError("state lost its walk frame")
    near, tail = frame

    walk_candidates = set()
    walk_payload = []
    for phi, new_labels in strict_alignments(state.case, child):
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
        mapped = {
            tuple(sorted((phi[a], phi[b]))) for a, b in state.case.edges
        }
        extras = sorted(set(child.edges) - mapped)
        if len(extras) != 1:
            continue
        e0 = extras[0]
        if e0[0] in new_labels:
            fresh_near, partner = e0[0], e0[1]
        elif e0[1] in new_labels:
            fresh_near, partner = e0[1], e0[0]
        else:
            continue
        if partner != phi[cursor]:
            continue
        fresh_far = (
            fresh_token[1] if fresh_token[0] == fresh_near else fresh_token[0]
        )
        try:
            succ_case, succ_paths, remap = forget_walk_token(
                state, child, phi, edge(fresh_near, phi[tail])
            )
        except (ValueError, AssertionError):
            continue
        succ_cursor = remap.get(fresh_far)
        if succ_cursor is None:
            continue
        succ = MarkedState(succ_case, succ_paths, succ_cursor)
        walk_candidates.add(succ.key())
        walk_payload.append(succ)

    compose_candidates = set()
    compose_payload = []
    for phi, extra in coincidence_alignments(state.case, child):
        if phi[cursor] not in extra:
            continue
        x = extra[0] if extra[1] == phi[cursor] else extra[1]
        if x in {phi[cursor], phi[near]}:
            continue
        try:
            succ_case, succ_paths, remap = forget_walk_token(
                state, child, phi, edge(x, phi[tail])
            )
        except (ValueError, AssertionError):
            continue
        succ = MarkedState(succ_case, succ_paths, resume_cursor(succ_case))
        compose_candidates.add(succ.key())
        compose_payload.append(succ)

    if len(walk_candidates) == 1 and not compose_candidates:
        return "walk", walk_payload[0]
    if len(compose_candidates) == 1 and not walk_candidates:
        return "compose", compose_payload[0]
    if walk_candidates or compose_candidates:
        return "ambiguous", None

    images = {
        frozenset(edge(phi[a], phi[b]) for a, b in state.paths)
        for phi in lax_alignments(state.case, child)
    }
    if len(images) != 1:
        return "unaligned", None
    word_case = Case(
        child.tokens, frozenset(child.edges - images.pop()), child.cycle
    )
    try:
        validate(word_case)
    except ValueError:
        return "unaligned", None
    return "exit", word_case


def spine_case(stored, cid: str) -> Case:
    parent_id, ep, idx = cid.rsplit("@", 2)
    prow = stored[parent_id]
    probe = canonical(Case(prow.tokens, prow.edges, False))
    case = canonical(independent_expand_at(probe, int(ep))[int(idx)])
    validate(case)
    return case


def crack(searcher: Path, case: Case, cap_millions: int) -> dict:
    out = subprocess.run(
        [
            str(searcher),
            format_tokens(case.tokens),
            format_edges(case.edges),
            str(cap_millions),
            "--best-first",
        ],
        capture_output=True,
        text=True,
        check=True,
    )
    return json.loads(out.stdout)


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--searcher", type=Path, required=True)
    parser.add_argument("--cap-millions", type=int, default=30)
    parser.add_argument("--escalate-millions", type=int, default=150)
    parser.add_argument(
        "--out", type=Path, default=ROOT / "data" / "comb_closure_certificates.json"
    )
    parser.add_argument("--only", nargs="*", default=None)
    args = parser.parse_args()

    stored = {}
    for table in (
        "record_source_observation_cases.tsv",
        "record_source_second_observation_cases.tsv",
    ):
        stored.update(load_cases(ROOT / "data" / table))

    targets = args.only or list(SPINES)
    certificates = {}
    if args.out.exists():
        certificates = json.loads(args.out.read_text())

    for cid in targets:
        head_hint = SPINES[cid]
        base = spine_case(stored, cid)
        entry_frame = walk_frame(base, head_hint)
        if entry_frame is None:
            raise AssertionError(f"{cid}: no walk frame at the entry cursor")
        entry_paths = frozenset({edge(head_hint, entry_frame[1])})
        start = MarkedState(base, entry_paths, head_hint)

        states = {start.key(): ("S0", start)}
        order = [start.key()]
        transitions = []
        exit_cases: dict[tuple[str, int], Case] = {}
        walkless: list[str] = []
        problems: list[list] = []
        index = 0
        while index < len(order):
            key = order[index]
            name, state = states[key]
            index += 1
            if state.cursor is None:
                walkless.append(name)
                word_case = Case(
                    state.case.tokens,
                    frozenset(state.case.edges - state.paths),
                    state.case.cycle,
                )
                validate(word_case)
                exit_cases[(name, -1)] = word_case
                continue
            for i, child_raw in enumerate(
                independent_expand_at(state.case, state.cursor)
            ):
                child = canonical(child_raw)
                kind, payload = classify_outcome(state, child)
                if kind in ("walk", "compose"):
                    skey = payload.key()
                    if skey not in states:
                        if len(states) >= MAX_STATES:
                            raise AssertionError("comb automaton exceeded state cap")
                        states[skey] = (f"S{len(states)}", payload)
                        order.append(skey)
                    transitions.append([name, i, kind, states[skey][0]])
                elif kind == "exit":
                    exit_cases[(name, i)] = payload
                else:
                    problems.append([name, i, kind])

        state_payload = {}
        for key in order:
            name, state = states[key]
            state_payload[name] = {
                "tokens": format_tokens(state.case.tokens),
                "edges": format_edges(state.case.edges),
                "paths": format_edges(state.paths) if state.paths else "",
                "cursor": state.cursor,
            }

        witness_payload = {}
        open_exits = list(problems)
        for (name, i), word_case in sorted(exit_cases.items()):
            t0 = time.time()
            found = crack(args.searcher, word_case, args.cap_millions)
            if found["status"] != "pass":
                found = crack(args.searcher, word_case, args.escalate_millions)
            seconds = round(time.time() - t0, 1)
            if found["status"] == "pass":
                replay = verify_path(
                    word_case.tokens,
                    word_case.edges,
                    found["path"],
                    singleton_weight=A,
                    block_weight=B,
                    end_credit=0,
                    flip_cost=C,
                )
                if replay.slack != found["slack"] or replay.slack < 0:
                    raise AssertionError(f"{cid} {name}@{i}: replay mismatch")
                witness_payload[f"{name}@{i}"] = {
                    "path": found["path"],
                    "slack": found["slack"],
                    "depth": found["depth"],
                }
                print(
                    f"{cid} {name}@{i}: pass depth {found['depth']}"
                    f" slack {found['slack']} ({seconds}s)",
                    flush=True,
                )
            else:
                open_exits.append([name, i, "no-word"])
                print(f"{cid} {name}@{i}: OPEN ({seconds}s)", flush=True)

        certificates[cid] = {
            "head_hint": head_hint,
            "states": state_payload,
            "transitions": transitions,
            "walkless": walkless,
            "witnesses": witness_payload,
            "open_exits": open_exits,
        }
        args.out.write_text(json.dumps(certificates, indent=1, sort_keys=True))
        print(
            f"== {cid}: {len(state_payload)} states,"
            f" {len(transitions)} transitions, {len(witness_payload)} witnesses,"
            f" {len(open_exits)} open",
            flush=True,
        )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
