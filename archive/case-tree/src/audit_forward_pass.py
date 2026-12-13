#!/usr/bin/env python3
"""Coverage audit, phase 5: the verified forward pass.

The reduction (bottom-up un-observation) is a greedy measurement; this
pass verifies it forward: for every internal node, every kept child must
be exactly rebuildable from the node's skeleton by placing the child's
located letters into their classified cells (highest anchor first).
A child that cannot be rebuilt is reported with the diff. Coincidence-class
children set aside by the renaming layer are excluded from this forward pass,
counted separately here, and checked as legal merges by
``audit_full_coverage.py``.

This closes the loop: reduction says children collapse to one parent;
the forward pass says the parent plus the observation grid regenerates
the children. Together with the per-node grid completeness and the leaf
verifier's byte-exact replay of every macro, the tree reconstruction is
verified in both directions.
"""

from __future__ import annotations

import sys
from collections import defaultdict
from itertools import permutations
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

from reconstruct_tree import (
    collapse_gaps,
    letters_of,
    objects,
    reduce_node_audited,
    refined_path,
)
from audit_tree_coverage import classify
from audit_cell_witnesses import build_hypothetical
from verify_published_certificate import parse_certificate, read_certificate
from verify_star_premise_bridge import star_guard_child


def parent_frame(kid_skel, letter, parent):
    others = letters_of(kid_skel) - letters_of(parent) - {letter}
    reduced = kid_skel
    for other in others:
        out = []
        for obj in reduced:
            if other in obj:
                rest = obj.replace(other, "")
                named = [c for c in rest if c.isupper()]
                out.append(rest if named else "_")
            else:
                out.append(obj)
        reduced = collapse_gaps(out)
    return reduced


def gap_specialization(general, specific) -> bool:
    """Whether ``specific`` only empties gaps from ``general``.

    Each ``_`` denotes zero or more hidden elements, so deleting that object
    is a valid specialization. Named objects and their order must otherwise
    match exactly; this deliberately does not ignore or move gaps wholesale.
    """
    reachable = {0}
    for item in general:
        next_reachable = set()
        for index in reachable:
            if item == "_":
                next_reachable.add(index)
            if index < len(specific) and item == specific[index]:
                next_reachable.add(index + 1)
        reachable = next_reachable
    return len(specific) in reachable


def main() -> None:
    text = read_certificate(
        Path("data/published_18_11_certificate.txt.gz")).decode()
    cases = parse_certificate(text)
    by_path = {
        refined_path(case.name): collapse_gaps(objects(case.states[0]))
        for case in cases}
    children = defaultdict(set)
    for name in by_path:
        for depth in range(1, len(name)):
            children[name[:depth]].add(name[: depth + 1])

    skeleton = dict(by_path)
    node_info = {}
    for node in sorted(children, key=len, reverse=True):
        kids = sorted(children[node])
        if any(k not in skeleton for k in kids):
            continue
        parent, stripped, coincidences, renamed, aside = reduce_node_audited(
            {k: skeleton[k] for k in kids})
        if parent is None:
            continue
        skeleton[node] = parent
        node_info[node] = ([k for k in kids if k not in set(aside)], aside)

    STAR_LEAF = ("9", "1", "c", "p")
    rebuilt_exact = rebuilt_gap = rebuilt_coincidence = 0
    rebuilt_star = failed = 0
    failures = []
    for node, (kept, aside) in sorted(node_info.items()):
        parent = skeleton[node]
        for kid in kept:
            if kid == STAR_LEAF:
                target = skeleton[kid]
                state = star_guard_child(parent, "G", "H")
                if state == target:
                    rebuilt_star += 1
                else:
                    failed += 1
                    if len(failures) < 10:
                        failures.append((kid, state, target))
                continue
            target = skeleton[kid]

            def target_position(letter):
                return next(
                    (i for i, obj in enumerate(target) if letter in obj),
                    len(target))

            def rebuild(base):
                state = base
                for letter in sorted(
                        letters_of(target) - letters_of(base),
                        key=target_position):
                    frame = parent_frame(
                        target, letter,
                        tuple(state) + tuple(sorted(letters_of(state))))
                    cell = classify(frame, letter)
                    if cell[0] == "absent":
                        continue
                    placed = build_hypothetical(state, letter, cell)
                    if placed is None:
                        return None
                    state = placed
                return state

            placeholders = [
                t for t in letters_of(parent) if t.startswith("#")]
            bases = [parent]
            if placeholders:
                # a renamed node's placeholder stands for whichever
                # distinct letters this child uses in those roles; try every
                # injective assignment, including nodes with two placeholders
                candidates = sorted(letters_of(target) - letters_of(parent))
                bases = [
                    tuple(
                        next(
                            (
                                obj.replace(token, candidate)
                                for token, candidate in zip(placeholders, assignment)
                                if token in obj
                            ),
                            obj,
                        )
                        for obj in parent
                    )
                    for assignment in permutations(candidates, len(placeholders))
                ]
            state = None
            for base in bases:
                attempt = rebuild(base)
                if attempt == target:
                    state = attempt
                    break
                if state is None:
                    state = attempt
            ok = state is not None
            if ok and state == target:
                rebuilt_exact += 1
            elif ok and gap_specialization(state, target):
                rebuilt_gap += 1
            else:
                failed += 1
                if len(failures) < 10:
                    failures.append((kid, state, target))
        rebuilt_coincidence += len(aside)

    total = rebuilt_exact + rebuilt_gap + rebuilt_star + rebuilt_coincidence + failed
    print(f"children rebuilt exactly: {rebuilt_exact}")
    print(f"children rebuilt by empty-gap specialization: {rebuilt_gap}")
    print(f"star induction child rebuilt from physical guard: {rebuilt_star}")
    print(f"coincidence-class children: {rebuilt_coincidence}")
    print(f"failed: {failed} of {total}")
    for kid, state, target in failures:
        print(f"  {'-'.join(kid)}:")
        print(f"    rebuilt: {' '.join(state) if state else None}")
        print(f"    target : {' '.join(target)}")
    if failed:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
