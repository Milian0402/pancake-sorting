#!/usr/bin/env python3
"""Coverage audit, phase 2: witness search for every missing grid cell.

A node's missing outcome cell is only a coverage hole if NO leaf of the
tree handles the configuration it describes: the dispatch need not route
every configuration through this node's subtree. For each obligation
this script constructs the hypothetical configuration (parent skeleton
with the located letter placed in the missing cell) and searches the
entire leaf catalog for a pattern that subsumes it, in both value
directions (the published proof's WLOG). Attachment variants whose floating
sibling is enumerated are discharged first by gap elasticity. A leaf pattern
P subsumes a
configuration class H when every configuration matching H matches P:
P's visible objects embed order-preservingly into H's, P's gaps absorb
the rest, letters map injectively, P's declared adjacencies (consecutive
letters, bonds) hold in H, and a
named or anonymous block end of H may serve an anonymous end of P.

Output: every non-elastic witness, aggregate counts, and any unresolved cell.
"""

from __future__ import annotations

import sys
from dataclasses import dataclass
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

from reconstruct_tree import (
    LETTER,
    build_hypothetical,
    collapse_gaps,
)


def letter_list(objs) -> list[str]:
    return LETTER.findall("".join(objs))


def reverse_direction(state):
    """Value-direction reversal: each run's internal orientation flips
    (object strings reverse) and letters relabel in reversed order. The
    relabeling must preserve the alphabet's gap pattern - consecutive
    letters encode declared adjacency, so adjacent pairs must stay
    consecutive and non-adjacent pairs must stay separated."""
    letters = sorted(set(letter_list(state)))
    relabel = {}
    next_code = ord("A")
    previous = None
    for letter in reversed(letters):
        if previous is not None:
            step = 1 if ord(previous) - ord(letter) == 1 else 2
            next_code += step
        relabel[letter] = chr(next_code)
        previous = letter
    out = []
    for obj in state:
        flipped = obj[::-1]
        out.append("".join(relabel.get(ch, ch) for ch in flipped))
    return tuple(out)


def cyclic_order_ok(mapping: dict[str, str]) -> bool:
    """The letter map must embed one cyclic alphabet order into the
    other, in either direction: some rotation of the sorted source
    letters maps to a cyclically increasing image (same value
    direction) or a cyclically decreasing one (the value-direction
    reversal WLOG). Positions and bond strings never change under value
    reversal - only the labels - so direction lives entirely here."""
    real = {k: v for k, v in mapping.items() if not v.startswith("?")}
    source = sorted(real)
    if len(source) <= 2:
        return True
    image = [real[s] for s in source]
    doubled = image + image
    for start in range(len(image)):
        window = doubled[start:start + len(image)]
        if all(window[i] < window[i + 1] for i in range(len(window) - 1)):
            return True
        if all(window[i] > window[i + 1] for i in range(len(window) - 1)):
            return True
    return False


def end_letters(obj: str) -> tuple[str | None, str | None]:
    left = obj[0] if obj and obj[0].isupper() else None
    right = obj[-1] if obj and obj[-1].isupper() else None
    return left, right


def object_matches(p_obj: str, h_obj: str, mapping: dict[str, str]) -> bool:
    """Can pattern object p_obj describe the more-specific h_obj under
    (an extension of) `mapping`? Mapping mutated on success."""
    p_block = "~" in p_obj
    h_block = "~" in h_obj
    if p_block != h_block:
        return False
    if not p_block:
        p, h = p_obj, h_obj
        if p in mapping:
            return mapping[p] == h
        if h in mapping.values():
            return False
        mapping[p] = h
        return True
    for p_end, h_end in zip(end_letters(p_obj), end_letters(h_obj)):
        if p_end is None:
            continue  # anonymous pattern end matches named or anonymous
        if h_end is None:
            # the configuration's end is hidden but exists; the pattern
            # may name it (synthetic image, adjacency checked later)
            if p_end in mapping:
                if not mapping[p_end].startswith("?"):
                    return False
            else:
                mapping[p_end] = f"?{len(mapping)}"
            continue
        if p_end in mapping:
            if mapping[p_end] != h_end:
                return False
        elif h_end in mapping.values():
            return False
        else:
            mapping[p_end] = h_end
    return True


def adjacency_pairs(state) -> set[tuple[str, str]]:
    """Declared target adjacencies: alphabet-consecutive letter pairs
    both present, plus bonded pairs inside length-two named blocks."""
    letters = set(letter_list(state))
    pairs = set()
    for letter in letters:
        successor = chr(ord(letter) + 1)
        if successor in letters:
            pairs.add((letter, successor))
    for obj in state:
        ends = [c for c in (obj[0], obj[-1]) if c.isupper()]
        if "~" in obj and len(ends) == 2 and len(obj) == 3:
            pairs.add(tuple(sorted(ends)))
    return pairs


def subsumes(pattern, config) -> dict[str, str] | None:
    """Order-preserving embedding of `pattern` into `config` with gaps
    absorbing surplus; returns the letter mapping or None."""
    pattern_adjacent = adjacency_pairs(pattern)
    config_adjacent = adjacency_pairs(config)

    def adjacency_ok(mapping: dict[str, str]) -> bool:
        for a, b in pattern_adjacent:
            if a not in mapping or b not in mapping:
                continue
            if mapping[a].startswith("?") or mapping[b].startswith("?"):
                # an obligation on a hidden element is unverifiable
                # unless it is the bond inside the matched object itself
                same_object = any(a in obj and b in obj for obj in pattern)
                if same_object:
                    continue
                return False
            image = tuple(sorted((mapping[a], mapping[b])))
            if image not in config_adjacent:
                return False
        return True

    def walk(pi: int, ci: int, mapping: dict[str, str]) -> dict | None:
        if pi == len(pattern):
            return mapping if ci == len(config) and adjacency_ok(mapping) else None
        p_obj = pattern[pi]
        if p_obj == "_":
            remaining = [o for o in pattern[pi + 1:]]
            for skip in range(len(config) - ci + 1):
                sub = walk(pi + 1, ci + skip, dict(mapping))
                if sub is not None:
                    return sub
            return None
        while ci < len(config) and config[ci] == "_":
            ci += 1  # configuration gap with unknown content can be empty
        if ci >= len(config):
            return None
        trial = dict(mapping)
        if not object_matches(p_obj, config[ci], trial):
            return None
        return walk(pi + 1, ci + 1, trial)

    # Adjacency is checked at each terminal embedding so a gap can backtrack
    # past a structurally valid but adjacency-invalid first match.
    return walk(0, 0, {})


@dataclass
class DeepSingleLetterAudit:
    obligations: list[tuple]
    elastic: list[tuple]
    witnessed: list[tuple]
    unresolved: list[tuple]


def find_leaf_witness_proof(by_path, hypothetical):
    """Return direction, leaf, and embedding for a coverage witness."""
    for direction, candidate in (
            ("forward", hypothetical),
            ("reversed", reverse_direction(hypothetical))):
        for leaf in sorted(by_path):
            mapping = subsumes(by_path[leaf], candidate)
            if mapping is not None:
                return direction, leaf, mapping
    return None


def find_leaf_witness(by_path, hypothetical):
    """Return a leaf covering ``hypothetical`` in either value direction."""
    proof = find_leaf_witness_proof(by_path, hypothetical)
    return proof[:2] if proof is not None else None


def discharge_deep_single_letter(audit=None) -> DeepSingleLetterAudit:
    """Discharge every deep phase-1 obligation, without a copied list.

    A floating child has an unknown-size gap on each side of the located
    object.  Either gap may be empty, so that one enumerated child covers its
    top-attached, bottom-attached, and both-attached specializations.  Any
    cell whose floating form is not enumerated needs an independent leaf
    witness.
    """
    if audit is None:
        from audit_tree_coverage import collect_single_letter_audit
        audit = collect_single_letter_audit()

    obligations = [
        obligation for obligation in audit.obligations
        if len(obligation[0]) > 2
    ]
    elastic = []
    witnessed = []
    unresolved = []
    for obligation in obligations:
        node, letter, cell = obligation
        floating = cell[:3] + ("float",) if cell[0] == "gap" else cell
        found = audit.grids[node][3]
        if cell != floating and floating in found:
            elastic.append(obligation)
            continue

        parent = tuple(
            obj.replace("#1", "I") for obj in audit.skeleton[node])
        hypothetical = build_hypothetical(parent, letter, cell)
        if hypothetical is None:
            unresolved.append((*obligation, "cannot build hypothetical"))
            continue
        witness = find_leaf_witness(audit.by_path, hypothetical)
        if witness is None:
            unresolved.append((*obligation, hypothetical))
        else:
            direction, leaf = witness
            witnessed.append((*obligation, direction, leaf))

    return DeepSingleLetterAudit(
        obligations=obligations,
        elastic=elastic,
        witnessed=witnessed,
        unresolved=unresolved,
    )


def render_deep_single_letter_audit(audit: DeepSingleLetterAudit) -> None:
    for node, letter, cell, direction, leaf in audit.witnessed:
        print(f"{'-'.join(node)} locate {letter} {cell}: WITNESS "
              f"{'-'.join(leaf)} ({direction})")
    for node, letter, cell, detail in audit.unresolved:
        shown = " ".join(detail) if isinstance(detail, tuple) else detail
        print(f"{'-'.join(node)} locate {letter} {cell}: NO WITNESS - "
              f"{shown}")
    print(f"\ndeep obligations: {len(audit.obligations)}; "
          f"elastic: {len(audit.elastic)}; "
          f"witnessed: {len(audit.witnessed)}; "
          f"unresolved: {len(audit.unresolved)}")


def main(grid_audit=None) -> None:
    result = discharge_deep_single_letter(grid_audit)
    render_deep_single_letter_audit(result)
    if result.unresolved:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
