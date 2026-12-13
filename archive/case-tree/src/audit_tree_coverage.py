#!/usr/bin/env python3
"""Coverage audit, phase 1: per-node outcome-grid completeness.

For every internal node of the reconstructed dispatch tree whose
observation locates a single element L, the admissible outcomes against
its parent skeleton are enumerable: L can sit in any gap in any of three
shapes (singleton, left block end, right block end), or fill any
anonymous block end that faces a gap. Coverage of the node demands one
child per admissible cell; a child outside the grid or a cell without a
child is reported. Missing cells are the audit's obligations: each needs
a machine-checked impossibility justification before the node counts as
covered.

This phase is purely syntactic (grid arithmetic against the skeleton).
It does not yet discharge the obligations, handle the multi-letter or
root nodes, or verify the reduction itself; it turns "is the tree
complete?" into an explicit finite list.
"""

from __future__ import annotations

import sys
from collections import defaultdict
from dataclasses import dataclass
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

from reconstruct_tree import (
    LETTER,
    collapse_gaps,
    classify_cell as classify,
    objects,
    reduce_node_audited,
    reduce_node_renaming,
    refined_path,
)
from verify_published_certificate import parse_certificate, read_certificate


Node = tuple[str, ...]
Cell = tuple
Obligation = tuple[Node, str, Cell]


@dataclass
class SingleLetterAudit:
    """The phase-1 proof obligations and the tree used to derive them.

    Later audit phases consume this object directly.  Keeping the obligation
    list in memory avoids a second, hand-maintained copy getting out of sync
    with the grid enumerator.
    """

    by_path: dict[Node, tuple[str, ...]]
    children: dict[Node, set[Node]]
    skeleton: dict[Node, tuple[str, ...]]
    records: dict[Node, tuple[list[str], list[Node], list[Node]]]
    grids: dict[Node, tuple[str, tuple[str, ...], set[Cell], set[Cell]]]
    obligations: list[Obligation]
    jointly_discharged: set[Obligation]
    joint_residual: list[Obligation]
    surplus: list[tuple]
    audited: int
    complete: int


def gap_slots(parent: tuple[str, ...]):
    """Yield admissible cells: for each gap, three shapes at three
    attachments (attached-top: directly after the preceding object;
    floating: gaps on both sides; attached-bottom: directly before the
    following object; both: the gap fully consumed), plus a fused cell
    per anonymous block end facing a gap. Anchors count non-gap objects
    before the position."""
    cells = []
    seen = 0
    for index, obj in enumerate(parent):
        if obj == "_":
            has_top = index > 0
            has_bot = index + 1 < len(parent)
            for shape in ("singleton", "left-end", "right-end"):
                cells.append(("gap", seen, shape, "float"))
                if has_top:
                    cells.append(("gap", seen, shape, "top"))
                if has_bot:
                    cells.append(("gap", seen, shape, "bot"))
                if has_top and has_bot:
                    cells.append(("gap", seen, shape, "both"))
            continue
        left_anonymous = obj.startswith("~")
        right_anonymous = obj.endswith("~")
        if left_anonymous and index > 0 and parent[index - 1] == "_":
            cells.append(("fuse", seen, "left"))
        if right_anonymous and index + 1 < len(parent) \
                and parent[index + 1] == "_":
            cells.append(("fuse", seen, "right"))
        seen += 1
    return cells


def normalize_fusion_anchor(cell: Cell, expected: set[Cell]) -> Cell:
    """Map a child-relative fusion anchor back to its unique parent anchor."""
    if cell[0] != "fuse" or cell in expected:
        return cell
    alternates = [
        candidate
        for candidate in expected
        if candidate[0] == "fuse"
        and candidate[2] == cell[2]
        and abs(candidate[1] - cell[1]) <= 1
    ]
    return alternates[0] if len(alternates) == 1 else cell


def collect_single_letter_audit(
        certificate: Path = Path("data/published_18_11_certificate.txt.gz"),
        reducer=reduce_node_audited,
) -> SingleLetterAudit:
    """Enumerate every phase-1 single-letter grid obligation."""
    text = read_certificate(
        certificate).decode()
    cases = parse_certificate(text)
    by_path = {
        refined_path(case.name): collapse_gaps(objects(case.states[0]))
        for case in cases}
    children: dict[tuple[str, ...], set] = defaultdict(set)
    for name in by_path:
        for depth in range(1, len(name)):
            children[name[:depth]].add(name[: depth + 1])

    skeleton = dict(by_path)
    records = {}
    class_aside = {}
    for node in sorted(children, key=len, reverse=True):
        kids = sorted(children[node])
        if any(k not in skeleton for k in kids):
            continue
        parent, stripped, coincidences, renamed, aside = reducer(
            {k: skeleton[k] for k in kids})
        if parent is None:
            continue
        skeleton[node] = parent
        records[node] = (stripped, coincidences,
                         [k for k in kids if k not in set(aside)])
        if aside:
            class_aside[node] = aside

    audited = complete = 0
    obligations = []
    surplus = []
    grids = {}
    for node, (stripped, coincidences, kids) in sorted(records.items()):
        # Section roots dispatch by the nine Gates-Papadimitriou classes,
        # not by this generic one-letter position grid. Fixed-context
        # restoration can leave one residual name at roots 3 and 9, but
        # treating their digit children as position cells creates phantom
        # obligations. Root coverage is handled by the imported nine-case
        # lemma rather than this grid.
        if len(node) == 1 or len(stripped) != 1:
            continue
        letter = stripped[0]
        parent = skeleton[node]
        audited += 1
        expected = set(gap_slots(parent))
        found = {}
        for kid in kids:
            cell = normalize_fusion_anchor(
                classify(skeleton[kid], letter), expected
            )
            if cell in found:
                surplus.append((node, kid, "duplicate cell", cell))
            elif cell in expected:
                found[cell] = kid
            else:
                surplus.append((node, kid, "outside grid", cell))
        missing = expected - set(found)
        grids[node] = (letter, parent, expected, set(found))
        if not missing and not any(s[0] == node for s in surplus):
            complete += 1
        for cell in sorted(missing):
            obligations.append((node, letter, cell))

    # A digit-level node partitions one observation's outcomes by class
    # (the paper's case classification of what is found), so its grid
    # completes JOINTLY across ALL sibling digit groups: the missing
    # end-shape and fusion cells live under the sibling classes' own
    # letter levels. Union every digit group's letter-level cells for the
    # section's located letter, then subtract from the shared grid.
    jointly_discharged = set()
    joint_residual = []
    sections = sorted({node[0] for node in grids if len(node) == 2})
    for section in sections:
        digit_nodes = [n for n in grids if len(n) == 2 and n[0] == section]
        letters = {grids[n][0] for n in digit_nodes}
        if len(letters) != 1:
            continue
        letter = letters.pop()
        union = set()
        for digit in sorted(children[(section,)]):
            for grandchild in sorted(children.get(digit, [])):
                if grandchild in skeleton:
                    cell = classify(skeleton[grandchild], letter)
                    if cell[0] != "absent":
                        union.add(cell)
        for node in digit_nodes:
            _, parent, expected, found = grids[node]
            for cell in expected - found:
                if cell in union:
                    jointly_discharged.add((node, letter, cell))
                else:
                    joint_residual.append((node, letter, cell))
    obligations = [o for o in obligations
                   if not (len(o[0]) == 2 and o in jointly_discharged)]

    return SingleLetterAudit(
        by_path=by_path,
        children=dict(children),
        skeleton=skeleton,
        records=records,
        grids=grids,
        obligations=obligations,
        jointly_discharged=jointly_discharged,
        joint_residual=joint_residual,
        surplus=surplus,
        audited=audited,
        complete=complete,
    )


def render_single_letter_audit(audit: SingleLetterAudit) -> None:
    """Print the deterministic phase-1 report retained under ``data/``."""
    print(f"single-letter nodes audited: {audit.audited}")
    print(f"digit-group obligations discharged jointly: "
          f"{len(audit.jointly_discharged)}")
    print(f"joint residual missing cells at section level: "
          f"{len(audit.joint_residual)}")
    for node, letter, cell in audit.joint_residual:
        print(f"  section {'-'.join(node)}: locate {letter}, missing {cell}")
    print(f"grid-complete without obligations: {audit.complete}")
    print(f"missing-cell obligations: {len(audit.obligations)}")
    for node, letter, cell in audit.obligations:
        print(f"  {'-'.join(node)}: locate {letter}, missing {cell}; "
              f"parent {' '.join(audit.skeleton[node])}")
    print(f"children outside the grid: {len(audit.surplus)}")
    for node, kid, why, cell in audit.surplus[:12]:
        print(f"  {'-'.join(kid)}: {why} {cell}")


def main() -> None:
    render_single_letter_audit(collect_single_letter_audit())


if __name__ == "__main__":
    main()
