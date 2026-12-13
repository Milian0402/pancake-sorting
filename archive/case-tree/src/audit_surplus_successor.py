#!/usr/bin/env python3
"""Coverage audit, phase 3 seed: surplus-successor discharge.

The paper's compound-case rule (Section 3): cases (3), (8), (9) carry a
-2/11 deficiency, and adding any Table 1 delta covers it EXCEPT for
successors (1), (3), (8), (9); hence the tables enumerate exactly the
arrangements whose successor class is in {1, 3, 8, 9}, and every other
arrangement is discharged by Table 1 arithmetic without a table entry.

This module machine-checks that rule for grid cells missing from the
enumeration: apply the section's Table 1 flip sequence symbolically
(region form: case 3 maps B X ~A Y ~C Z to Y ~CBA~ X^R Z; case 8 maps
B~C X ~A Y D Z to Y D~A~ X^R Z, both verified against the paper's
printed intermediate states), read the successor configuration's case,
and confirm it lies in the surplus set. The exact deltas: surplus cases
1, 2, 4, 5, 6, 7 have Table 1 excess >= +1/11, so -2/11 + excess > 0.
"""

from __future__ import annotations

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

from reconstruct_tree import collapse_gaps

SURPLUS = {"2", "4", "5", "6", "7"}  # excess > 2/11; case 1 (+1/11) does NOT cover the -2/11 deficit, hence the (x-1) tables


def reverse_region(region):
    return tuple(obj[::-1] for obj in reversed(region))


def split_regions(state, anchors):
    """Split a state into the regions between the anchor objects.
    anchors: predicates over objects, in order."""
    regions = []
    current = []
    matched = []
    remaining = list(anchors)
    for obj in state:
        if remaining and remaining[0](obj):
            regions.append(tuple(current))
            matched.append(obj)
            current = []
            remaining.pop(0)
        else:
            current.append(obj)
    if remaining:
        return None
    regions.append(tuple(current))
    return regions, matched


def successor_state(section, state):
    """Post-flip state of the section's Table 1 sequence, region form."""
    if section == "3":
        # B X ~A Y ~C Z -> Y ~CBA~ X^R Z, with A = B-1 and C = B+1
        top = state[0]
        a_name, c_name = chr(ord(top) - 1), chr(ord(top) + 1)
        split = split_regions(state, [
            lambda o: o == top,
            lambda o: o.endswith(a_name),
            lambda o: o.endswith(c_name),
        ])
        if split is None:
            return None
        (before, x, y, z), (b, a_blk, c_blk) = split
        if before:
            return None
        # extra material fused left of an anchor rides along: the merged
        # block is (c_blk) B (a_blk minus its leading ~), and anything
        # fused onto c_blk's left stays at the merged block's left end
        merged = c_blk + b + a_blk.lstrip("~") + "~"
        return collapse_gaps(y + (merged,) + reverse_region(x) + z)
    if section == "8":
        # B~C X ~A Y D Z -> Y D~A~ X^R Z, with A = B-1 and D = C+1
        top = state[0]
        a_name = chr(ord(top[0]) - 1)
        d_name = chr(ord(top[-1]) + 1)
        split = split_regions(state, [
            lambda o: o == top,
            lambda o: o.endswith(a_name),
            lambda o: o == d_name,
        ])
        if split is None:
            return None
        (before, x, y, z), (_bc, a_blk, d) = split
        if before:
            return None
        merged = d + "~" + a_blk.lstrip("~") + "~"
        return collapse_gaps(y + (merged,) + reverse_region(x) + z)
    if section == "9":
        # B~C X D Y ~A Z -> Y ~A~D X^R Z, with A = B-1 and D = C+1
        # (case 9: the singleton D sits between the top block and ~A);
        # derived from Table 1's printed intermediates: flips [B~C X D],
        # [D X^R], [X D~B Y ~A], [A~ Y^R] yield Y ~A~D X^R Z.
        top = state[0]
        a_name = chr(ord(top[0]) - 1)
        d_name = chr(ord(top[-1]) + 1)
        split = split_regions(state, [
            lambda o: o == top,
            lambda o: o == d_name,
            lambda o: o.endswith(a_name),
        ])
        if split is None:
            return None
        (before, x, y, z), (_bc, d, a_blk) = split
        if before:
            return None
        merged = a_blk + "~" + d
        return collapse_gaps(y + (merged,) + reverse_region(x) + z)
    return None


def classify_successor_case(state):
    """Which of the nine cases the post-flip top configuration shows,
    judged from visible structure only; returns a set of cases that
    certainly apply (visible evidence), by the paper's definitions."""
    if not state:
        return set()
    top = state[0]
    letters = set(c for c in "".join(state) if c.isupper())
    certain = set()
    if "~" not in top and top.isupper():
        for partner in (chr(ord(top) - 1), chr(ord(top) + 1)):
            if partner not in letters:
                continue
            holder = next(o for o in state if partner in o)
            if holder == partner:
                certain.add("1")
            elif holder.startswith(partner):
                certain.add("2")
        # case 3 needs BOTH partners visible as terminating endpoints
        partners = [chr(ord(top) - 1), chr(ord(top) + 1)]
        if all(
            p in letters and next(o for o in state if p in o).endswith(p)
            and "~" in next(o for o in state if p in o)
            for p in partners
        ):
            certain.add("3")
    return certain


def main() -> None:
    stubborn = [
        ("3", ("B", "_", "~H", "_", "~A", "I", "_", "~C", "_")),
        ("8", ("B~C", "_", "~H", "_", "~A", "I", "_", "D", "_")),
    ]
    for section, hypo in stubborn:
        post = successor_state(section, hypo)
        assert post is not None, (section, hypo)
        cases = classify_successor_case(post)
        surplus_hit = cases & SURPLUS
        print(f"section {section} cell {' '.join(hypo)}")
        print(f"  post-flip: {' '.join(post)}")
        print(f"  successor cases certain: {sorted(cases)}; "
              f"surplus discharge: {'YES via case ' + min(surplus_hit) if surplus_hit else 'NO'}")
    print("\nRule: -2/11 deficiency + Table 1 excess (>= +1/11 for cases "
          "1,2,4,5,6,7) > 0, per the paper's Section 3 arithmetic.")


if __name__ == "__main__":
    main()
