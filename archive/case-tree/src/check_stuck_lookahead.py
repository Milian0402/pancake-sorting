"""Replay the two lemmas of notebook/stuck-top-lookahead.md.

Bonding cut. In every position, the flips that lower nu are exactly the flip
at bond_cut (the partner of a free top, or the C3 cut of a block top).

Lift and land. At a stuck top (a position where attach3 attaches):
  * lifting a block to the top (flipping through it) leaves no bonding cut;
  * lifting a free value x and landing it on its partner y lowers nu by
    exactly 1;
  * the unit then on top is y's neighbour on the side x came from (above y if
    x was above y, below y otherwise), with the end that faced y on top.

Usage: python3 src/check_stuck_lookahead.py [--write]
"""
from __future__ import annotations

import json
import random
import sys
from collections import Counter
from pathlib import Path

from attach_strategy import bond_cut, choose3, choose_look, free_count, run
from unit_game import initial_units, unit_flip, unit_nu, unit_of

ROOT = Path(__file__).resolve().parents[1]
SUMMARY = ROOT / 'data' / 'unit_game' / 'stuck_lookahead_summary.json'


def check_bonding_cut(units, n):
    kb = bond_cut(units, n)
    for k in range(1, len(units) + 1):
        drop = unit_nu(units) - unit_nu(unit_flip(units, k, n))
        if (drop > 0) != (k == kb):
            return False
    return True


def check_lift_and_land(units, n, c):
    for i in range(1, len(units)):
        kind, seg = units[i]
        lifted = unit_flip(units, i + 1, n)
        if kind == 'B':
            c['lifted blocks'] += 1
            if bond_cut(lifted, n) is not None:
                c['lifted block with a bonding cut'] += 1
            continue
        x = seg[0]
        y = x ^ 1
        yi = unit_of(units, y)
        side = yi - 1 if i < yi else yi + 1           # y's neighbour facing x
        zkind, zseg = units[side]
        z_end = zseg[-1] if i < yi else zseg[0]      # the end that faced y
        k = bond_cut(lifted, n)
        landed = unit_flip(lifted, k, n)
        c['lifted free values'] += 1
        if unit_nu(lifted) - unit_nu(landed) != 1:
            c['landing that does not drop by exactly 1'] += 1
        top_kind, top_seg = landed[0]
        if side == 0:
            continue                                  # y's neighbour was the top unit itself
        if (top_kind, set(top_seg), top_seg[0]) != (zkind, set(zseg), z_end):
            c['exposed unit not as predicted'] += 1


def main():
    rng = random.Random(61)
    stacks = [rng.sample(range(n), n) for n in rng.choices(range(10, 121, 2), k=300)]
    for name in ('campaign_instances.json', 'attach_repair_instances.json'):
        stacks += [r['stack'] for r in json.loads((ROOT / 'data' / 'unit_game' / name).read_text())['instances']]
    c = Counter()
    for P in stacks:
        n = len(P)
        for chooser in (choose3, choose_look):
            units, stats = initial_units(P), Counter()
            while free_count(units):
                c['positions'] += 1
                if c['positions'] % 7 == 0:          # every seventh position: all flips
                    c['bonding-cut positions checked'] += 1
                    if not check_bonding_cut(units, n):
                        c['bonding-cut violations'] += 1
                word, tag = chooser(units, n, stats)
                if chooser is choose3 and tag in ('attach', 'attach-K'):
                    c['stuck tops'] += 1
                    check_lift_and_land(units, n, c)
                units, _ = run(units, word, n)
    out = dict(description=(
        "Replay of the bonding-cut lemma and the lift-and-land lemma of "
        "notebook/stuck-top-lookahead.md on the attach3 and look plays of 300 random stacks and "
        "every stored grown stack. Regenerate with python3 src/check_stuck_lookahead.py --write."),
        stacks=len(stacks), counts=dict(sorted(c.items())))
    if '--write' in sys.argv:
        SUMMARY.write_text(json.dumps(out, indent=1, sort_keys=True) + '\n')
    print(json.dumps(out['counts'], indent=1))
    return out


if __name__ == '__main__':
    main()
