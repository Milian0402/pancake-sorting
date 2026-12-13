#!/usr/bin/env python3
"""Cross-check the symbolic Hunter game against exact concrete debts.

A concrete permutation is encoded as a fully tracked symbolic state (no gaps, every slot
bound), so the adversary has no hidden choices left. The game's energy at that state must
then equal twice the exact minimum running debt computed by hunter_debt.c (0, 1, or 2 flips
for n <= 8). Any mismatch is a bug in potentials, merge typing, or terminal handling.
"""
import sys
sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parent))
import hunter_game as hg


def encode(perm):
    n = len(perm)
    adj = lambda a, b: (a - b) % n in (1, n - 1)
    runs, cur = [], [perm[0]]
    for x in perm[1:]:
        if adj(cur[-1], x):
            cur.append(x)
        else:
            runs.append(cur)
            cur = [x]
    runs.append(cur)
    # ids = values; external colour of an end: partner edge if the external neighbour is the partner
    def ext_colour(v, inside_neighbor):
        partner = v ^ 1
        return hg.Q if inside_neighbor == partner else hg.P
    units = []
    for r in runs:
        if len(r) == 1:
            units.append(("s", r[0]))
        else:
            top, bot = r[0], r[-1]
            ta = ext_colour(top, r[1])
            tb = ext_colour(bot, r[-2])
            units.append(("b", top, bot, ta, tb, len(r) == 2))
    # bind every external slot: each value's external neighbours by colour
    edges = set()
    def slot_of(v, colour):
        # locate v as an end of some token with that external colour
        for t in units:
            if t[0] == "s" and t[1] == v:
                return (v, colour)
            if t[0] == "b":
                if t[1] == v and t[3] == colour:
                    return (v, colour)
                if t[2] == v and t[4] == colour:
                    return (v, colour)
        return None
    for v in range(n):
        for colour, nb in ((hg.P, v ^ 1), (hg.Q, (v - 1) % n if v % 2 == 0 else (v + 1) % n)):
            s1 = slot_of(v, colour)
            s2 = slot_of(nb, colour)
            if s1 and s2 and s1 != s2:
                edges.add(tuple(sorted((s1, s2))))
    return units, frozenset(edges)


def energy_of(perm, credit=3):
    units, edges = encode(perm)
    g = hg.Game(cap_tokens=len(perm), credit_flips=credit, max_obs=1)
    E = g.solve([(units, edges, len(perm))])
    k = g.key(units, edges)
    return E[k], g.credit + 1


def main():
    cases = {
        "0 1 3 6 7 4 5 2": 2, "0 1 5 3 6 4 2 7": 2, "2 3 5 0 1 6 7 4": 2,   # n=8 debt-2 states
        "0 1 2 4 3 5": 1, "0 1 3 2 4 5": 1, "0 1 4 5 2 3": 1,               # n=6 debt-1 states
        "0 1 2 3 4 5": 0, "1 0 3 2 5 4": 0, "0 2 1 3": 0, "3 2 1 0": 0,     # easy
    }
    bad = 0
    for s, want in cases.items():
        perm = [int(x) for x in s.split()]
        e, inf = energy_of(perm)
        ok = (e == 2 * want)
        bad += not ok
        print(f"{s:>20}  expected debt {want}  game energy {e} (INF {inf})  {'ok' if ok else 'MISMATCH'}")
    print("all ok" if not bad else f"{bad} mismatches")


if __name__ == "__main__":
    main()
