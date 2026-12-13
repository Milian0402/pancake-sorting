#!/usr/bin/env python3
"""Iteration 4: state-graded credit system for the paired calculus.

Replaces the independent-menu LP (iterations 1-3), which provably oversold
bounded credits (T-farming, fake chains). States are (family, T) with T the
bottom-end parking bit; maneuvers are hand-curated from the measured menus of
paired_lp.py, each declaring flips, unbounded-feature drop terms (in alpha,
beta), its T transition, and the adversarial successor set (sound default:
every family consistent with the resulting T). Feasibility at weights
(alpha, beta) = existence of bounded credits q with, for some maneuver per
state, drop - flips + q(u) - q(v) >= 0 against every successor: checked by
value iteration (small energy game, exactly the reveal-game pattern).

Maneuver drops reference measured menu vectors only; anything not measured
does not appear. Light compute: a dozen states, a coarse grid.
"""

from __future__ import annotations

from fractions import Fraction

# Fc removed: no maneuver in the current table creates chain positions, so
# the chain-consumption family is unreachable and must not constrain the
# system (it returns if a chain-creating maneuver is ever added).
FAMILIES = ["F1", "F3a", "F3b", "F3c", "TW"]

# Maneuvers: state -> list of (name, dS, dB, flips, dT, successor_families)
# successor "ANY" = all families (fully adversarial next top configuration).
# Sources: measured Pareto menus (paired_lp.py iterations 2-3), worst options.
ANY = FAMILIES
BLOCKTOP = ["F3a", "F3b", "F3c", "TW"]  # measured: block-on-top end states exclude F1 successors


def maneuvers(family: str, t: int):
    out = []
    if family == "F1":
        out.append(("join", -2, +1, 1, 0, ANY))
        # Iteration 7 census: 2-flip join placing the minted pair block-top.
        out.append(("join_bt", -2, +1, 2, 0, BLOCKTOP))
    if family == "F3a":
        # Iteration 6: 3 flips verified by census under the true top-end
        # preconditions (both orderings); the earlier 4-flip reading tested
        # bottom-end attachment, which the front-block calculus never forces.
        out.append(("attach_pair", -2, 0, 3, 0, ANY))
    if family == "F3b":
        out.append(("near_merge", 0, -1, 1, 0, ANY))
        # Iteration 7 census: 2-flip near-merge ending block-top.
        out.append(("near_merge_bt", 0, -1, 2, 0, BLOCKTOP))
    if family == "F3c":
        out.append(("far_merge", 0, -1, 3, 0, ANY))
        # Measured: a 3-flip far-merge variant ends block-on-top (successor
        # restriction verified on representatives, iteration 5).
        out.append(("far_merge_bt", 0, -1, 3, 0, BLOCKTOP))
        if t == 0:
            # Park the wrong-ended block at the bottom end: measured (0,0,+1T,2f).
            out.append(("park", 0, 0, 2, +1, ANY))
    if family == "TW":
        # Iteration 7 census: tower maneuvers ALWAYS end block-top.
        out.append(("tower_two", 0, -2, 3, 0, BLOCKTOP))
        out.append(("tower_one", 0, -1, 2, 0, BLOCKTOP))
        if t == 1:
            # Unpark: the parked block rejoins play; T returns, no drop.
            out.append(("unpark", 0, 0, 1, -1, ANY))
    return out


def feasible(alpha: Fraction, beta: Fraction, credit_cap: int = 40) -> bool:
    states = [(f, t) for f in FAMILIES for t in (0, 1)]
    top = Fraction(credit_cap + 1)
    q = {s: Fraction(0) for s in states}
    for _ in range(2000):
        changed = False
        for s in states:
            fam, t = s
            best = None
            for name, ds, db, flips, dt, succs in maneuvers(fam, t):
                t2 = t + dt
                if t2 < 0 or t2 > 1:
                    continue
                drop = alpha * (-ds) + beta * (-db)
                worst = max(q[(g, t2)] for g in succs)
                need = worst - (drop - flips)
                if best is None or need < best:
                    best = need
            value = top if best is None else max(Fraction(0), best)
            if value > Fraction(credit_cap):
                value = top
            if value > q[s]:
                q[s] = value
                changed = True
        if not changed:
            break
    return all(q[s] < top for s in states)


def diagnose(alpha: Fraction, beta: Fraction, credit_cap: int = 40) -> None:
    states = [(f, t) for f in FAMILIES for t in (0, 1)]
    top = Fraction(credit_cap + 1)
    q = {s: Fraction(0) for s in states}
    for _ in range(2000):
        changed = False
        for s in states:
            fam, tt = s
            best = None
            for name, ds, db, flips, dt, succs in maneuvers(fam, tt):
                t2 = tt + dt
                if t2 < 0 or t2 > 1:
                    continue
                drop = alpha * (-ds) + beta * (-db)
                worst = max(q[(g, t2)] for g in succs)
                need = worst - (drop - flips)
                if best is None or need < best:
                    best = need
            value = top if best is None else max(Fraction(0), best)
            if value > Fraction(credit_cap):
                value = top
            if value > q[s]:
                q[s] = value
                changed = True
        if not changed:
            break
    print(f"diagnostic at alpha={alpha} beta={beta}:")
    for s in states:
        fam, tt = s
        rows = []
        for name, ds, db, flips, dt, succs in maneuvers(fam, tt):
            t2 = tt + dt
            if t2 < 0 or t2 > 1:
                continue
            drop = alpha * (-ds) + beta * (-db)
            worst = max(q[(g, t2)] for g in succs)
            slack = drop - flips + q[s] - worst
            rows.append(f"{name}:{slack}")
        print(f"  {s} q={q[s]} | " + " ".join(rows))


def main() -> None:
    best = None
    for an in range(24, 41):
        for bn in range(24, 81):
            alpha = Fraction(an, 16)
            beta = Fraction(bn, 16)
            if feasible(alpha, beta):
                ratio = max(alpha, beta / 2)
                if best is None or ratio < best[0]:
                    best = (ratio, alpha, beta)
    if best is None:
        print("no feasible weights in grid")
    else:
        ratio, alpha, beta = best
        print(f"graded system ratio: {ratio} = {float(ratio):.5f} "
              f"at alpha={alpha} beta={beta}")
        diagnose(alpha, beta)
    print(f"records: 18/11 = {float(Fraction(18,11)):.5f}, "
          f"5/3 = {float(Fraction(5,3)):.5f}, honest menu floor was 2.0")


if __name__ == "__main__":
    main()
