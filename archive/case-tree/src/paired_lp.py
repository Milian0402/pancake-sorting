#!/usr/bin/env python3
"""First measurement for the pairing attack (PAIRING_ATTACK.md).

For each hand-designed paired case family, build concrete worst-ish
representative permutations, exhaustively search all prefix-flip sequences to
depth 4, and record the Pareto menu of achievable accounting vectors
(dS, dB, flips) under the paired equivalence (Hunter's ≈: a letter is free
unless joined to its partner). Then solve the tiny LP: choose weights
(alpha, beta) with every family affording some sequence with
alpha*(-dS) + beta*(-dB) >= flips, minimizing the proved ratio
max(alpha, beta/2). Pure measurement: representatives are concrete, the
search is exact, no hidden-content claims (families are chosen so the
relevant structure is local; `_` regions are instantiated adversarially by
padding with far-apart values).

Light compute by construction: n <= 14, depth <= 4.
"""

from __future__ import annotations

from fractions import Fraction
from itertools import product


def pair(v: int) -> int:
    return v + 1 if v % 2 == 1 else v - 1


def blocks_of(perm: tuple[int, ...], n: int) -> list[tuple[int, int]]:
    """Maximal cycle-adjacent runs closed under pairing (Hunter's ≈ blocks).
    Returns (start, end) position spans. Values 1..n on a cycle."""
    def adjacent(a: int, b: int) -> bool:
        d = abs(a - b)
        return d == 1 or d == n - 1

    runs: list[tuple[int, int]] = []
    start = 0
    for i in range(1, len(perm) + 1):
        if i == len(perm) or not adjacent(perm[i - 1], perm[i]):
            runs.append((start, i - 1))
            start = i
    out: list[tuple[int, int]] = []
    for s, e in runs:
        vals = set(perm[s:e + 1])
        keep = {v for v in vals if pair(v) in vals}
        i = s
        while i <= e:
            if perm[i] in keep:
                j = i
                while j + 1 <= e and perm[j + 1] in keep:
                    j += 1
                if j > i:
                    out.append((i, j))
                i = j + 1
            else:
                i += 1
    return out


def account(perm: tuple[int, ...], n: int) -> tuple[int, int, int]:
    """(frees, blocks, chained): chained counts positionally adjacent block
    pairs whose facing value-ends are one missing pair apart (the cascade
    marker; bounded per-flip delta, so admissible as a graded feature)."""
    bl = blocks_of(perm, n)
    covered = sum(e - s + 1 for s, e in bl)
    frees = len(perm) - covered
    chained = 0
    for (s1, e1), (s2, e2) in zip(bl, bl[1:]):
        if e1 + 1 != s2:  # need positional adjacency
            continue
        x, y = perm[e1], perm[s2]
        d = (y - x) % n
        if d not in (3, n - 3):
            continue
        # Real chain-link only if the missing pair between the facing ends
        # lies wholly outside both blocks (else unconsumable costume of the
        # wrong-end configuration).
        if d == 3:
            between = {(x + 1 - 1) % n + 1, (x + 2 - 1) % n + 1}
        else:
            between = {(x - 1 - 1) % n + 1, (x - 2 - 1) % n + 1}
        both = set(perm[s1:e1 + 1]) | set(perm[s2:e2 + 1])
        if between & both:
            continue
        chained += 1
    tends = 0
    if bl and bl[0][0] == 0:
        tends += 1
    if bl and bl[-1][1] == len(perm) - 1:
        tends += 1
    return frees, len(bl), chained, tends


def flip(perm: tuple[int, ...], k: int) -> tuple[int, ...]:
    return tuple(reversed(perm[:k])) + perm[k:]


STATE_CAP = 2_000_000


def menu(perm: tuple[int, ...], n: int, depth: int) -> set:
    """Pareto set of (dS, dB, dG, dT, flips) achievable from perm within
    depth, hard-capped at STATE_CAP visited states."""
    s0, b0, g0, t0 = account(perm, n)
    seen = {perm}
    layer = [perm]
    results: set[tuple[int, int, int, int]] = set()
    for d in range(1, depth + 1):
        nxt = []
        for p in layer:
            for k in range(2, len(p) + 1):
                q = flip(p, k)
                if q in seen:
                    continue
                seen.add(q)
                if len(seen) > STATE_CAP:
                    layer = []
                    nxt = []
                    break
                nxt.append(q)
                s1, b1, g1, t1 = account(q, n)
                results.add((s1 - s0, b1 - b0, g1 - g0, t1 - t0, d))
            else:
                continue
            break
        layer = nxt
    pareto = set()
    for r in results:
        if not any(
            o != r
            and o[0] <= r[0] and o[1] <= r[1] and o[2] >= r[2]
            and o[3] >= r[3] and o[4] <= r[4]
            for o in results
        ):
            pareto.add(r)
    return pareto


FAMILIES = {
    # Adversarial instantiations: landmarks 9/11/13/15 are pair-isolated junk;
    # partners deep, orientations hostile.
    "F1_partner_deep": (1, 9, 3, 11, 5, 13, 7, 15, 2),
    "F3a_pair_split": (1, 2, 9, 3, 13, 15, 11, 4, 7),
    "F3b_near_end": (2, 1, 9, 11, 3, 4, 13, 7, 15),
    "F3c_far_end": (2, 1, 9, 11, 4, 3, 13, 7, 15),
    "F3c_far_far": (2, 1, 9, 4, 3, 11, 6, 5, 13, 15),
    "F3c_chain3": (2, 1, 9, 4, 3, 6, 5, 11, 8, 7, 13),
    "F1_all_scattered": (1, 9, 5, 13, 3, 15, 7, 11, 2, 6),
    # Chain consumption: a real chain-link on top (missing pair outside both
    # blocks, here {3,4} free deep); the system must price consuming it.
    "Fc_consume": (2, 1, 6, 5, 9, 3, 13, 4, 15),
    # Full chained tower, no frees left: the endgame the gamma credit defers.
    "Fc_tower": (2, 1, 6, 5, 10, 9, 13, 3, 4, 8, 7, 12, 11),
    # Placement freedom: free pair joinable INTO real-chain position next to
    # an existing block ({1,2} minted next to (5,6); between-pair {3,4} deep).
    "F1_chain_place": (1, 9, 5, 6, 11, 2, 13, 7, 15),
    "F1_chain_place2": (1, 11, 2, 9, 6, 5, 13, 15, 7),
}


def main() -> None:
    n = 16
    menus: dict[str, set] = {}
    for name, rep in FAMILIES.items():
        menus[name] = menu(rep, n, depth=5)
        best = sorted(menus[name], key=lambda r: (r[2], r[0], r[1]))[:6]
        print(f"{name}: {best}")

    # LP by rational grid over (alpha, beta, gamma); gamma credits chains.
    best_ratio = None
    best_wb = None
    binding = None
    for alpha_num in range(24, 41):
        for beta_num in range(24, 81):
            for gamma_num in range(0, 17):
                alpha = Fraction(alpha_num, 16)
                beta = Fraction(beta_num, 16)
                gamma = Fraction(gamma_num, 8)
                if gamma > beta:  # envelope: Phi >= 0 needs g <= b
                    continue
                for tau_num in range(0, 9):
                    tau = Fraction(tau_num, 4)
                    ok = True
                    for name, options in menus.items():
                        if not any(
                            alpha * (-ds) + beta * (-db) + gamma * dg
                            + tau * dt >= f
                            for ds, db, dg, dt, f in options
                        ):
                            ok = False
                            break
                    if ok:
                        ratio = max(alpha, beta / 2)
                        if best_ratio is None or ratio < best_ratio:
                            best_ratio = ratio
                            best_wb = (alpha, beta, gamma, tau)
    print(f"best ratio: {best_ratio} = "
          f"{float(best_ratio) if best_ratio is not None else '-'} "
          f"at (alpha, beta, gamma) = {best_wb}")
    if best_wb is not None:
        alpha, beta, gamma, tau = best_wb
        for name, options in menus.items():
            best_opt = max(
                options,
                key=lambda o: alpha * (-o[0]) + beta * (-o[1]) + gamma * o[2]
                + tau * o[3] - o[4],
            )
            slack = (alpha * (-best_opt[0]) + beta * (-best_opt[1])
                     + gamma * best_opt[2] + tau * best_opt[3] - best_opt[4])
            print(f"  {name}: slack {slack} via {best_opt}")
    print(f"records: 18/11 = {float(Fraction(18, 11)):.5f}, "
          f"5/3 = {float(Fraction(5, 3)):.5f}")


if __name__ == "__main__":
    main()
