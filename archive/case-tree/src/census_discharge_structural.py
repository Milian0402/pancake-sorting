"""Structural census: free-pair boundaries vs Case-3 surpluses.

The 3/2 batching route's surviving gap is a discharging lemma: every
free-pair boundary (debt 2, verified constant in r) must be charged to
Case-3 good-join surpluses (+1 each), injectively. A necessary
condition is a density one: per game, C3 >= 2 * FPB.

This is a STRUCTURAL census of initial configurations, not a play
simulation. Along target order the stack decomposes into units (maximal
target-consecutive blocks, and free singletons). Junction types are read
off that decomposition:

  block|block, same orientation      -> good join (Case 3, surplus +1)
  block|block, opposite orientation  -> bad join (batched into a chain)
  maximal bad chain followed by an unformed partner pair -> FPB

Declared limits (do not overclaim from this instrument):
  * It measures the INITIAL structure. Real play reorders units, and
    route A's whole hope is that reordering converts boundaries into
    good joins. So a failing ratio here is not yet a refutation of the
    lemma; it locates where scheduling has to do the work.
  * "Good join = same orientation" is optimistic for the player: it
    ignores reachability (the two blocks must also present the right
    ends). Reachability only ever turns good joins into bad ones, so
    the C3 counts here are upper bounds and FPB counts lower bounds.
  * Therefore: C3 < 2*FPB here is strong evidence against a purely
    density-based discharge; C3 >= 2*FPB is necessary, not sufficient.

MEASURED OUTCOME (2026-08-19): THIS INSTRUMENT IS UNINFORMATIVE, kept
as a documented kill. A uniformly random permutation contains only
about 2 target-adjacencies in total (each of the n-1 target pairs is
stack-adjacent with probability 2/n), so the initial decomposition is
essentially all singletons: mean blocks ~1, mean C3 = 0, mean FPB = 0
at n = 50, 100, 200. Blocks are BUILT during play; the junction events
the discharge lemma is about therefore live entirely in mid-play
structure, which no census of initial configurations can see. The
handful of "C3 < 2*FPB" games here (31/18/10 of 2000) are small-count
noise, not evidence. A play simulator is required, as the original
spec (notebook/discharge-census-spec.md) demanded.

One thing the failure does establish: the adversary does not get to
choose the block structure the discharge argument operates on. That
structure is manufactured during play by the player's own chase order,
which is mildly encouraging for the scheduling route (route A) and
argues against expecting a purely density-based obstruction.

Run: PYTHONHASHSEED=0 python3 src/census_discharge_structural.py
"""

import random
import statistics
import sys


def units(stack):
    """Decompose into maximal target-consecutive runs.

    Returns a list of (lo, hi, orientation) over VALUE intervals in
    target order, orientation +1 upright (increasing top to bottom),
    -1 reversed, 0 for singletons.
    """
    n = len(stack)
    pos = [0] * n
    for i, v in enumerate(stack):
        pos[v] = i

    covered = [False] * n
    out = []
    v = 0
    while v < n:
        # extend the target-consecutive run starting at value v
        hi = v
        while hi + 1 < n and abs(pos[hi + 1] - pos[hi]) == 1:
            # direction must stay consistent within a run
            if hi > v:
                prev_dir = pos[hi] - pos[hi - 1]
                cur_dir = pos[hi + 1] - pos[hi]
                if prev_dir != cur_dir:
                    break
            hi += 1
        if hi > v:
            orient = 1 if pos[v + 1] > pos[v] else -1
        else:
            orient = 0
        out.append((v, hi, orient))
        for w in range(v, hi + 1):
            covered[w] = True
        v = hi + 1
    return out


def census(stack):
    us = units(stack)
    n = len(stack)

    def is_free_pair_start(idx):
        """Unit idx and idx+1 are both singletons forming an unformed
        partner pair (2t, 2t+1)."""
        if idx + 1 >= len(us):
            return False
        a, ha, oa = us[idx]
        b, hb, ob = us[idx + 1]
        if a != ha or b != hb:
            return False
        return a % 2 == 0 and b == a + 1

    c3 = 0
    fpb = 0
    chain_lengths = []

    i = 0
    while i < len(us) - 1:
        a = us[i]
        b = us[i + 1]
        a_block = a[0] != a[1]
        b_block = b[0] != b[1]
        if a_block and b_block:
            if a[2] == b[2]:
                c3 += 1
                i += 1
                continue
            # start of a bad chain: count consecutive bad block-block
            r = 0
            j = i
            while j < len(us) - 1:
                u, w = us[j], us[j + 1]
                if u[0] != u[1] and w[0] != w[1] and u[2] != w[2]:
                    r += 1
                    j += 1
                else:
                    break
            chain_lengths.append(r)
            # what follows the chain?
            if j < len(us) and is_free_pair_start(j + 1):
                fpb += 1
            i = j
            continue
        i += 1

    return {
        "n": n,
        "units": len(us),
        "blocks": sum(1 for u in us if u[0] != u[1]),
        "c3": c3,
        "fpb": fpb,
        "chains": len(chain_lengths),
        "max_chain": max(chain_lengths) if chain_lengths else 0,
        "ok": c3 >= 2 * fpb,
    }


def random_stack(n, rng):
    s = list(range(n))
    rng.shuffle(s)
    return s


def anti_oriented_ladder(n):
    """All partner pairs formed, adjacent blocks anti-oriented."""
    s = []
    for t in range(n // 2):
        a, b = 2 * t, 2 * t + 1
        s += [a, b] if t % 2 == 0 else [b, a]
    return s


def alternating_block_freepair(n):
    """Blocks and unformed partner pairs alternating in target order:
    the shape that maximizes free-pair boundaries."""
    d = n // 2
    formed, loose = [], []
    for t in range(d):
        a, b = 2 * t, 2 * t + 1
        if t % 2 == 0:
            formed.append([a, b] if (t // 2) % 2 == 0 else [b, a])
        else:
            loose.append((a, b))
    s = []
    for k, blk in enumerate(formed):
        s += blk
        if k < len(loose):
            s.append(loose[k][0])          # split the pair apart
    for a, b in loose:
        s.append(b)
    # repair into a permutation of 0..n-1 if anything was dropped
    seen = set(s)
    s += [v for v in range(n) if v not in seen]
    return s


def summarize(name, rows):
    ratios = [(r["c3"] / r["fpb"]) if r["fpb"] else float("inf") for r in rows]
    finite = [x for x in ratios if x != float("inf")]
    fails = [r for r in rows if not r["ok"]]
    print(f"{name}:")
    print(f"  games={len(rows)}  mean C3={statistics.mean(r['c3'] for r in rows):.1f}"
          f"  mean FPB={statistics.mean(r['fpb'] for r in rows):.1f}"
          f"  mean chains={statistics.mean(r['chains'] for r in rows):.1f}"
          f"  max chain r={max(r['max_chain'] for r in rows)}")
    if finite:
        print(f"  C3/FPB: mean={statistics.mean(finite):.2f}"
              f"  min={min(finite):.2f}  (inf in {len(ratios)-len(finite)} games)")
    else:
        print("  C3/FPB: FPB was zero in every game")
    print(f"  games with C3 < 2*FPB: {len(fails)} of {len(rows)}")


def main():
    rng = random.Random(20260819)
    print("== structural census: C3 (good joins) vs FPB (free-pair boundaries) ==\n")
    for n in (50, 100, 200):
        rows = [census(random_stack(n, rng)) for _ in range(2000)]
        summarize(f"random n={n} (2000 seeds)", rows)
        print()

    for n in (50, 100, 200):
        rows = [census(anti_oriented_ladder(n))]
        summarize(f"anti-oriented domino ladder n={n}", rows)
    print()
    for n in (50, 100, 200):
        rows = [census(alternating_block_freepair(n))]
        summarize(f"alternating block/free-pair n={n}", rows)


if __name__ == "__main__":
    sys.exit(main())
