"""Play census: surplus merges vs debt merges, measured during real play.

The structural census (src/census_discharge_structural.py) was killed:
a random permutation starts with almost no block structure, so the
junction events the discharge lemma is about only exist mid-play. This
plays actual games.

Player (my own derivation, NOT a faithful port of Hunter's four cases;
stated plainly so nothing here is mistaken for his analysis):

  The top element t can always be merged with a target-neighbour u by a
  single flip: with u at position p, flip(p) reverses positions 0..p-1,
  which lands t at p-1 directly above u. That flip creates the
  adjacency (t, u) and destroys the pair that sat at (p-1, p).

  * SURPLUS MERGE (1 flip): the destroyed pair was already a
    breakpoint, so the flip nets one new adjacency for one flip. This
    is the good join, the Case-3 analogue: cost 1, potential drop 2 for
    a block-block merge.
  * DEBT MERGE (2 flips): both of t's target-neighbours sit where the
    merge would destroy an existing adjacency (u buried, or the wrong
    end of u's block facing up). The player first repositions with one
    flip to expose a different element, then merges. This is the
    wrong-end situation the 3/2 route batches.

The player picks, at each step, a surplus merge when one exists
(deterministic tie-break: smallest p), otherwise the repositioning flip
whose follow-up merge is cleanest (full scan, deterministic tie-break).
No batching macro is played: this measures the BASELINE density of
surplus vs debt events, which is the quantity the discharge lemma needs
(each debt event must be charged to surplus events). Batching can only
reduce the cost of consecutive debt events, never create debt.

Honest reading of the output:
  * flips/n here is an EMPIRICAL average for this greedy player. It is
    not a proof, not a worst case, and not a record claim.
  * The density question is surplus_merges >= 2 * debt_merges per game.

Correctness discipline: every game asserts the stack ends sorted, every
flip is a real prefix reversal, and the adjacency count is recomputed
from the stack (never incrementally trusted).

Run: PYTHONHASHSEED=0 python3 src/census_discharge_play.py
"""

import random
import statistics
import sys


def is_adj(a, b):
    return abs(a - b) == 1


def runs(stack):
    """Maximal target-consecutive runs; returns list of lengths."""
    out = []
    cur = 1
    for i in range(len(stack) - 1):
        if is_adj(stack[i], stack[i + 1]):
            cur += 1
        else:
            out.append(cur)
            cur = 1
    out.append(cur)
    return out


def nu(stack):
    lens = runs(stack)
    S = sum(1 for L in lens if L == 1)
    B = sum(1 for L in lens if L >= 2)
    return 1.5 * S + 2 * B


def adjacencies(stack):
    return sum(1 for i in range(len(stack) - 1) if is_adj(stack[i], stack[i + 1]))


def flip(stack, k):
    stack[:k] = stack[:k][::-1]


def merge_gain(stack, p):
    """Net adjacency change of flip(p): creates (stack[0], stack[p]),
    destroys the pair currently at (p-1, p)."""
    created = 1 if is_adj(stack[0], stack[p]) else 0
    destroyed = 1 if is_adj(stack[p - 1], stack[p]) else 0
    return created - destroyed


def play(stack, collect=None):
    """Sort the stack; return (flips, surplus_merges, debt_merges).

    Every accepted move strictly increases the adjacency count, so the
    loop terminates in at most n-1 moves. If no progressing move of
    length 1 or 2 exists the player raises rather than spinning: that
    state would itself be a finding.
    """
    n = len(stack)
    stack = list(stack)
    flips = surplus = debt = stuck = 0

    while adjacencies(stack) < n - 1:
        assert flips <= 6 * n, "player exceeded its flip guard"
        pos = [0] * n
        for i, v in enumerate(stack):
            pos[v] = i
        t = stack[0]

        # --- one-flip surplus merge of the current top -------------
        best_p = None
        for u in (t - 1, t + 1):
            if not (0 <= u < n):
                continue
            p = pos[u]
            if p < 2:                     # 0 = itself, 1 = already adjacent
                continue
            if merge_gain(stack, p) == 1:
                if best_p is None or p < best_p:
                    best_p = p
        if best_p is not None:
            flip(stack, best_p)
            flips += 1
            surplus += 1
            continue

        # --- two-flip merge: reposition, then merge -----------------
        # Evaluated in O(1) per candidate against the un-flipped stack.
        def probe_at(k, i):
            return stack[k - 1 - i] if i < k else stack[i]

        best = None
        for k in range(2, n + 1):
            if k < n:
                net_first = is_adj(stack[0], stack[k]) - is_adj(stack[k - 1], stack[k])
            else:
                net_first = 0
            head = stack[k - 1]
            for u in (head - 1, head + 1):
                if not (0 <= u < n):
                    continue
                pu = pos[u]
                p = k - 1 - pu if pu < k else pu
                if p < 2:
                    continue
                net_second = is_adj(head, probe_at(k, p)) - is_adj(
                    probe_at(k, p - 1), probe_at(k, p))
                net = net_first + net_second
                if net >= 1:
                    cand = (-net, k, p)
                    if best is None or cand < best:
                        best = cand
        if best is not None:
            _, k, p = best
            before = adjacencies(stack)
            flip(stack, k)
            flip(stack, p)
            assert adjacencies(stack) > before, "two-flip move did not progress"
            flips += 2
            debt += 1
            continue

        # --- stuck: no progressing 1- or 2-flip move exists ---------
        # This is the genuine wrong-end situation (e.g. two blocks both
        # anti-oriented). Fall back to the classical placement step,
        # which always applies and always extends the sorted suffix.
        j = max(i for i in range(n) if stack[i] != i)
        p = stack.index(j)
        if p != 0:
            flip(stack, p + 1)
            flips += 1
        flip(stack, j + 1)
        flips += 1
        stuck += 1

    if stack[0] != 0:
        flip(stack, n)
        flips += 1
    assert stack == sorted(stack), "player did not sort the stack"
    if collect is not None:
        collect.append((flips, surplus, debt, stuck))
    return flips, surplus, debt, stuck


def anti_oriented_ladder(n):
    s = []
    for t in range(n // 2):
        a, b = 2 * t, 2 * t + 1
        s += [a, b] if t % 2 == 0 else [b, a]
    return s


def report(name, games):
    fl = [g[0] for g in games]
    su = [g[1] for g in games]
    de = [g[2] for g in games]
    n = games[0][3]
    ratios = [(s / d) if d else float("inf") for s, d in zip(su, de)]
    finite = [r for r in ratios if r != float("inf")]
    fails = sum(1 for s, d in zip(su, de) if s < 2 * d)
    print(f"{name}")
    print(f"  games={len(games)}  flips/n: mean={statistics.mean(fl)/n:.3f}"
          f"  max={max(fl)/n:.3f}")
    print(f"  surplus merges: mean={statistics.mean(su):.1f}"
          f"   debt merges: mean={statistics.mean(de):.1f}")
    if finite:
        print(f"  surplus/debt: mean={statistics.mean(finite):.2f}"
              f"  min={min(finite):.2f}")
    print(f"  games with surplus < 2*debt: {fails} of {len(games)}")
    print(f"  classical-fallback (stuck) events: mean={statistics.mean(g[4] for g in games):.2f}")


def main():
    rng = random.Random(20260819)
    print("== play census: surplus vs debt merges (greedy, no batching) ==\n")
    plan = [(50, 400), (100, 200), (200, 60)]
    for n, trials in plan:
        games = []
        for _ in range(trials):
            s = list(range(n))
            rng.shuffle(s)
            f, su, de, st = play(s)
            games.append((f, su, de, n, st))
        report(f"random n={n} ({trials} games)", games)
        print()

    for n in (50, 100, 200):
        f, su, de, st = play(anti_oriented_ladder(n))
        report(f"anti-oriented domino ladder n={n}", [(f, su, de, n, st)])
    print()


if __name__ == "__main__":
    sys.exit(main())
