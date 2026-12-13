"""RETIRED potential classification; retained concrete word identity.

This file's ``nu`` counts ordinary ``|a-b|=1`` runs, not Hunter's paired
cyclic equivalence. The six-flip shuttle identity below remains valid, but the
claims that this is Hunter's tight family or that it pays Hunter's potential
are withdrawn. See ``notebook/hunter-potential-correction.md``.

Historical closed form for the shuttle macro on the proxy two-run tight family.

The tight set (permutations attaining d = nu + 0.5, the only ones that
bind the 3/2 route's inequality) is entirely of the shape `0` followed
by maximal DESCENDING runs. Its two-run members are

    T(a, b) = 0, a, a-1, ..., 1, n-1, n-2, ..., a+1

with run lengths a and b, a + b = n - 1. Reading the optimal sequences
extracted in src/macro_generalization.py:

    n=7  a=3 b=3  [7, 5, 7, 5, 7, 3]
    n=8  a=3 b=4  [8, 6, 8, 6, 8, 3]
    n=8  a=4 b=3  [8, 6, 8, 5, 8, 4]
    n=10 a=6 b=3  [10, 8, 10, 5, 10, 6]

the parameters resolve to a single formula:

    SHUTTLE(a, b) = [n, n-2, n, b+2, n, a],      n = a + b + 1.

LEMMA (verified below). For all a, b >= 2, the six flips SHUTTLE(a, b)
sort T(a, b). Since T(a, b) has S = 1 and B = 2, its potential is
nu = 1.5 + 4 = 5.5 and the cost is exactly nu + 0.5, independent of n.

Two consequences worth stating. First, these instances cost a CONSTANT
six flips however large n is, which is why the tight set's two-run half
all had d = 6. Second, the macro uses the full-stack flip three times,
so it is unreachable by any bounded-window analysis, which is exactly
the separation measured in src/macro_gap.c.

Run: PYTHONHASHSEED=0 python3 src/shuttle_macro_lemma.py
"""

import sys
from collections import deque


def flip(state, k):
    return state[:k][::-1] + state[k:]


def T(a, b):
    """0, then a descending run of length a, then one of length b."""
    n = a + b + 1
    return tuple([0] + list(range(a, 0, -1)) + list(range(n - 1, a, -1)))


def shuttle(a, b):
    n = a + b + 1
    return [n, n - 2, n, b + 2, n, a]


def nu(state):
    n = len(state)
    S = B = 0
    i = 0
    while i < n:
        j = i
        while j + 1 < n and abs(state[j + 1] - state[j]) == 1:
            j += 1
        if j == i:
            S += 1
        else:
            B += 1
        i = j + 1
    return 1.5 * S + 2 * B


def exact_distance(state, cap=8):
    """Meet-in-the-middle exact distance, used only as a spot check."""
    n = len(state)
    goal = tuple(range(n))
    if state == goal:
        return 0
    fwd, bwd = {state: 0}, {goal: 0}
    ff, bb = deque([state]), deque([goal])
    for _ in range(cap):
        if len(ff) <= len(bb):
            for _ in range(len(ff)):
                s = ff.popleft()
                for k in range(2, n + 1):
                    t = flip(s, k)
                    if t in fwd:
                        continue
                    fwd[t] = fwd[s] + 1
                    if t in bwd:
                        return fwd[t] + bwd[t]
                    ff.append(t)
        else:
            for _ in range(len(bb)):
                s = bb.popleft()
                for k in range(2, n + 1):
                    t = flip(s, k)
                    if t in bwd:
                        continue
                    bwd[t] = bwd[s] + 1
                    if t in fwd:
                        return fwd[t] + bwd[t]
                    bb.append(t)
    return None


def main():
    print("LEMMA: SHUTTLE(a,b) = [n, n-2, n, b+2, n, a] sorts T(a,b), n = a+b+1")
    print("verifying by replay for all a, b >= 2 with n <= 40 ...")
    checked = 0
    for n in range(5, 41):
        for a in range(2, n - 2):
            b = n - 1 - a
            if b < 2:
                continue
            st = T(a, b)
            assert len(set(st)) == n, f"T({a},{b}) is not a permutation"
            out = st
            for k in shuttle(a, b):
                out = flip(out, k)
            assert out == tuple(range(n)), \
                f"SHUTTLE failed on T({a},{b}) at n={n}: got {out}"
            assert abs(nu(st) - 5.5) < 1e-9, f"nu(T({a},{b})) = {nu(st)}, expected 5.5"
            checked += 1
    print(f"  verified: {checked} instances, all sorted in exactly 6 flips,")
    print(f"  all with nu = 5.5, so cost = nu + 0.5 for every one of them.")

    print("\noptimality spot check (exact meet-in-the-middle distance):")
    for (a, b) in [(2, 2), (3, 3), (3, 4), (4, 3), (5, 3), (4, 5), (6, 3)]:
        st = T(a, b)
        d = exact_distance(st)
        n = a + b + 1
        mark = "optimal" if d == 6 else f"macro is {6 - d} above optimal"
        print(f"  T({a},{b}) at n={n}: exact d={d}, macro=6   {mark}")


if __name__ == "__main__":
    sys.exit(main())
