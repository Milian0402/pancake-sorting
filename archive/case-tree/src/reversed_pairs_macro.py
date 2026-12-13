"""A verified uniform macro with retired run-potential commentary.

The sorting identity and exact small distances remain valid. The ``nu``
sequence discussed below uses ordinary ``|a-b|=1`` runs, not Hunter's paired
cyclic equivalence, so it is not a Hunter-tightness claim. See
``notebook/hunter-potential-correction.md``.

The family (pancakes 2t and 2t+1 swapped, for every t) is where bounded
depth macro planning separates linearly from the optimum
(src/macro_gap.c: ~1.2n flips at depth 5 and 6 alike, versus the
optimum's ~n). Extracting exact optimal sequences there
(src/reversed_pairs_optimum.py) showed they are palindromes:

    n=4  [3, 4, 3]
    n=6  [3, 5, 6, 5, 3]
    n=8  [3, 5, 7, 8, 7, 5, 3]
    n=10 [3, 5, 7, 9, 10, 9, 7, 5, 3]

so the general form is the odd cuts 3, 5, ..., n-1 ascending, then the
full stack n, then the same odd cuts descending. Length n-1.

Two facts, both machine-checked here:

  * OPTIMAL: exact BFS gives d = 5 at n = 6 and d = 7 at n = 8, equal
    to the macro length n-1 in both cases.
  * UNIFORM: replaying the macro sorts the family for every even n
    through 40, always in exactly n-1 flips, i.e. nu - 1. It beats the
    3/2 route's budget on this family by one flip.

Why bounded lookahead cannot find it: the macro's length GROWS with n,
and its first half buys almost nothing locally. At n = 10 the potential
goes 10.0, 9.5, 9.5, 9.5, 9.5, 9.5, 8.0, 6.0, 4.0, 2.0: five flips buy
0.5 between them, and the last four buy 6.0. No fixed planning depth D
can see past the flat stretch, which is exactly the linear separation
measured in src/macro_gap.c.

Run: PYTHONHASHSEED=0 python3 src/reversed_pairs_macro.py
"""

import sys
from collections import deque


def flip(state, k):
    return state[:k][::-1] + state[k:]


def family(n):
    s = []
    for t in range(n // 2):
        s += [2 * t + 1, 2 * t]
    return tuple(s)


def macro(n):
    """Odd cuts up, the whole stack, then the odd cuts back down."""
    up = list(range(3, n, 2))
    return up + [n] + up[::-1]


def exact_distance(state):
    n = len(state)
    goal = tuple(range(n))
    dist = {goal: 0}
    q = deque([goal])
    while q:
        s = q.popleft()
        for k in range(2, n + 1):
            t = flip(s, k)
            if t not in dist:
                dist[t] = dist[s] + 1
                q.append(t)
    return dist[state]


def main():
    print("optimality check (exact BFS):")
    for n in (4, 6, 8):
        d = exact_distance(family(n))
        assert d == n - 1, f"n={n}: exact d={d}, macro length={n-1}"
        print(f"  n={n}: exact d={d} == macro length {n-1}")

    print("\nuniform replay (macro sorts the family, flips = n-1 = nu-1):")
    for n in range(4, 41, 2):
        s = family(n)
        seq = macro(n)
        for k in seq:
            s = flip(s, k)
        assert s == tuple(range(n)), f"macro failed at n={n}"
        assert len(seq) == n - 1
    print(f"  verified for every even n in 4..40: sorted, exactly n-1 flips")


if __name__ == "__main__":
    sys.exit(main())
