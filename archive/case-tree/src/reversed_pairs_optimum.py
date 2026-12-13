"""RETIRED potential framing; retained exact paths for a concrete family.

The ``nu`` here counts ordinary ``|a-b|=1`` runs, not Hunter's paired cyclic
equivalence. Exact distances and paths remain valid, but the potential
comparison is historical only. See ``notebook/hunter-potential-correction.md``.

What does optimal play know on the all-reversed-pairs family?

src/macro_gap.c showed a linear separation there: a bounded-depth macro
planner needs about 1.2n flips (identical at depth 5 and 6) while the
exhaustive sweep proves the optimum needs at most nu + 0.5 = n + 0.5.
This extracts exact optimal sequences on the family by meet-in-the-
middle BFS and prints the structure of each step, so any global
invariant or periodic macro the planner cannot see becomes readable.

Family: pancake 2t and 2t+1 swapped, for every t. nu = n exactly
(S = 0, B = n/2).

Run: PYTHONHASHSEED=0 python3 src/reversed_pairs_optimum.py
"""

import sys
from collections import deque


def is_adj(a, b):
    return abs(a - b) == 1


def runs(state):
    out, cur = [], [state[0]]
    for i in range(1, len(state)):
        if is_adj(state[i - 1], state[i]):
            cur.append(state[i])
        else:
            out.append(cur)
            cur = [state[i]]
    out.append(cur)
    return out


def nu(state):
    r = runs(state)
    S = sum(1 for x in r if len(x) == 1)
    B = sum(1 for x in r if len(x) >= 2)
    return 1.5 * S + 2 * B


def flip(state, k):
    return state[:k][::-1] + state[k:]


def family(n):
    s = []
    for t in range(n // 2):
        s += [2 * t + 1, 2 * t]
    return tuple(s)


def bidirectional(start, goal, cap=9):
    """Meet in the middle; returns an optimal flip sequence."""
    n = len(start)
    if start == goal:
        return []
    fwd = {start: []}
    bwd = {goal: []}
    ff, bb = deque([start]), deque([goal])
    for _ in range(cap):
        # expand the smaller frontier
        if len(ff) <= len(bb):
            for _ in range(len(ff)):
                s = ff.popleft()
                for k in range(2, n + 1):
                    t = flip(s, k)
                    if t in fwd:
                        continue
                    fwd[t] = fwd[s] + [k]
                    if t in bwd:
                        return fwd[t] + list(reversed(bwd[t]))
                    ff.append(t)
        else:
            for _ in range(len(bb)):
                s = bb.popleft()
                for k in range(2, n + 1):
                    t = flip(s, k)
                    if t in bwd:
                        continue
                    bwd[t] = bwd[s] + [k]
                    if t in fwd:
                        return fwd[t] + list(reversed(bwd[t]))
                    bb.append(t)
    raise RuntimeError("no meeting within cap")


def show(n):
    start = family(n)
    goal = tuple(range(n))
    seq = bidirectional(start, goal)
    print(f"=== n={n}  start={list(start)}  nu={nu(start):.1f}"
          f"  optimal flips={len(seq)}  (nu + {len(seq) - nu(start):.1f})")
    cur = start
    print(f"    start          nu={nu(cur):5.1f}  runs={[len(r) for r in runs(cur)]}"
          f"  {list(cur)}")
    for i, k in enumerate(seq, 1):
        cur = flip(cur, k)
        print(f"    {i:2d}. flip({k:2d})   nu={nu(cur):5.1f}"
              f"  runs={[len(r) for r in runs(cur)]}  {list(cur)}")
    assert cur == goal
    print(f"    flip sequence: {seq}")
    print()


def main():
    for n in (4, 6, 8, 10):
        show(n)


if __name__ == "__main__":
    sys.exit(main())
