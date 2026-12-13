"""What does optimal play do on the induction step's residue family?

src/split_pair_step_check.c isolated the failures of the split-pair
induction step to one family: an otherwise all-block stack with a
single partner pair split into two ISOLATED SINGLETONS separated by
blocks (16 members at n = 8, all with nu = 9). There the local step
cannot pay: forming the pair into a new block drops nu by 3 and raises
it by 2, net 1, against a cost of 3.

This computes exact optimal play on every member and asks what it does
instead, in particular whether it DEFERS the split pair and works on
the blocks first, and whether one uniform rule covers the family.

Run: PYTHONHASHSEED=0 python3 src/residue_family_probe.py
"""

import sys
from collections import deque
from itertools import permutations


def flip(state, k):
    return state[:k][::-1] + state[k:]


def is_adj(a, b):
    return abs(a - b) == 1


def runs_of(state):
    out, cur = [], [state[0]]
    for i in range(1, len(state)):
        if is_adj(state[i - 1], state[i]):
            cur.append(state[i])
        else:
            out.append(cur)
            cur = [state[i]]
    out.append(cur)
    return out


def hunter(state):
    """(S, B, nu) under Hunter's definitions."""
    run_of = {}
    for i, run in enumerate(runs_of(state)):
        for v in run:
            run_of[v] = i
    S = sum(1 for v in state if run_of[v] != run_of[v ^ 1])
    paired = {run_of[v] for v in range(0, len(state), 2)
              if run_of[v] == run_of[v + 1]}
    B = len(paired)
    return S, B, 1.5 * S + 2 * B


def bfs(n):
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
    return dist


def optimal_path(state, dist):
    n = len(state)
    s, steps = state, []
    while dist[s] > 0:
        for k in range(2, n + 1):
            t = flip(s, k)
            if dist[t] == dist[s] - 1:
                steps.append(k)
                s = t
                break
    return steps


def residue_members(n):
    """Otherwise-all-block stacks with one pair split into two lone
    singletons. Found by the definition, not hard-coded."""
    out = []
    for perm in permutations(range(n)):
        S, B, _ = hunter(perm)
        if S != 2:
            continue
        rs = runs_of(perm)
        singles = [r for r in rs if len(r) == 1]
        if len(singles) != 2:
            continue
        # the two free pancakes are exactly the two lone singletons
        free = {v for v in perm if v != (v ^ 1) and
                any(v in r and len(r) == 1 for r in rs)}
        if len(free) != 2:
            continue
        a, b = sorted(free)
        if b != a + 1 or a % 2 != 0:
            continue
        # every other pair is a formed block
        if any(len(r) == 1 for r in rs if r[0] not in free):
            continue
        out.append(tuple(perm))
    return out


def classify_first_flip(state, k):
    """What does this flip accomplish?"""
    before = hunter(state)
    after = hunter(flip(state, k))
    dS, dB = after[0] - before[0], after[1] - before[1]
    if dS <= -2 and dB == 0:
        return "absorbs the pair into a block"
    if dS <= -2 and dB > 0:
        return "forms the pair as a new block"
    if dS == 0 and dB < 0:
        return "consolidates blocks (defers the pair)"
    if dS == 0 and dB == 0:
        return "setup, no potential change"
    if dS < 0 and dB == 0:
        return "absorbs one singleton into a block"
    return f"other (dS={dS}, dB={dB})"


def main():
    n = 8
    print(f"n={n}: computing exact distances ...")
    dist = bfs(n)
    members = residue_members(n)
    print(f"residue family members found: {len(members)}\n")

    tally = {}
    for st in members:
        S, B, nu = hunter(st)
        d = dist[st]
        path = optimal_path(st, dist)
        first = classify_first_flip(st, path[0])
        tally[first] = tally.get(first, 0) + 1
        print(f"  {list(st)}  S={S} B={B} nu={nu:.1f} d={d} (nu-d={nu-d:.1f})")
        print(f"      optimal {path}   first flip: {first}")

    print("\nwhat optimal play does first, across the family:")
    for k, v in sorted(tally.items(), key=lambda x: -x[1]):
        print(f"  {v:3d}  {k}")


if __name__ == "__main__":
    sys.exit(main())
