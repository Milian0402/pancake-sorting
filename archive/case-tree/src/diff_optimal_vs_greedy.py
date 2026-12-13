"""RETIRED run-potential diagnostic preserved for historical reproduction.

The ``nu`` used here counts ordinary ``|a-b|=1`` runs, not Hunter's paired
cyclic equivalence. Its potential comparisons do not support the current 3/2
route. See ``notebook/hunter-potential-correction.md``.

Diff optimal play against the greedy player on the proxy's worst witnesses.

src/constructive_gap.c showed the greedy player's potential constant
grows (flips <= nu + 3.5 by n = 11) while the exact optimum stays at
nu + 0.5. This prints both traces side by side on the worst-C
witnesses so the missing maneuver can be named: at each step it shows
the flip taken, the resulting potential nu = 1.5S + 2B, and the
adjacency count, so a move that spends potential now to gain more later
is visible as a step where nu rises or stalls under optimal play.

Run: PYTHONHASHSEED=0 python3 src/diff_optimal_vs_greedy.py
"""

import sys
from collections import deque

sys.path.insert(0, "src")
from census_discharge_play import (           # noqa: E402
    adjacencies, flip, is_adj, nu, play,
)


def bfs_all(n):
    """Exact distance to the identity for every permutation of size n."""
    start = tuple(range(n))
    dist = {start: 0}
    q = deque([start])
    while q:
        s = q.popleft()
        d = dist[s] + 1
        for k in range(2, n + 1):
            t = s[:k][::-1] + s[k:]
            if t not in dist:
                dist[t] = d
                q.append(t)
    return dist


def optimal_trace(state, dist):
    """One optimal path: always step to a strictly closer neighbour."""
    n = len(state)
    s = tuple(state)
    steps = []
    while dist[s] > 0:
        for k in range(2, n + 1):
            t = s[:k][::-1] + s[k:]
            if dist[t] == dist[s] - 1:
                steps.append((k, t))
                s = t
                break
        else:
            raise RuntimeError("no descending neighbour")
    return steps


def greedy_trace(state):
    """Replay the greedy player, recording each flip it takes."""
    n = len(state)
    stack = list(state)
    steps = []

    def snap(k):
        steps.append((k, tuple(stack)))

    while adjacencies(stack) < n - 1:
        pos = [0] * n
        for i, v in enumerate(stack):
            pos[v] = i
        t = stack[0]
        best_p = None
        for u in (t - 1, t + 1):
            if not (0 <= u < n):
                continue
            p = pos[u]
            if p < 2:
                continue
            created = 1 if is_adj(stack[0], stack[p]) else 0
            destroyed = 1 if is_adj(stack[p - 1], stack[p]) else 0
            if created - destroyed == 1 and (best_p is None or p < best_p):
                best_p = p
        if best_p is not None:
            flip(stack, best_p)
            snap(best_p)
            continue

        def probe_at(k, i):
            return stack[k - 1 - i] if i < k else stack[i]

        best = None
        for k in range(2, n + 1):
            net_first = (is_adj(stack[0], stack[k]) - is_adj(stack[k - 1], stack[k])
                         ) if k < n else 0
            head = stack[k - 1]
            for u in (head - 1, head + 1):
                if not (0 <= u < n):
                    continue
                pu = pos[u]
                p = k - 1 - pu if pu < k else pu
                if p < 2:
                    continue
                net = net_first + (is_adj(head, probe_at(k, p))
                                   - is_adj(probe_at(k, p - 1), probe_at(k, p)))
                if net >= 1:
                    cand = (-net, k, p)
                    if best is None or cand < best:
                        best = cand
        if best is not None:
            _, k, p = best
            flip(stack, k)
            snap(k)
            flip(stack, p)
            snap(p)
            continue

        j = max(i for i in range(n) if stack[i] != i)
        p = stack.index(j)
        if p != 0:
            flip(stack, p + 1)
            snap(p + 1)
        flip(stack, j + 1)
        snap(j + 1)

    if stack[0] != 0:
        flip(stack, n)
        snap(n)
    return steps


def show(name, state, steps):
    print(f"  {name}: {len(steps)} flips")
    cur = list(state)
    print(f"    start            nu={nu(cur):5.1f}  adj={adjacencies(cur)}   {cur}")
    for i, (k, st) in enumerate(steps, 1):
        cur = list(st)
        print(f"    {i:2d}. flip({k:2d})     nu={nu(cur):5.1f}  adj={adjacencies(cur)}   {cur}")


def main():
    witnesses = [
        (8, [0, 1, 4, 3, 6, 7, 2, 5]),
        (9, [0, 4, 7, 6, 2, 1, 8, 3, 5]),
    ]
    for n, w in witnesses:
        print(f"=== n={n} worst-C witness {w} ===")
        dist = bfs_all(n)
        d = dist[tuple(w)]
        g = play(list(w))[0]
        print(f"  optimal d={d}   greedy flips={g}   nu(start)={nu(w):.1f}"
              f"   greedy excess over nu = {g - nu(w):.1f}")
        show("optimal", w, optimal_trace(w, dist))
        show("greedy ", w, greedy_trace(w))
        print()


if __name__ == "__main__":
    main()
