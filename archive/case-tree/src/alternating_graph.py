"""The alternating (breakpoint) graph of a signed stack under prefix reversal.

Atoms 1..r are signed blocks; the target is cyclic (head of i is adjacent to
the tail of i+1, and of r to the tail of 1). Each atom has a top node and a
bottom node in the stack. Gray edges join target-adjacent ends; black edges
join the bottom node of position j to the top node of position j+1. The top
node of position 1 and the bottom node of position r have no black edge, so
the graph is one alternating path (from the top node) plus cycles.

Replays the rules of notebook/alternating-graph.md:

* a flip at cut k < r trades the black edge below position k for one from
  the old top node; it lowers the cycle count when that edge lay on a cycle,
  raises it when the path met the edge from its top end first ("up"), and
  keeps it otherwise;
* after a flip, a path edge is up exactly when it was up, toggled once for
  lying inside the reversed prefix and once for being traversed the other
  way;
* on stacks whose graph is a single path, the state is a sequence of
  (gap, up/down) pairs with explicit update rules;
* exact cyclic distances for every signed stack of at most R atoms.

Usage: python3 src/alternating_graph.py [--write] [R]
"""
from __future__ import annotations

import itertools
import json
import random
import sys
from collections import Counter, deque
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SUMMARY = ROOT / 'data' / 'unit_game' / 'alternating_graph_summary.json'


def nodes_of(stack):
    """(top node, bottom node) of each position; +i has its tail on top."""
    return [((abs(a), 't'), (abs(a), 'h')) if a > 0 else ((abs(a), 'h'), (abs(a), 't'))
            for a in stack]


def gray(r):
    g = {}
    for i in range(1, r + 1):
        j = i % r + 1
        g[(i, 'h')] = (j, 't')
        g[(j, 't')] = (i, 'h')
    return g


def black(stack):
    nd, b = nodes_of(stack), {}
    for j in range(len(stack) - 1):
        u, v = nd[j][1], nd[j + 1][0]
        b[u], b[v] = v, u
    return b


def structure(stack):
    """The path from the top node (list of nodes) and the cycles."""
    g, b, nd = gray(len(stack)), black(stack), nodes_of(stack)
    path, cur, use_gray = [nd[0][0]], nd[0][0], True
    while True:
        nxt = g[cur] if use_gray else b.get(cur)
        if nxt is None:
            break
        path.append(nxt)
        cur, use_gray = nxt, not use_gray
    seen, cycles = set(path), []
    for start in g:
        if start in seen:
            continue
        cyc, cur, use_gray = [start], start, True
        seen.add(start)
        while True:
            nxt = g[cur] if use_gray else b[cur]
            use_gray = not use_gray
            if nxt == start:
                break
            cyc.append(nxt)
            seen.add(nxt)
            cur = nxt
        cycles.append(cyc)
    return path, cycles


def flip(stack, k):
    return [-a for a in reversed(stack[:k])] + list(stack[k:])


def node_positions(stack):
    p = {}
    for j, (t, bt) in enumerate(nodes_of(stack)):
        p[t], p[bt] = (j, 'top'), (j, 'bottom')
    return p


def path_statuses(stack, path):
    p = node_positions(stack)
    return {frozenset((x, y)): ('up' if p[x][1] == 'top' else 'down')
            for x, y in zip(path[1::2], path[2::2])}


def predicted_cycle_change(stack, k):
    path, _ = structure(stack)
    nd = nodes_of(stack)
    bk, tk1 = nd[k - 1][1], nd[k][0]
    if bk not in path:
        return -1
    return 1 if path.index(tk1) < path.index(bk) else 0


def gap_sequence(stack):
    """For a stack whose graph is one path (no cycles, so no adjacencies): the
    black edges in path order as (gap, status), gap j joining positions j, j+1."""
    path, cycles = structure(stack)
    if cycles:
        return None
    p = node_positions(stack)
    return [(min(p[x][0], p[y][0]) + 1, 'up' if p[x][1] == 'top' else 'down')
            for x, y in zip(path[1::2], path[2::2])]


def gap_update(seq, k):
    """Abstract effect of a flip at gap k on a gap sequence. Returns the new
    sequence, or 'closing' when the cut edge is up but not first."""
    def other(s):
        return 'up' if s == 'down' else 'down'
    j = [g for g, _ in seq].index(k)
    ren = (lambda g: k - g if g < k else g)
    if seq[j][1] == 'up':
        if j:
            return 'closing'
        return [(ren(g), other(s) if g < k else s) for g, s in seq[1:]]
    new = [(ren(g), s if g < k else other(s)) for g, s in reversed(seq[:j])]
    new.append((k, 'down'))
    new += [(ren(g), other(s) if g < k else s) for g, s in seq[j + 1:]]
    return new


def check_rules(trials=4000, seed=1):
    rng = random.Random(seed)
    c = Counter()
    for _ in range(trials):
        r = rng.randint(2, 9)
        stack = [a if rng.random() < 0.5 else -a for a in rng.sample(range(1, r + 1), r)]
        path, cycles = structure(stack)
        old = path_statuses(stack, path)
        pos = node_positions(stack)
        seq = gap_sequence(stack)
        for k in range(1, r):
            new = flip(stack, k)
            p2, c2 = structure(new)
            c['flips'] += 1
            if len(c2) - len(cycles) != predicted_cycle_change(stack, k):
                c['cycle-change violations'] += 1
            for e, s in path_statuses(new, p2).items():
                if e not in old:
                    continue
                u, v = tuple(e)
                inside = max(pos[u][0], pos[v][0]) < k
                turned = (path.index(u) < path.index(v)) != (p2.index(u) < p2.index(v))
                c['status checks'] += 1
                if (old[e] if inside == turned else ('up' if old[e] == 'down' else 'down')) != s:
                    c['status violations'] += 1
            if seq is not None and len(seq) == r - 1:
                pred = gap_update(seq, k)
                if pred == 'closing':
                    continue
                p3 = node_positions(new)
                real = [(min(p3[x][0], p3[y][0]) + 1, 'up' if p3[x][1] == 'top' else 'down')
                        for x, y in zip(p2[1::2], p2[2::2])]
                c['gap-sequence checks'] += 1
                if real != pred:
                    c['gap-sequence violations'] += 1
    return dict(sorted(c.items()))


def adjacencies(s, r):
    return sum(1 for i in range(r - 1)
               if (s[i] > 0 and s[i + 1] > 0 and s[i] % r + 1 == s[i + 1])
               or (s[i] < 0 and s[i + 1] < 0 and (-s[i + 1]) % r + 1 == -s[i]))


def is_one_run(s, r):
    for t in (list(s), [-a for a in reversed(s)]):
        if all(a > 0 for a in t) and all(t[i] % r + 1 == t[i + 1] for i in range(r - 1)):
            return True
    return False


def exact_table(r):
    """Exact distance to one cyclic run (either orientation) for every signed
    stack of r atoms, against the cycle bound (bonds needed + nontrivial cycles)."""
    states = [tuple(p * s for p, s in zip(perm, signs))
              for perm in itertools.permutations(range(1, r + 1))
              for signs in itertools.product((1, -1), repeat=r)]
    dist, dq = {}, deque()
    for s in states:
        if is_one_run(s, r):
            dist[s] = 0
            dq.append(s)
    while dq:
        s = dq.popleft()
        for k in range(1, r + 1):
            t = tuple(flip(s, k))
            if t not in dist:
                dist[t] = dist[s] + 1
                dq.append(t)
    excess = Counter()
    for s in states:
        if dist[s] == 0:
            continue
        _, cycles = structure(list(s))
        base = (r - 1 - adjacencies(s, r)) + sum(1 for c in cycles if len(c) > 2)
        excess[dist[s] - base] += 1
    minus_identity = tuple(-a for a in range(1, r + 1))
    return dict(atoms=r, stacks=len(states), diameter=max(dist.values()),
                distance_of_minus_identity=dist[minus_identity],
                excess_over_cycle_bound={str(k): v for k, v in sorted(excess.items())})


def main():
    R = int(next((a for a in sys.argv[1:] if a.isdigit()), 6))
    out = dict(description=(
        "Replay of the alternating-graph rules of notebook/alternating-graph.md on random signed "
        "stacks, and exact cyclic distances for every signed stack of up to R atoms. Regenerate "
        "with python3 src/alternating_graph.py --write 6."),
        rules=check_rules(), exact=[exact_table(r) for r in range(3, R + 1)])
    if '--write' in sys.argv:
        SUMMARY.write_text(json.dumps(out, indent=1) + '\n')
    print(json.dumps(out, indent=1))
    return out


if __name__ == '__main__':
    main()
