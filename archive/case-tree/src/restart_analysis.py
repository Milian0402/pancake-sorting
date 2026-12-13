"""Random restarts in the run game (notebook/gap-potential.md, sections 11 and 12).

A restart is a wasted flip at a run boundary; the glue after it brings a run to the top.

    python3 src/restart_analysis.py concentration N TRIALS SEED STEPS
        m times the largest probability that one run is brought up at glue 1..STEPS after a
        uniform restart (among the m restarts followed by a glue) and uniform glue choices.
    python3 src/restart_analysis.py pairing STACK_NAME [RUN_GAME]
        at the stuck positions of a play of the random-restart player (mode 13, seed 1001) on a
        stored stack, every restart and glue option: whether the first junction presentation is
        natural or stalled, whether its partner run was untouched by both flips, and whether the
        two restarts with the same target and lifted bottoms y + 1, y - 1 give opposite outcomes.
    python3 src/restart_analysis.py mixing STACK_NAME RUN_GAME [MODE]
        section 15: at every junction presentation in 8 plays (seeds 1001..1008), whether a
        wasted flip had moved the junction's state since it appeared, and the outcome.
    python3 src/restart_analysis.py stallcount STACK_NAME RUN_GAME [MODE]
        section 18: how many times each junction stalls before it is glued.
"""
from __future__ import annotations

import json
import random
import subprocess
import sys
from collections import Counter, defaultdict
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def tadj(a, b, n):
    return (a - b) % n in (1, n - 1)


def runs(S, n):
    R, cur = [], [S[0]]
    for a, b in zip(S, S[1:]):
        if tadj(a, b, n):
            cur.append(b)
        else:
            R.append(cur)
            cur = [b]
    R.append(cur)
    return R


def options(S, n):
    top, pos, x, out = set(runs(S, n)[0]), {v: i for i, v in enumerate(S)}, S[0], []
    for y in ((x + 1) % n, (x - 1) % n):
        k = pos[y]
        if y not in top and k > 0 and not tadj(S[k - 1], y, n) and k not in out:
            out.append(k)
    return out


def flip(S, k):
    return S[:k][::-1] + S[k:]


def restarts(S, n):
    """Cuts of wasted flips at run boundaries that are followed by a glue."""
    out, acc = [], 0
    for r in runs(S, n):
        acc += len(r)
        if acc < 2 or (acc < n and tadj(S[0], S[acc], n)):
            continue
        if options(flip(S, acc), n):
            out.append(acc)
    return out


def concentration(P, steps):
    n = len(P)
    starts = [flip(P, k) for k in restarts(P, n)]
    m = len(starts)
    dist = [defaultdict(float) for _ in range(steps)]

    def rec(S, prob, i):
        if i == steps:
            return
        opts = options(S, n)
        for k in opts:
            T = flip(S, k)
            dist[i][frozenset(runs(T, n)[0])] += prob / len(opts)
            rec(T, prob / len(opts), i + 1)

    for S in starts:
        rec(S, 1.0 / m, 0)
    return m, [m * max(d.values()) if d else 0.0 for d in dist]


def first_presentation(S, n, k1, k2):
    T = flip(flip(S, k1), k2)
    R = runs(T, n)
    top = R[0]
    if len(top) < 2 or len(R) < 2:
        return None
    x = T[0]
    w = next(v for v in ((x + 1) % n, (x - 1) % n) if v not in top)
    W = next(r for r in R if w in r)
    if len(W) < 2:
        return None
    pos = {v: i for i, v in enumerate(T)}
    return ('natural' if W[0] == w else 'stalled', min(pos[v] for v in W) >= max(k1, k2),
            frozenset(top))


def pairing(P, run_game):
    n = len(P)
    out = subprocess.run([run_game, 'reptape', '13', '1001'] + [str(x) for x in P],
                         capture_output=True, text=True, check=True).stdout.split()
    c = Counter()
    S = list(P)
    for k in [int(x) for x in out[11:]]:
        if len(runs(S, n)) > 3 and not options(S, n):
            by_target = defaultdict(list)
            for k1 in restarts(S, n):
                T = flip(S, k1)
                for k2 in options(T, n):
                    res = first_presentation(S, n, k1, k2)
                    if res is None:
                        continue
                    kind, untouched, E = res
                    c[kind + (' untouched' if untouched else ' touched')] += 1
                    by_target[(T[k2], E)].append(kind)
            for kinds in by_target.values():
                if len(kinds) == 2:
                    c['pairs'] += 1
                    c['opposite pairs'] += kinds[0] != kinds[1]
        S = flip(S, k)
    return dict(c)


def junction_states(S, n):
    """Every junction (value-edge between ends of two different long runs) and its state:
    (end of the upper run, end of the lower run), each 't' (top) or 'b' (bottom)."""
    R = runs(S, n)
    where = {v: i for i, r in enumerate(R) for v in r}
    out = {}
    for v in range(n):
        u = (v + 1) % n
        i, j = where[v], where[u]
        if i == j or len(R[i]) < 2 or len(R[j]) < 2:
            continue
        if v not in (R[i][0], R[i][-1]) or u not in (R[j][0], R[j][-1]):
            continue
        (up, ui), (lo, li) = sorted([(v, i), (u, j)], key=lambda t: t[1])
        out[v] = ('t' if R[ui][0] == up else 'b') + ('t' if R[li][0] == lo else 'b')
    return out


def mixing(P, run_game, mode=13, seeds=range(1001, 1009)):
    """For plays of a repair player: at each junction presentation after a glue, how many times
    the junction's state was changed by wasted flips (restarts and repair lifts) and by glues
    since the junction appeared, and the outcome."""
    n = len(P)
    c = Counter()
    for seed in seeds:
        out = subprocess.run([run_game, 'reptape', str(mode), str(seed)] + [str(x) for x in P],
                             capture_output=True, text=True, check=True).stdout.split()
        S = list(P)
        state = junction_states(S, n)
        initial = set(state)                 # junctions the stack starts with
        by_waste = {e: 0 for e in state}
        by_glue = {e: 0 for e in state}
        born = {e: 0 for e in state}          # glue count when the junction appeared
        nglue = 0
        for k in [int(x) for x in out[11:]]:
            glue = k < n and tadj(S[0], S[k], n)
            S = flip(S, k)
            nglue += glue
            new = junction_states(S, n)
            for e, st in new.items():
                if e not in state:
                    by_waste[e] = by_glue[e] = 0
                    born[e] = nglue
                    initial.discard(e)
                elif state[e] != st:
                    if glue:
                        by_glue[e] += 1
                    else:
                        by_waste[e] += 1
            state = new
            R = runs(S, n)
            if glue and len(R) > 1 and len(R[0]) >= 2:
                x = S[0]
                w = next(v for v in ((x + 1) % n, (x - 1) % n) if v not in R[0])
                e = x if (w - x) % n == 1 else w
                if e in state:
                    W = next(r for r in R if w in r)
                    kind = 'natural' if W[0] == w else 'stalled'
                    c[(kind, 'moved by a wasted flip' if by_waste[e] else 'never moved by a wasted flip')] += 1
                    c[(kind, 'moved by glues %d' % min(by_glue[e], 3))] += 1
                    dist = next(i for i, r in enumerate(R) if w in r)
                    c[(kind, ('unmoved' if not by_waste[e] else 'moved') + ' by wasted flips, partner %s runs down'
                       % ('1' if dist == 1 else '2-3' if dist <= 3 else '4+'))] += 1
                    if not by_waste[e]:
                        c[(kind, 'never moved by a wasted flip, ' +
                           ('there from the start' if e in initial else 'made during the play'))] += 1
                        if e not in initial:
                            c[(kind, 'unmoved, made %s glues before' % min(nglue - born[e], 4))] += 1
    return dict(c)


def stalls_per_junction(P, run_game, mode=13, seeds=range(1001, 1009)):
    """Section 18: for every junction that appears in a play, how many times it stalled before it
    was glued; returns a histogram over junctions."""
    n = len(P)
    hist = Counter()
    for seed in seeds:
        out = subprocess.run([run_game, 'reptape', str(mode), str(seed)] + [str(x) for x in P],
                             capture_output=True, text=True, check=True).stdout.split()
        S = list(P)
        alive = {e: 0 for e in junction_states(S, n)}
        for k in [int(x) for x in out[11:]]:
            glue = k < n and tadj(S[0], S[k], n)
            S = flip(S, k)
            now = junction_states(S, n)
            for e in list(alive):
                if e not in now:
                    hist[alive.pop(e)] += 1          # glued
            for e in now:
                alive.setdefault(e, 0)
            R = runs(S, n)
            if glue and len(R) > 1 and len(R[0]) >= 2:
                x = S[0]
                w = next(v for v in ((x + 1) % n, (x - 1) % n) if v not in R[0])
                e = x if (w - x) % n == 1 else w
                W = next(r for r in R if w in r)
                if e in alive and W[0] != w:
                    alive[e] += 1
        for e, c in alive.items():
            hist[c] += 1
    return dict(sorted(hist.items()))


if __name__ == '__main__':
    if sys.argv[1] == 'concentration':
        n, trials, rng, steps = int(sys.argv[2]), int(sys.argv[3]), random.Random(int(sys.argv[4])), int(sys.argv[5])
        worst = [0.0] * steps
        for _ in range(trials):
            P = rng.sample(range(n), n)
            for _ in range(rng.randint(0, 2 * n)):
                ends, acc = [], 0
                for r in runs(P, n):
                    acc += len(r)
                    ends.append(acc)
                P = flip(P, rng.choice([e for e in ends if e >= 2] or [n]))
            if len(runs(P, n)) >= 4 and restarts(P, n):
                worst = [max(a, b) for a, b in zip(worst, concentration(P, steps)[1])]
        print('n', n, 'm * largest probability at glues 1..%d:' % steps, [round(x, 2) for x in worst])
    elif sys.argv[1] == 'mixing':
        stacks = json.loads((ROOT / 'data' / 'unit_game' / 'repair_attacks.json').read_text())['stacks']
        mode = int(sys.argv[4]) if len(sys.argv) > 4 else 13
        res = mixing(stacks[sys.argv[2]], sys.argv[3], mode)
        for key in sorted(res):
            print(sys.argv[2], 'mode', mode, key, res[key])
    elif sys.argv[1] == 'stallcount':
        stacks = json.loads((ROOT / 'data' / 'unit_game' / 'repair_attacks.json').read_text())['stacks']
        mode = int(sys.argv[4]) if len(sys.argv) > 4 else 13
        print(sys.argv[2], 'mode', mode, 'junctions by number of stalls:', stalls_per_junction(stacks[sys.argv[2]], sys.argv[3], mode))
    elif sys.argv[1] == 'pairing':
        stacks = json.loads((ROOT / 'data' / 'unit_game' / 'repair_attacks.json').read_text())['stacks']
        print(sys.argv[2], pairing(stacks[sys.argv[2]], sys.argv[3] if len(sys.argv) > 3 else './run_game'))
