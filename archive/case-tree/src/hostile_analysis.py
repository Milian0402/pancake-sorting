"""Fully hostile positions of the randomized free-repair player (notebook/gap-potential.md, 20, 21).

An independent Python version of mode 11 of src/run_game.c, written from the rules rather than
the C code, for checking the C results and for tracing small examples.

    python3 src/hostile_analysis.py lemma N
        every stack of N with top value 0 whose top run is stuck: does some lift followed by a
        glue across a valuable edge exist, and does Lemma H say so.
    python3 src/hostile_analysis.py trace v0 v1 ...
        at a stuck stack: its runs and gaps, and for every move of mode 11 the moves up to the
        next stuck position, whether that one is fully hostile, and the chance of it.
    python3 src/hostile_analysis.py chain N
        the largest chance, over the fully hostile stacks of N with top value 0, that a uniform
        restart's next stuck position is fully hostile (as "chainex" of src/run_game.c).
    python3 src/hostile_analysis.py escape N
        section 28: for every fully hostile stack of N with top value 0, the exact chance over all of
        mode 11's coins that the play from it meets no further fully hostile position; smallest by runs.
    python3 src/hostile_analysis.py identity N
        section 29: for every stack of N with top value 0, exactly over mode 11's coins, the expected
        number of fully hostile positions met, the chance of meeting one, and the expected sum of the
        escape chances of those met (equal to that chance); the largest expected number.
    python3 src/hostile_analysis.py concat RUN_GAME
        section 21: stacks 1, 2, 4 and 8 shifted copies (every other one mirrored or not) of the
        stored 40-pancake attack stacks and counts mode 11's fully hostile positions per play
        (run_game repstat 11, 64 fresh seeds).
"""
from __future__ import annotations

import itertools
import sys
from fractions import Fraction


def tadj(a, b, n):
    return (a - b) % n in (1, n - 1)


def runs(S):
    n = len(S)
    R, cur = [], [S[0]]
    for a, b in zip(S, S[1:]):
        if tadj(a, b, n):
            cur.append(b)
        else:
            R.append(cur)
            cur = [b]
    R.append(cur)
    return R


def flip(S, k):
    return S[:k][::-1] + S[k:]


def boundaries(S):
    """Cuts k (flip the first k values) at run boundaries, k >= the length of the top run."""
    out, acc = [], 0
    for r in runs(S):
        acc += len(r)
        out.append(acc)
    return out


def glues(S):
    """Cuts that glue the top value to a target neighbour at the top of its run, neighbours in the
    order v + 1, v - 1."""
    n, x = len(S), S[0]
    pos = {v: i for i, v in enumerate(S)}
    top = set(runs(S)[0])
    out = []
    for y in ((x + 1) % n, (x - 1) % n):
        k = pos[y]
        if y not in top and 1 <= k < n and not tadj(S[k - 1], y, n) and k not in out:
            out.append(k)
    return out


def glued(S, e):
    n = len(S)
    pos = {v: i for i, v in enumerate(S)}
    return abs(pos[e] - pos[(e + 1) % n]) == 1


def sides(S, e):
    """Unglued edges before and after edge e inside its gap."""
    n = len(S)
    gl = [glued(S, v) for v in range(n)]
    left = 0
    while left < n - 1 and not gl[(e - left - 1) % n]:
        left += 1
    right = 0
    while left + right < n - 1 and not gl[(e + right + 1) % n]:
        right += 1
    return left, right


def g(L):
    return 0 if L <= 0 else (L - 1) // 2


def edge_value(S, e):
    """Step value of gluing edge e: 1 + change of the sum of g over the gaps."""
    n = len(S)
    left, right = sides(S, e)
    L = left + right + 1
    if L >= n:
        return 1 + g(n - 1)
    return 1 + g(left) + g(right) - g(L)


def valuable(S, e):
    """Gluing e is worth at least +1: its gap has length 1 or 2, or e ends a gap of even length."""
    n = len(S)
    if glued(S, e):
        return False
    left, right = sides(S, e)
    L = left + right + 1
    return L < n and (L <= 2 or (L % 2 == 0 and (left == 0 or right == 0)))


def edge_of(a, b, n):
    return a if (b - a) % n == 1 else b


def is_trap(S, k):
    """The run ending at position k - 1 is a trap: every target neighbour of its bottom value
    outside it is the far end of a long run (Lemma T of notebook/randomized-run-game.md)."""
    n = len(S)
    R = runs(S)
    where = {}
    for i, r in enumerate(R):
        for v in r:
            where[v] = i
    ui = where[S[k - 1]]
    u = R[ui]
    for w in ((S[k - 1] + 1) % n, (S[k - 1] - 1) % n):
        if w in u:
            continue
        W = R[where[w]]
        if len(W) < 2:
            return False
        far = W[0] if where[w] < ui else W[-1]
        if w != far:
            return False
    return True


def moves(S):
    """Mode 11's next move as a list of (cuts, kind, probability); kind is 'glue', 'free' (a wasted
    lift and its glue across a valuable edge) or 'restart' (a wasted lift)."""
    n = len(S)
    ks = glues(S)
    if ks:
        sc = [4 * (edge_value(S, edge_of(S[0], S[k], n)) + 1) + 2 * (not is_trap(S, k)) for k in ks]
        if len(ks) == 1 or sc[0] != sc[1]:
            return [((ks[sc.index(max(sc))],), 'glue', Fraction(1))]
        return [((ks[0],), 'glue', Fraction(10, 16)), ((ks[1],), 'glue', Fraction(6, 16))]
    free = []
    for kk in boundaries(S):
        T = flip(S, kk)
        for k2 in glues(T):
            if valuable(T, edge_of(T[0], T[k2], n)):
                free.append((kk, k2))
    if free:
        return [(c, 'free', Fraction(1, len(free))) for c in free]
    rs = [kk for kk in boundaries(S) if glues(flip(S, kk))] or boundaries(S)
    return [((kk,), 'restart', Fraction(1, len(rs))) for kk in rs]


def stuck(S):
    return len(runs(S)) > 1 and not glues(S)


def hostile(S):
    return stuck(S) and moves(S)[0][1] == 'restart'


def hostile_by_lemma(S):
    """Lemma H: every valuable edge has its endpoint in the upper of its two runs at the top of
    that run, and that run is long."""
    n = len(S)
    pos = {v: i for i, v in enumerate(S)}
    for e in range(n):
        if not valuable(S, e):
            continue
        up = min(pos[e], pos[(e + 1) % n])
        top = up == 0 or not tadj(S[up - 1], S[up], n)
        lone = top and (up + 1 >= n or not tadj(S[up], S[up + 1], n))
        if not top or lone:
            return False
    return True


def next_hostile(S):
    """Chance under mode 11's coins that the next stuck position from S (S itself if stuck) is
    fully hostile; 0 if the stack becomes one run first."""
    if len(runs(S)) <= 1:
        return Fraction(0)
    mv = moves(S)
    if mv[0][1] != 'glue':
        return Fraction(int(mv[0][1] == 'restart'))
    return sum(p * next_hostile(flip(S, c[0])) for c, _, p in mv)


def after(S, cuts):
    for k in cuts:
        S = flip(S, k)
    return S


def gap_lengths(S):
    n = len(S)
    gl = [glued(S, v) for v in range(n)]
    if not any(gl):
        return [n]
    start, out, L = gl.index(True), [], 0
    for i in range(1, n + 1):
        if not gl[(start + i) % n]:
            L += 1
        else:
            if L:
                out.append(L)
            L = 0
    return out


def describe(S):
    return 'runs %s gaps %s' % (' '.join('(' + ' '.join(map(str, r)) + ')' for r in runs(S)), sorted(gap_lengths(S)))


def trace(S):
    print('stack', S, describe(S), 'fully hostile' if hostile(S) else ('stuck' if stuck(S) else 'not stuck'))
    for c, kind, p in moves(S):
        T = after(S, c)
        path = [T]
        while len(runs(T)) > 1 and not stuck(T):
            mv = moves(T)
            T = flip(T, mv[0][0][0])
            path.append(T)
        print('  %s %s (prob %s): next stuck after %d glues: %s; chance hostile %s'
              % (kind, c, p, len(path) - 1, describe(T) + (' HOSTILE' if hostile(T) else ''),
                 next_hostile(after(S, c))))


def all_stacks(n):
    for rest in itertools.permutations(range(1, n)):
        yield [0] + list(rest)


_escape_memo = {}


def no_more_hostile(S):
    """Exact chance that mode 11's play from S (S itself included) meets no fully hostile position."""
    key = tuple(S)
    if key in _escape_memo:
        return _escape_memo[key]
    if len(runs(S)) <= 1:
        v = Fraction(1)
    else:
        mv = moves(S)
        if mv[0][1] == 'restart':
            v = Fraction(0)
        else:
            v = sum(p * no_more_hostile(after(S, c)) for c, _, p in mv)
    _escape_memo[key] = v
    return v


def escape(S):
    """At a fully hostile S: the exact chance that, after its restart, no further one is met."""
    return sum(p * no_more_hostile(after(S, c)) for c, _, p in moves(S))


_stats_memo = {}


def hostile_stats(S):
    """Exactly over mode 11's coins, from S on (S included): (expected number of fully hostile
    positions met, chance of meeting at least one, expected sum of their escape chances)."""
    key = tuple(S)
    if key in _stats_memo:
        return _stats_memo[key]
    if len(runs(S)) <= 1:
        v = (Fraction(0), Fraction(0), Fraction(0))
    else:
        mv = moves(S)
        nxt = [(p, hostile_stats(after(S, c))) for c, _, p in mv]
        A = sum(p * a for p, (a, _, _) in nxt)
        B = sum(p * b for p, (_, b, _) in nxt)
        C = sum(p * c for p, (_, _, c) in nxt)
        if mv[0][1] == 'restart':
            v = (1 + A, Fraction(1), (1 - B) + C)      # its escape chance is 1 - B
        else:
            v = (A, B, C)
    _stats_memo[key] = v
    return v


def concat(run_game):
    import json
    import subprocess
    from pathlib import Path
    stacks = json.loads((Path(__file__).resolve().parents[1] / 'data' / 'unit_game' / 'repair_attacks.json').read_text())['stacks']
    for name in ('hostile_against_mode11_40', 'adversarial_coins_mode11', 'restricted_adversary_mode11'):
        G = stacks[name]
        m = len(G)
        for c in (1, 2, 4, 8):
            for mirrored in ((False,) if c == 1 else (False, True)):
                P = []
                for i in range(c):
                    g = [m - 1 - v for v in G] if mirrored and i % 2 else G
                    P += [v + m * i for v in g]
                out = subprocess.run([run_game, 'repstat', '11', '64'] + [str(x) for x in P], capture_output=True,
                                     text=True, check=True, env={'SEEDOFF': '1000'}).stdout.splitlines()
                h = float([x for x in out if x.startswith('random restarts')][0].split()[2]) * len(P)
                th = [x for x in out if x.startswith("Theorem C''")][0]
                print('%s x%d%s: n=%d, fully hostile per play %.2f; W - R - N + B = %s n' % (
                    name, c, ' mirrored' if mirrored else '', len(P), h, th.split('B = ')[1].split(' (')[0]), flush=True)


def main(argv):
    if argv[0] == 'lemma':
        n = int(argv[1])
        st = ho = bad = 0
        for S in all_stacks(n):
            if stuck(S):
                st += 1
                h = hostile(S)
                ho += h
                bad += h != hostile_by_lemma(S)
        print('n=%d: %d stuck, %d fully hostile, %d disagreements with Lemma H' % (n, st, ho, bad))
    elif argv[0] == 'trace':
        trace([int(x) for x in argv[1:]])
    elif argv[0] == 'chain':
        n = int(argv[1])
        best = {}
        for S in all_stacks(n):
            if hostile(S):
                mv = moves(S)
                q = sum(p * next_hostile(after(S, c)) for c, _, p in mv)
                r = len(runs(S))
                if r not in best or q > best[r][0]:
                    best[r] = (q, S)
        for r in sorted(best):
            print('n=%d runs %d: largest restart chain chance %s at %s' % (n, r, best[r][0], best[r][1]))
    elif argv[0] == 'escape':
        n = int(argv[1])
        worst = {}
        for S in all_stacks(n):
            if hostile(S):
                e = escape(S)
                r = len(runs(S))
                if r not in worst or e < worst[r][0]:
                    worst[r] = (e, S)
        for r in sorted(worst):
            print('n=%d runs %d: smallest escape chance %s = %.4f at %s' % (n, r, worst[r][0], float(worst[r][0]), worst[r][1]))
    elif argv[0] == 'identity':
        n = int(argv[1])
        starts = with_h = 0
        worst = (Fraction(0), None)
        for S in all_stacks(n):
            A, B, C = hostile_stats(S)
            assert B == C, (S, B, C)
            starts += 1
            with_h += B > 0
            if A > worst[0]:
                worst = (A, S)
        print('n=%d: %d stacks, %d can meet a fully hostile position; identity holds at all; largest expected number %s = %.4f at %s'
              % (n, starts, with_h, worst[0], float(worst[0]), worst[1]))
    elif argv[0] == 'concat':
        concat(argv[1])


if __name__ == '__main__':
    main(sys.argv[1:])
