"""How far ahead must a local potential look to certify a player?

src/potential_lp.py asks for a potential that pays for every macro of the
attach player. This script asks the same question for windows of K
consecutive *segments* of any player in the C tool (a segment is a run of
moves ending with a move that lowers Hunter's nu), with windows starting at
every K/2-th segment:

    minimise alpha  s.t.  flips <= (nu drop) + sum_i w_i (f_i(start) - f_i(end)) + alpha * pairs

for every window, over free weights w on the 21 features of potential_lp.py
(or none). It then refits at K = 4 for the beam player and tests the weights
on 120 fresh stacks. See notebook/attachment-repayment.md, section 6.

Usage: python3 src/potential_windows.py [PLAYER ...]   (needs numpy, scipy and a C compiler)
"""
from __future__ import annotations

import random
import shutil
import subprocess
import tempfile
from pathlib import Path

from potential_lp import features, solve, stacks
from unit_game import initial_units, physical_cut, unit_flip, unit_nu

ROOT = Path(__file__).resolve().parents[1]


def build_tool():
    out = Path(tempfile.mkdtemp()) / 'unit_game_campaign'
    subprocess.run([shutil.which('cc') or 'cc', '-O2', '-std=c11', str(ROOT / 'src' / 'unit_game_campaign.c'),
                    '-o', str(out), '-lm'], check=True)
    return out


def words(tool, S, who):
    inp = ''.join(' '.join(map(str, P)) + '\n' for P in S)
    args = [str(tool), 'validate-beam', '200'] if who == 'beam' else [str(tool), 'validate']
    out = subprocess.run(args, input=inp, capture_output=True, text=True, check=True).stdout
    ws = [list(map(int, line.split()[2:])) for line in out.splitlines() if line.split()[:1] == [who]]
    assert len(ws) == len(S)
    return ws


def segments(P, word):
    n = len(P)
    units = initial_units(P)
    out, start = [], None
    for cut in word:
        if start is None:
            start = (features(units, n), unit_nu(units), sum(k == 'F' for k, _ in units), 0)
        f0, nu0, free0, flips = start
        bounds = [physical_cut(units, k) for k in range(len(units) + 1)]
        before = unit_nu(units)
        units = unit_flip(units, bounds.index(cut), n)
        start = (f0, nu0, free0, flips + 1)
        if unit_nu(units) < before:
            out.append(dict(flips=flips + 1, drop=nu0 - unit_nu(units),
                            pairs=(free0 - sum(k == 'F' for k, _ in units)) // 2,
                            before=f0, after=features(units, n)))
            start = None
    return out


def windows(games, K, stride):
    T = []
    for g in games:
        for i in range(0, len(g), stride):
            w = g[i:i + K]
            T.append(dict(flips=sum(t['flips'] for t in w), drop=sum(t['drop'] for t in w),
                          pairs=sum(t['pairs'] for t in w), before=w[0]['before'], after=w[-1]['after']))
    return T


def alpha(res):
    return 'infeasible' if res.status else '%.3f' % res.x[-1]


def main(players=('beam', 'attach')):
    tool = build_tool()
    S = stacks()
    for who in players:
        games = [segments(P, w) for P, w in zip(S, words(tool, S, who))]
        for K in (1, 2, 4, 8, 16, 32):
            T = windows(games, K, max(1, K // 2))
            names = sorted({f for t in T for f in list(t['before']) + list(t['after'])})
            print(f'{who:6s} K={K:2d} windows {len(T):5d}  alpha(all features) {alpha(solve(T, names)):>10s}'
                  f'  alpha(nu only) {alpha(solve(T, [])):>10s}', flush=True)
    rng = random.Random(99)
    S2 = [rng.sample(range(n), n) for n in rng.choices(range(20, 121, 2), k=120)]
    for who in players:
        transfer(tool, S, S2, who, 4)


def transfer(tool, S, S2, who, K):
    """Fit the K-window weights on the training stacks S, then report what
    they need on the test stacks S2."""
    games = [segments(P, w) for P, w in zip(S, words(tool, S, who))]
    T = windows(games, K, max(1, K // 2))
    names = sorted({f for t in T for f in list(t['before']) + list(t['after'])})
    res = solve(T, names)
    w = dict(zip(names, res.x[:-1]))
    games2 = [segments(P, x) for P, x in zip(S2, words(tool, S2, who))]
    for stride in (max(1, K // 2), 1):
        need, bad = 0.0, 0
        for t in windows(games2, K, stride):
            ex = t['flips'] - t['drop'] - sum(w[f] * (t['before'].get(f, 0) - t['after'].get(f, 0))
                                               for f in names if f in w)
            if ex > 1e-6:
                if t['pairs']:
                    need = max(need, ex / t['pairs'])
                else:
                    bad += 1
        print(f'{who} K={K} weights (training alpha {res.x[-1]:.3f}) on {len(S2)} test stacks, stride {stride}: '
              f'alpha needed {need:.3f}, windows with no pair and positive excess {bad}', flush=True)


if __name__ == '__main__':
    import sys
    main(tuple(sys.argv[1:]) or ('beam', 'attach'))
