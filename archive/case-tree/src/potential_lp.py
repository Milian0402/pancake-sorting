"""Search for a potential that certifies the attach player move by move.

For every macro the attach player plays (src/attach_strategy.py) on a set of
stacks, record its flips, its drop of Hunter's nu, the partner pairs it forms,
and a vector of configuration features before and after. Then solve the
linear program

    minimise alpha  subject to, for every recorded macro t,
        flips_t <= (nu drop)_t + sum_i w_i (f_i(before) - f_i(after)) + alpha * pairs_t

over free weights w. A solution with alpha < 3/11 would be a candidate
potential Psi = nu + sum_i w_i f_i that pays for every observed macro up to
alpha per pair formed; it would still have to be proved for all positions.
If even the best alpha is >= 3/11, no potential in this feature class can
certify a record for this player by a per-macro argument.

Usage: python3 src/potential_lp.py [FEATURE_SET]
"""
from __future__ import annotations

import json
import random
import sys
from collections import Counter
from pathlib import Path

from attach_strategy import (attachments, choose, end_kind, half_free_top, run,
                             well_oriented_pairs)
from unit_game import initial_units, outer_neighbour, tadj, unit_nu

ROOT = Path(__file__).resolve().parents[1]


def pair_classes(units, n):
    """Counts of value-adjacent block pairs by the facing ends' positions:
    (upper faces with bottom / top) x (lower faces with bottom / top)."""
    c = Counter()
    blocks = [i for i, (k, _) in enumerate(units) if k == 'B']
    for x, a in enumerate(blocks):
        for b in blocks[x + 1:]:
            A, W = units[a][1], units[b][1]
            if len(set(A) | set(W)) == len(set(A)) + len(set(W)) == n:
                continue
            for ua, ea in (('B', A[-1]), ('T', A[0])):
                for ub, eb in (('B', W[-1]), ('T', W[0])):
                    if len(A) == 1 and ua == 'T':
                        continue
                    if tadj(ea, eb, n):
                        c[ua + ub] += 1
    return c


def features(units, n):
    f = Counter()
    atts = attachments(units, n)
    f['A_pairs'] = len({units[qi][1][0] >> 1 for qi, _ in atts})
    for qi, ki in atts:
        f['att_q_above' if qi < ki else 'att_K_above'] += 1
    kind, seg = units[0]
    if kind == 'F':
        f['top_free'] = 1
    else:
        q, qs = outer_neighbour(seg, seg[0], n), outer_neighbour(seg, seg[-1], n)
        kq = end_kind(units, q) if q is not None else 'none'
        kqs = end_kind(units, qs) if qs is not None else 'none'
        f['top_' + kq + '_' + kqs] = 1
        if half_free_top(units, n):
            f['half_free'] = 1
    pc = pair_classes(units, n)
    for k, v in pc.items():
        f['pairs_' + k] = v
    # free values whose non-partner neighbour is a block end (pending attachments)
    for k, s in units:
        if k != 'F':
            continue
        v = s[0]
        w = next(x for x in ((v + 1) % n, (v - 1) % n) if x != (v ^ 1))
        if end_kind(units, w) != 'free':
            f['pending_att'] += 1
    # cross pairs
    for i in range(len(units) - 1):
        (k1, s1), (k2, s2) = units[i], units[i + 1]
        if k1 == k2 == 'F' and tadj(s1[0], s2[0], n) and s1[0] != (s2[0] ^ 1):
            f['cross'] += 1
    return f


def transitions(P):
    n = len(P)
    units = initial_units(P)
    out = []
    stats = Counter()
    while any(k == 'F' for k, _ in units):
        before = features(units, n)
        nu_b = unit_nu(units)
        free_b = sum(1 for k, _ in units if k == 'F')
        word, tag = choose(units, n, stats)
        units, cuts = run(units, word, n)
        free_a = sum(1 for k, _ in units if k == 'F')
        out.append(dict(tag=tag, flips=len(cuts), drop=nu_b - unit_nu(units),
                        pairs=(free_b - free_a) // 2, before=before, after=features(units, n)))
    return out


def stacks():
    rows = json.loads((ROOT / 'data' / 'unit_game' / 'campaign_instances.json').read_text())['instances']
    S = [r['stack'] for r in rows]
    for name in ('attach_instances.json', 'probe_instances.json'):
        S += [r['stack'] for r in json.loads((ROOT / 'data' / 'unit_game' / name).read_text())['instances']]
    rng = random.Random(5)
    S += [rng.sample(range(n), n) for n in rng.choices(range(16, 81, 2), k=150)]
    return S


def solve(T, names):
    import numpy as np
    from scipy.optimize import linprog
    k = len(names)
    # variables: w_1..w_k, alpha ; minimise alpha
    A, b = [], []
    for t in T:
        row = [-(t['before'].get(f, 0) - t['after'].get(f, 0)) for f in names] + [-t['pairs']]
        A.append(row)
        b.append(t['drop'] - t['flips'])
    c = np.zeros(k + 1)
    c[-1] = 1
    bounds = [(-50, 50)] * k + [(0, None)]
    res = linprog(c, A_ub=np.array(A, float), b_ub=np.array(b, float), bounds=bounds, method='highs')
    return res


def main():
    T = []
    for P in stacks():
        T += transitions(P)
    names = sorted({f for t in T for f in list(t['before']) + list(t['after'])})
    print(len(T), 'macros;', len(names), 'features:', ', '.join(names))
    for subset_name, subset in (('nu only', []), ('A_pairs (Phi)', ['A_pairs']),
                                ('attachment features', [f for f in names if f.startswith(('A_', 'att_', 'pending'))]),
                                ('all features', names)):
        res = solve(T, subset)
        if res.status != 0:
            print(f'{subset_name:22s}: infeasible ({res.message})')
            continue
        w = dict(zip(subset, res.x[:-1]))
        print(f'{subset_name:22s}: best alpha {res.x[-1]:.4f}  weights ' +
              ', '.join(f'{f}={v:+.2f}' for f, v in w.items() if abs(v) > 1e-6))
    by_tag = Counter(t['tag'] for t in T)
    print('macros by type:', dict(by_tag))


if __name__ == '__main__':
    main()
