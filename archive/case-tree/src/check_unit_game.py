"""Replay the claims of notebook/unit-game-reduction.md and print a JSON summary.

1. Unit-game accounting: on every stack tested (exhaustive n <= 8, seeded
   random and attachment-rich stacks up to n = 40), the unit game starts at
   Hunter's nu, a simple controller plays it with physical cuts at unit
   boundaries only, and the complete physical word sorts the stack within
   nu_0 + (unit-game debt) + 4 flips.
2. The attachment-free three-pair gadget: three neutral C1 moves through
   states that are all lone-and-pure, ending at a blocked top.
3. The probe certificates in data/unit_game/probe_instances.json replay
   physically with the recorded flip counts and debts.
"""
from __future__ import annotations

import itertools
import json
import random
import sys
from pathlib import Path

from unit_game import (complete_sort, hunter_nu, initial_units, outer_neighbour, physical,
                       reference_phase1, runs, tadj, unit_flip, unit_nu, unit_of)

ROOT = Path(__file__).resolve().parents[1]
PROBES = ROOT / "data" / "unit_game" / "probe_instances.json"


def accounting_case(P, merge='all'):
    n = len(P)
    units = initial_units(P)
    if unit_nu(units) != hunter_nu(P):
        raise AssertionError(f"unit nu differs from Hunter nu on {P}")
    _, cuts, log = reference_phase1(units, n, merge)
    table = {'C1': (1, 1), 'C3': (1, 2), 'flip-C3': (2, 2), 'escape': (2, 1)}
    for tag, flips, drop in log:
        if flips != table[tag][0] or drop < table[tag][1]:
            raise AssertionError(f"move {tag} cost {flips} dropped {drop} on {P}")
    r = complete_sort(P, cuts, merge)
    if len(r['word']) > r['nu0'] + r['debt'] + 4:
        raise AssertionError(f"accounting fails on {P}")
    return r


def attachment_rich(n, rng):
    pieces, v = [], 0
    while v < n:
        L = min(rng.choice([1, 1, 2, 3, 4]), n - v)
        seg = list(range(v, v + L))
        if rng.random() < .5:
            seg.reverse()
        pieces.append(seg)
        v += L
    rng.shuffle(pieces)
    return [x for s in pieces for x in s]


def two_flip_join_case(P):
    """Every value-adjacent block pair whose upper block faces with its bottom end
    is joined by two flips: BB (through the lower block, then above the upper)
    or BT (through the upper block, then above the lower). Returns the count."""
    n = len(P)
    units = initial_units(P)
    blocks = [i for i, (k, _) in enumerate(units) if k == 'B']
    done = 0
    for a in blocks:
        for b in blocks:
            X, W = units[a][1], units[b][1]
            if b <= a or len(set(X) | set(W)) == n:
                continue
            if tadj(X[-1], W[-1], n):
                u = unit_flip(units, b + 1, n, 'cut')
                u = unit_flip(u, unit_of(u, X[0]), n, 'cut')
            elif tadj(X[-1], W[0], n):
                u = unit_flip(units, a + 1, n, 'cut')
                u = unit_flip(u, unit_of(u, W[0]), n, 'cut')
            else:
                continue
            if unit_nu(units) - unit_nu(u) < 2:
                raise AssertionError(f"two-flip join fails on {P}, blocks {a}, {b}")
            done += 1
    return done


def c2_word(units, n):
    """C2 at the top block J whose top-side exterior q is free (unit cuts)."""
    J = units[0][1]
    q = outer_neighbour(J, J[0], n)
    qi, ri = unit_of(units, q), unit_of(units, q ^ 1)
    if ri > qi:                       # J A q B r C
        u1 = unit_flip(units, qi, n)
        u2 = unit_flip(u1, unit_of(u1, q ^ 1) + 1, n)
        return [u1, u2, unit_flip(u2, unit_of(u2, q), n)]
    u1 = unit_flip(units, qi, n)      # J A r B q C
    u2 = unit_flip(u1, unit_of(u1, q) + 1, n)
    return [u1, u2, unit_flip(u2, unit_of(u2, q ^ 1), n)]


def c2_case(P):
    """C2 costs three moves and drops nu by at least three. Returns 1 if tested."""
    n = len(P)
    units = initial_units(P)
    kind, J = units[0]
    if kind != 'B':
        return 0
    q = outer_neighbour(J, J[0], n)
    if q is None or units[unit_of(units, q)][0] != 'F':
        return 0
    states = c2_word(units, n)
    if unit_nu(units) - unit_nu(states[-1]) < 3:
        raise AssertionError(f"C2 fails on {P}")
    return 1


def half_free(P):
    """Top block, top-side exterior a bottom end, bottom-side exterior free,
    and no value-adjacent block pair whose upper block faces with its bottom."""
    n = len(P)
    units = initial_units(P)
    kind, J = units[0]
    if kind != 'B':
        return False

    def kind_of(v):
        k, seg = units[unit_of(units, v)]
        return 'free' if k == 'F' else ('top' if seg[0] == v else 'bottom')

    if kind_of(outer_neighbour(J, J[0], n)) != 'bottom':
        return False
    if kind_of(outer_neighbour(J, J[-1], n)) != 'free':
        return False
    blocks = [seg for k, seg in units if k == 'B']
    for a, X in enumerate(blocks):
        for W in blocks[a + 1:]:
            if tadj(X[-1], W[0], n) or tadj(X[-1], W[-1], n):
                return False
    return True


def lone_and_pure(P):
    for r in runs(P, len(P)):
        vals = set(r)
        if len(r) > 1 and any((v ^ 1) not in vals for v in r):
            return False
    return True


def c1(P):
    p = P.index(P[0] ^ 1)
    if p < 2:
        raise AssertionError("top value already sits on its partner")
    return P[:p][::-1] + P[p:]


def blocked_top(P):
    """Top run is a pure block, its top end faces a bottom end, the other end no top end."""
    n = len(P)
    rs = runs(P, n)
    top = rs[0]
    vals = set(top)
    if any((v ^ 1) not in vals for v in top):
        return False

    def outer(v):
        return next(w for w in ((v + 1) % n, (v - 1) % n) if w not in vals)

    def kind(w):
        r = next(r for r in rs if w in r)
        return 'free' if len(r) == 1 else ('top' if r[0] == w else 'bottom')

    return kind(outer(top[0])) == 'bottom' and kind(outer(top[-1])) != 'top'


def gadget(n, rng):
    """y1 A u0 y0 B x u1 x' D with U = (u0, u1), Y = (u0+2, u0+3), X = (x, x')."""
    while True:
        a = rng.randrange(n // 2)
        u0, u1 = 2 * a, 2 * a + 1
        y0, y1 = (u0 + 2) % n, (u0 + 3) % n
        rest = [v for v in range(n) if v not in (u0, u1, y0, y1)]
        xp = rng.choice([v for v in rest if v % 2 == 0 and v != (u0 - 2) % n])
        x, xq = (xp, xp + 1) if rng.random() < .5 else (xp + 1, xp)
        rest = [v for v in rest if v not in (x, xq)]
        rng.shuffle(rest)
        i, j = sorted(rng.sample(range(len(rest) + 1), 2))
        P = [y1] + rest[:i] + [u0, y0] + rest[i:j] + [x, u1, xq] + rest[j:]
        if len(runs(P, n)) == n:
            return P


def gadget_case(P):
    states = [P]
    for _ in range(3):
        states.append(c1(states[-1]))
    if not all(lone_and_pure(s) for s in states):
        raise AssertionError(f"gadget leaves the lone-and-pure class on {P}")
    drops = [hunter_nu(states[i]) - hunter_nu(states[i + 1]) for i in range(3)]
    if drops != [1, 1, 1] or not blocked_top(states[-1]) or not half_free(states[-1]):
        raise AssertionError(f"gadget does not end at a half-free top on {P}")
    return states


def best_local(P, depth):
    """Largest (nu drop - flips) over all physical continuations of 1..depth flips."""
    n, base, best = len(P), hunter_nu(P), None
    for L in range(1, depth + 1):
        for seq in itertools.product(range(2, n + 1), repeat=L):
            Q = P
            for k in seq:
                Q = Q[:k][::-1] + Q[k:]
            v = base - hunter_nu(Q) - L
            best = v if best is None else max(best, v)
    return best


def main():
    out = {}
    count = 0
    for n in (2, 4, 6, 8):
        for P in itertools.permutations(range(n)):
            for merge in ('cut', 'all'):
                accounting_case(list(P), merge)
            count += 1
    rng = random.Random(20261018)
    for _ in range(1500):
        n = rng.choice(range(10, 41, 2))
        for P in (rng.sample(range(n), n), attachment_rich(n, rng)):
            for merge in ('cut', 'all'):
                accounting_case(P, merge)
            count += 1
    r = accounting_case([7, 5, 1, 2, 3, 0, 4, 6])
    out['accounting'] = dict(stacks=count, proposition_4_1=dict(
        flips=len(r['word']), nu0=r['nu0'], unit_debt=r['debt']))

    rng = random.Random(4)
    joins = sum(two_flip_join_case(attachment_rich(rng.choice(range(8, 41, 2)), rng))
                for _ in range(3000))
    out['two_flip_joins'] = joins
    rng = random.Random(6)
    tested = 0
    while tested < 2000:
        n = rng.choice(range(8, 41, 2))
        tested += c2_case(attachment_rich(n, rng))
    out['c2_macros'] = tested

    canonical = [5, 0, 2, 4, 9, 6, 3, 7, 1, 8]
    states = gadget_case(canonical)
    strong = [1, 6, 10, 0, 5, 8, 3, 11, 2, 7, 4, 9]
    sstates = gadget_case(strong)
    rng = random.Random(7)
    for _ in range(1000):
        gadget_case(gadget(rng.choice(range(10, 41, 2)), rng))
    out['gadget'] = dict(
        canonical=states,
        canonical_best_local_3=best_local(states[-1], 3),
        strong=sstates,
        strong_best_local_4=best_local(sstates[-1], 4),
        random_fillings=1000)

    probes = json.loads(PROBES.read_text())
    from probe_unit_game import free_units, myopic_step
    losses = at_half_free = 0
    for item in probes['instances']:
        units = initial_units(item['stack'])
        n = len(item['stack'])
        while free_units(units):
            _, _, after, score = myopic_step(units, n)
            if score < 0:
                losses += 1
                at_half_free += half_free(physical(units))
            units = after
    if losses != at_half_free:
        raise AssertionError("a myopic loss happened away from a half-free top")
    out['myopic_losses_at_half_free_tops'] = losses
    rows = []
    for item in probes['instances']:
        P = item['stack']
        for name in ('myopic', 'rollout', 'beam'):
            r = complete_sort(P, item[name]['phase1'])
            if r['debt'] != item[name]['debt'] or len(r['word']) != item[name]['total']:
                raise AssertionError(f"probe certificate {item['name']}/{name} does not replay")
        rows.append(dict(name=item['name'], n=len(P), **{
            name: dict(debt=item[name]['debt'], total=item[name]['total'])
            for name in ('myopic', 'rollout', 'beam')}))
    out['probes'] = rows
    json.dump(out, sys.stdout, indent=1, sort_keys=True)
    print()


if __name__ == '__main__':
    main()
