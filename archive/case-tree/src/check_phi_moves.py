"""Replay the move table of notebook/half-free-tops.md under the potential

    Phi = 3F + 2B - 2 * (number of attached free values),

on positions reached by random unit-game play from random stacks. For every
position and every move whose precondition holds, the move must lower Phi by
at least its number of flips (zero Phi-debt), except the three loss patterns,
which must lower Phi by exactly one less than their flips. Prints a JSON
summary of how often each case was checked.
"""
from __future__ import annotations

import json
import random
import sys
from collections import Counter

from attach_strategy import (attachments, c2_word, cash_word, end_kind, join_word, run,
                             well_oriented_pairs)
from probe_unit_game import attached_count, phi
from unit_game import initial_units, outer_neighbour, unit_flip, unit_of


def attached_from_above(units, v, n):
    """True when free value v has its block directly above it (facing it)."""
    i = unit_of(units, v)
    return any(qi == i and ki == i - 1 for qi, ki in attachments(units, n))


def attached_below_top(units, n):
    """The top block's bottom-side exterior is a free value attached just below it."""
    J = units[0][1]
    qs = outer_neighbour(J, J[-1], n)
    return qs is not None and any(qi == 1 and ki == 0 for qi, ki in attachments(units, n)) \
        and units[1][1][0] == qs


def c2_breaks(units, n):
    """C2 at the top would cut q's partner r away from the block it is attached to."""
    J = units[0][1]
    q = outer_neighbour(J, J[0], n)
    r = q ^ 1
    qi, ri = unit_of(units, q), unit_of(units, r)
    att = {qi_: ki for qi_, ki in attachments(units, n)}
    if ri not in att:
        return False
    above = att[ri] < ri
    return (ri > qi and not above) or (ri < qi and above)


def macros(units, n):
    """(tag, word, expected Phi-debt) for every applicable macro at the top."""
    out = []
    kind, seg = units[0]
    if kind == 'F':
        t = seg[0]
        p = t ^ 1
        pi = unit_of(units, p)
        t_attached = any(qi == 0 for qi, _ in attachments(units, n))
        if attached_from_above(units, p, n) and not t_attached:
            ki = pi - 1
            out.append(('E1 cash-on-arrival', cash_word(units, pi, ki, n), 1))
        else:
            out.append(('C1', [lambda u: unit_of(u, p)], 0))
    else:
        J = seg
        q, qs = outer_neighbour(J, J[0], n), outer_neighbour(J, J[-1], n)
        if q is not None and end_kind(units, q) == 'top':
            out.append(('C3', [lambda u: unit_of(u, q)], -1))
        if qs is not None and end_kind(units, qs) == 'top':
            out.append(('flip-C3', [lambda u: 1, lambda u: unit_of(u, qs)], 0))
        if qs is not None and end_kind(units, qs) == 'bottom':
            out.append(('BB-own', [lambda u: unit_of(u, qs) + 1, lambda u: unit_of(u, J[0])], 0))
        if q is not None and end_kind(units, q) == 'free' and not c2_breaks(units, n):
            out.append(('C2', c2_word(units, n), 0))
        if qs is not None and end_kind(units, qs) == 'free':
            other = any(units[qi][1][0] == (qs ^ 1) for qi, _ in attachments(units, n))
            if attached_below_top(units, n):
                out.append(('E2 cash-below-top', [lambda u: 2, lambda u: unit_of(u, qs ^ 1)], 1))
            elif other:
                out.append(('E3 attach-credited-pair',
                            [lambda u: unit_of(u, qs) + 1, lambda u: unit_of(u, J[0])], 2))
            else:
                out.append(('attach', [lambda u: unit_of(u, qs) + 1, lambda u: unit_of(u, J[0])], 0))
                out.append(('attach-below', [lambda u: 1, lambda u: unit_of(u, qs)], 0))
    for a, b, k2 in well_oriented_pairs(units, n):
        out.append(('Prop4-' + k2, join_word(units, a, b, k2), 0))
    return out


def random_position(rng):
    n = rng.choice(range(8, 41, 2))
    units = initial_units(rng.sample(range(n), n))
    for _ in range(rng.randrange(0, 2 * n)):
        if not any(k == 'F' for k, _ in units):
            break
        units = unit_flip(units, rng.randrange(1, len(units) + 1), n)
    return units, n


def main(trials=20000, seed=1):
    rng = random.Random(seed)
    seen = Counter()
    for _ in range(trials):
        units, n = random_position(rng)
        if not any(k == 'F' for k, _ in units):
            continue
        base = phi(units, n)
        for tag, word, expected in macros(units, n):
            after, cuts = run(units, word, n)
            debt = len(cuts) - (base - phi(after, n))
            if debt > expected:
                raise AssertionError(f"{tag}: Phi-debt {debt} > {expected}")
            seen[tag] += 1
            seen[f"{tag} debt {debt}"] += 1
        seen['positions'] += 1
        if attached_count(units, n):
            seen['positions with attachments'] += 1
    json.dump(dict(sorted(seen.items())), sys.stdout, indent=1)
    print()


if __name__ == '__main__':
    main(*(int(a) for a in sys.argv[1:]))
