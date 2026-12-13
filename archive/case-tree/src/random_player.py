"""Python reference for the randomized player rand3 of src/unit_game_campaign.c
(notebook/parity-and-randomized-play.md, section 3), with a trace of the number
W of well-oriented block pairs (two-flip joins available anywhere)."""
from __future__ import annotations

import random
from collections import Counter

from attach_strategy import (attachments, c2_word, cash_word, choose3, end_kind, join_word,
                             well_oriented_pairs)
from unit_game import initial_units, outer_neighbour, unit_flip, unit_of


def rand3_options(units, n):
    """Moves of debt at most 0 at a block top without a one-flip join."""
    J = units[0][1]
    q, qs = outer_neighbour(J, J[0], n), outer_neighbour(J, J[-1], n)
    opts = []
    if qs is not None and end_kind(units, qs) == 'top':
        opts.append(([lambda u: 1, lambda u, qs=qs: unit_of(u, qs)], 'flip-C3'))
    if qs is not None and end_kind(units, qs) == 'bottom':
        opts.append(([lambda u, qs=qs: unit_of(u, qs) + 1, lambda u, j=J[0]: unit_of(u, j)], 'BB-own'))
    if q is not None and end_kind(units, q) == 'free':
        opts.append((c2_word(units, n), 'C2'))
    for a, b, k in well_oriented_pairs(units, n):
        opts.append((join_word(units, a, b, k), 'join-elsewhere'))
    for qi, ki in attachments(units, n):
        opts.append((cash_word(units, qi, ki, n), 'cash'))
    return opts


def rand3_choose(units, n, rng, stats):
    kind, J = units[0]
    if kind == 'F':
        return choose3(units, n, stats)
    q = outer_neighbour(J, J[0], n)
    if q is not None and end_kind(units, q) == 'top':
        return [lambda u, q=q: unit_of(u, q)], 'C3'
    opts = rand3_options(units, n)
    if opts:
        return rng.choice(opts)
    word, tag = choose3(units, n, stats)
    return word, 'stuck-' + tag


def trace(P, seed):
    """Macros (tag, W before, junction count before, free pairs, blocks) of one play."""
    n = len(P)
    rng = random.Random(seed)
    units = initial_units(P)
    stats = Counter()
    rows = []
    while any(k == 'F' for k, _ in units):
        W = len(well_oriented_pairs(units, n))
        word, tag = rand3_choose(units, n, rng, stats)
        rows.append((tag, W, sum(1 for k, _ in units if k == 'F') // 2,
                     sum(1 for k, _ in units if k == 'B')))
        for f in word:
            units = unit_flip(units, f(units), n)
    rows.append(('end', len(well_oriented_pairs(units, n)), 0, sum(1 for k, _ in units if k == 'B')))
    return rows
