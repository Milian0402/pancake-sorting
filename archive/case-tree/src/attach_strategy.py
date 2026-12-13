"""An explicit rule-based player for the unit game that attaches at half-free tops.

Rules, in order, for the top unit (see notebook/half-free-tops.md, section 5):

  free top t       C1, unless t's pair is attached to a block in a way C1 would
                   break; then the two-move cash (bring the attached value up
                   with its block, land it on t).
  block top J      C3; Proposition 4 on J's bottom side; C2; Proposition 4 on
                   any well-oriented pair; and at a half-free top, cash an
                   outstanding attachment (two or three moves), otherwise
                   attach J's free bottom-side exterior (two moves).

An *attachment* is a free unit q stack-adjacent to a block K whose facing value
is target-adjacent to q. When q's pair forms next to K, the full merge rule
joins it to K at once (drop 3).
"""
from __future__ import annotations

import sys
from collections import Counter

from unit_game import (initial_units, outer_neighbour, physical_cut, tadj, unit_flip,
                       unit_nu, unit_of)


def free_count(units):
    return sum(1 for k, _ in units if k == 'F')


def end_kind(units, v):
    k, seg = units[unit_of(units, v)]
    if k == 'F':
        return 'free'
    return 'top' if seg[0] == v else 'bottom'


def attachments(units, n):
    """(index of q, index of K) for every free q stack-adjacent to a block K
    whose facing value is target-adjacent to q."""
    out = []
    for i, (k, seg) in enumerate(units):
        if k != 'F':
            continue
        q = seg[0]
        if i > 0 and units[i - 1][0] == 'B' and tadj(units[i - 1][1][-1], q, n):
            out.append((i, i - 1))
        if i + 1 < len(units) and units[i + 1][0] == 'B' and tadj(units[i + 1][1][0], q, n):
            out.append((i, i + 1))
    return out


def run(units, seq, n):
    """Apply unit-boundary cuts given as functions of the current units."""
    cuts = []
    for f in seq:
        k = f(units)
        cuts.append(physical_cut(units, k))
        units = unit_flip(units, k, n)
    return units, cuts


def cash_word(units, qi, ki, n):
    """Moves that form q's pair next to its block K. Returns a list of cut
    functions (two or three of them)."""
    q = units[qi][1][0]
    r = q ^ 1
    ri = unit_of(units, r)
    if ki < qi:                                    # K directly above q
        return [lambda u: unit_of(u, q) + 1,       # q to the top, K under it
                lambda u: unit_of(u, r)]           # land q on r
    if ri < qi:                                    # q above K, r above q
        return [lambda u: unit_of(u, r) + 1,       # r to the top
                lambda u: unit_of(u, q)]           # land r on q
    return [lambda u: unit_of(u, q) + 2,           # q above K, r below K:
            lambda u: unit_of(u, q) + 1,           # K to the top, then q,
            lambda u: unit_of(u, r)]               # then land q on r


def c2_word(units, n):
    J = units[0][1]
    q = outer_neighbour(J, J[0], n)
    r = q ^ 1
    if unit_of(units, r) > unit_of(units, q):
        return [lambda u: unit_of(u, q), lambda u: unit_of(u, r) + 1, lambda u: unit_of(u, q)]
    return [lambda u: unit_of(u, q), lambda u: unit_of(u, q) + 1, lambda u: unit_of(u, r)]


def well_oriented_pairs(units, n):
    """(a, b, kind): block a above block b, a faces with its bottom value."""
    blocks = [i for i, (k, _) in enumerate(units) if k == 'B']
    out = []
    for x, a in enumerate(blocks):
        for b in blocks[x + 1:]:
            A, W = units[a][1], units[b][1]
            if len(set(A) | set(W)) == n:
                continue
            if tadj(A[-1], W[-1], n):
                out.append((a, b, 'BB'))
            elif tadj(A[-1], W[0], n):
                out.append((a, b, 'BT'))
    return out


def join_word(units, a, b, kind):
    xa, wb = units[a][1][0], units[b][1][0]
    if kind == 'BB':
        return [lambda u: unit_of(u, wb) + 1, lambda u: unit_of(u, xa)]
    return [lambda u: unit_of(u, xa) + 1, lambda u: unit_of(u, wb)]


def half_free_top(units, n):
    kind, J = units[0]
    if kind != 'B':
        return False
    q, qs = outer_neighbour(J, J[0], n), outer_neighbour(J, J[-1], n)
    if q is None or qs is None:
        return False
    return (end_kind(units, q) == 'bottom' and end_kind(units, qs) == 'free'
            and not well_oriented_pairs(units, n))


def choose(units, n, stats, pick_join=0):
    """Return a list of cut functions for the next macro, and its tag."""
    kind, seg = units[0]
    if kind == 'F':
        t = seg[0]
        p = t ^ 1
        pi = unit_of(units, p)
        for qi, ki in attachments(units, n):
            if qi == pi and ki < qi:               # C1 would cut K away from p
                return cash_word(units, qi, ki, n), 'cash-on-arrival'
        return [lambda u: unit_of(u, p)], 'C1'
    J = seg
    q, qs = outer_neighbour(J, J[0], n), outer_neighbour(J, J[-1], n)
    if q is not None and end_kind(units, q) == 'top':
        return [lambda u: unit_of(u, q)], 'C3'
    if qs is not None and end_kind(units, qs) == 'top':
        return [lambda u: 1, lambda u: unit_of(u, qs)], 'flip-C3'
    if qs is not None and end_kind(units, qs) == 'bottom':
        return [lambda u: unit_of(u, qs) + 1, lambda u: unit_of(u, J[0])], 'BB-own'
    if q is not None and end_kind(units, q) == 'free':
        return c2_word(units, n), 'C2'
    pairs = well_oriented_pairs(units, n)
    if pairs:
        a, b, k2 = pairs[pick_join % len(pairs)]
        return join_word(units, a, b, k2), 'join-elsewhere'
    stats['half-free'] += 1
    atts = attachments(units, n)
    if atts:
        words = [cash_word(units, qi, ki, n) for qi, ki in atts]
        best = min(words, key=len)
        return best, 'cash-%d' % len(best)
    # attach J's free bottom-side exterior qs above J's bottom value
    return [lambda u: unit_of(u, qs) + 1, lambda u: unit_of(u, J[0])], 'attach'


def choose2(units, n, stats):
    """attach2: the attach player with two repairs found by the attachment
    ledger (notebook/attachment-repayment.md). A C2 never pairs a value whose
    partner is attached elsewhere (that attachment is cashed instead), and at a
    half-free top an attachment of the bottom-side exterior's pair is cashed
    first."""
    kind, seg = units[0]
    if kind == 'F':
        return choose(units, n, stats)
    J = seg
    q, qs = outer_neighbour(J, J[0], n), outer_neighbour(J, J[-1], n)
    if q is not None and end_kind(units, q) == 'top':
        return [lambda u: unit_of(u, q)], 'C3'
    if qs is not None and end_kind(units, qs) == 'top':
        return [lambda u: 1, lambda u: unit_of(u, qs)], 'flip-C3'
    if qs is not None and end_kind(units, qs) == 'bottom':
        return [lambda u: unit_of(u, qs) + 1, lambda u: unit_of(u, J[0])], 'BB-own'
    atts = attachments(units, n)
    if q is not None and end_kind(units, q) == 'free':
        ri = unit_of(units, q ^ 1)
        for qi, ki in atts:
            if qi == ri:
                return cash_word(units, qi, ki, n), 'keep-cash'
        return c2_word(units, n), 'C2'
    pairs = well_oriented_pairs(units, n)
    if pairs:
        a, b, k2 = pairs[0]
        return join_word(units, a, b, k2), 'join-elsewhere'
    stats['half-free'] += 1
    if qs is not None and len(units) > 1 and units[1][0] == 'F' and units[1][1][0] == qs:
        return [lambda u: 2, lambda u: unit_of(u, qs ^ 1)], 'cash-2'
    if qs is not None:
        ri = unit_of(units, qs ^ 1)
        for qi, ki in atts:
            if qi == ri:
                w = cash_word(units, qi, ki, n)
                return w, 'cash-%d' % len(w)
    if atts:
        words = [cash_word(units, qi, ki, n) for qi, ki in atts]
        best = min(words, key=len)
        return best, 'cash-%d' % len(best)
    return [lambda u: unit_of(u, qs) + 1, lambda u: unit_of(u, J[0])], 'attach'


def choose3(units, n, stats):
    """attach3: attach2 with an orientation rule for the attach move. Of the
    two two-move attaches (notebook/half-free-tops.md, Proposition 10) it keeps
    `P q* rev(J) C` when q's partner lies above q and otherwise plays
    `rev(P) J q* C` (flip J, then reverse down to q), so that the attachment
    is always cashable in two moves."""
    word, tag = choose2(units, n, stats)
    if tag != 'attach':
        return word, tag
    J = units[0][1]
    qs = outer_neighbour(J, J[-1], n)
    if unit_of(units, qs ^ 1) < unit_of(units, qs):
        return word, tag
    return [lambda u: 1, lambda u: unit_of(u, qs)], 'attach-K'


def bond_cut(units, n):
    """The only cut that lowers nu: a flip creates one new adjacency, at its
    cut, so it lowers nu only if the old top unit bonds with the unit below
    the cut (C1 for a free top, C3 for a block top)."""
    kind, seg = units[0]
    if kind == 'F':
        return unit_of(units, seg[0] ^ 1)
    q = outer_neighbour(seg, seg[0], n)
    if q is not None and end_kind(units, q) == 'top':
        return unit_of(units, q)
    return None


def short_search(units, n, H=4, NB=1, limit=0):
    """Least-debt sequence of at most H flips, at most NB of them non-bonding,
    that lowers nu with debt (flips minus drop) at most limit. Shorter sequences,
    then larger drops, win ties; the first found wins remaining ties. Returns
    the unit cuts, or None. Mirrors short_search in src/unit_game_campaign.c."""
    best = [limit + 1, 99, 0, None]

    def attempt(units, k, depth, nb_left, debt, drop, seq):
        nxt = unit_flip(units, k, n)
        d = unit_nu(units) - unit_nu(nxt)
        nd, ndrop, seq = debt + 1 - d, drop + d, seq + [k]
        if ndrop >= 1 and nd <= limit and (nd, depth + 1, -ndrop) < (best[0], best[1], -best[2]):
            best[:] = [nd, depth + 1, ndrop, seq]
        if depth + 1 < H and free_count(nxt) and nd - 4 * (H - depth - 1) <= limit:
            search(nxt, depth + 1, nb_left, nd, ndrop, seq)

    def search(units, depth, nb_left, debt, drop, seq):
        kb = bond_cut(units, n)
        if kb is not None:
            attempt(units, kb, depth, nb_left, debt, drop, seq)
        if nb_left and depth + 1 < H:
            for k in range(1, len(units) + 1):
                if k != kb:
                    attempt(units, k, depth, nb_left - 1, debt, drop, seq)

    search(units, 0, NB, 0, 0, [])
    return best[3] if best[0] <= limit else None


def look_player(H):
    """look with horizon H: attach3, except that where attach3 would attach it
    plays the least-debt non-losing continuation of at most H flips whose first
    flip is the only non-bonding one, when there is one
    (notebook/stuck-top-lookahead.md). After that first flip every flip is
    forced (Lemma 1), so a longer horizon costs little."""
    def chooser(units, n, stats):
        word, tag = choose3(units, n, stats)
        if tag not in ('attach', 'attach-K'):
            return word, tag
        seq = short_search(units, n, H=H)
        if seq is None:
            return word, tag
        return [(lambda k: lambda u: k)(k) for k in seq], 'look-%d' % len(seq)
    return chooser


choose_look = look_player(4)
choose_look8 = look_player(8)


def hybrid_player(H=8):
    """hyb: look with horizon H, except that at a deep stuck top it joins J and
    W the hard way (flip J, then the BB join; debt exactly 1) when the chain of
    blocks facing away from each other ends at W, that is, when the exterior of
    W's top value is free or absent; otherwise it attaches
    (notebook/stuck-top-lookahead.md, section 7)."""
    base = look_player(H)

    def chooser(units, n, stats):
        word, tag = base(units, n, stats)
        if tag not in ('attach', 'attach-K'):
            return word, tag
        J = units[0][1]
        W = units[unit_of(units, outer_neighbour(J, J[0], n))][1]
        e = outer_neighbour(W, W[0], n)
        if e is not None and end_kind(units, e) != 'free':
            return word, tag
        wtop, Jm = W[0], J[-1]
        return [lambda u: 1, lambda u: unit_of(u, wtop) + 1, lambda u: unit_of(u, Jm)], 'tb-join'
    return chooser


choose_hyb8 = hybrid_player(8)


def look_variant(deep):
    """Experimental variants of look that never attach: at a deep stuck top
    they pay exactly 1 instead (notebook/stuck-top-lookahead.md, section 6).
    deep = 1 joins J and W the hard way (flip J, then the BB join), 2 plays the
    least-debt continuation of debt at most 1, 3 flips J and plays C2 on its
    free side. Mirrors lookD1..lookD3 of src/unit_game_campaign.c."""
    def chooser(units, n, stats):
        word, tag = choose_look(units, n, stats)
        if tag not in ('attach', 'attach-K'):
            return word, tag
        J = units[0][1]
        if deep == 1:
            W = units[unit_of(units, outer_neighbour(J, J[0], n))][1]
            wtop, Jm = W[0], J[-1]
            return [lambda u: 1, lambda u: unit_of(u, wtop) + 1, lambda u: unit_of(u, Jm)], 'tb-join'
        if deep == 2:
            seq = short_search(units, n, limit=1)
            if seq is None:
                return word, tag
            return [(lambda k: lambda u: k)(k) for k in seq], 'pay-%d' % len(seq)
        qs = outer_neighbour(J, J[-1], n)
        r = qs ^ 1
        if unit_of(units, r) > unit_of(units, qs):
            rest = [lambda u: unit_of(u, r) + 1, lambda u: unit_of(u, qs)]
        else:
            rest = [lambda u: unit_of(u, qs) + 1, lambda u: unit_of(u, r)]
        return [lambda u: 1, lambda u: unit_of(u, qs)] + rest, 'flip-C2'
    return chooser


def play(P, verbose=False, chooser=None):
    chooser = chooser or choose
    n = len(P)
    units = initial_units(P)
    nu0 = unit_nu(units)
    stats = Counter()
    cuts = []
    while free_count(units):
        before = unit_nu(units)
        word, tag = chooser(units, n, stats)
        units, c = run(units, word, n)
        cuts += c
        stats[tag] += 1
        stats['debt:' + tag] += len(c) - (before - unit_nu(units))
        if verbose:
            print(tag, len(c), before - unit_nu(units))
    debt = len(cuts) - (nu0 - 2 * len(units))
    return debt, cuts, stats


if __name__ == '__main__':
    import json
    P = json.loads(sys.argv[1])
    d, c, s = play(P, verbose=True)
    print('debt', d, dict(s))
