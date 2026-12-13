"""Exploratory probes of the unit game: myopic controllers, a beam player, an adversary.

Nothing here is a proof. The probes measure how much Phase-1 debt an
adversarial stack can force on concrete players:

  debt = Phase-1 flips - (nu_0 - 2 B_1)

where B_1 counts blocks left at the end of Phase 1. To improve the bound,
a player must keep debt below or equal to alpha F_0 + B_0 + O(1) with
alpha < 3/11 (notebook/record-proof.md, Theorem 6.1).

Usage:
  python3 src/probe_unit_game.py myopic N ITERS SEED     anneal against the myopic player
  python3 src/probe_unit_game.py rollout N ITERS SEED    anneal against the rollout player
  python3 src/probe_unit_game.py attach N ITERS SEED     anneal against the attach player
  python3 src/probe_unit_game.py portfolio N ITERS SEED  anneal against the best of attach, phi, disciplined
  python3 src/probe_unit_game.py beam N ITERS SEED WIDTH anneal against the beam player
  python3 src/probe_unit_game.py certify NAME WIDTH STACK   certificate row for one stack
"""
from __future__ import annotations

import math
import random
import sys

from unit_game import (hunter_counts, initial_units, outer_neighbour, physical_cut,
                       tadj, unit_flip, unit_nu, unit_of)


def free_units(units):
    return sum(1 for k, _ in units if k == 'F')


def top_alive(units, n):
    """The top has a move of net >= 0 from the C1-C3 table."""
    kind, seg = units[0]
    if kind == 'F':
        return True
    for end in (seg[0], seg[-1]):
        q = outer_neighbour(seg, end, n)
        if q is None:
            return True
        i = unit_of(units, q)
        if units[i][0] == 'F' or units[i][1][0] == q:
            return True
    return False


def landings(units, n):
    """Unit cuts at which a flip bonds the current top unit."""
    kind, seg = units[0]
    out = []
    for i in range(1, len(units)):
        k2, s2 = units[i]
        if kind == 'F' and k2 == 'F' and s2[0] == (seg[0] ^ 1):
            out.append(i)
        elif kind == 'B' and k2 == 'B' and tadj(seg[0], s2[0], n):
            out.append(i)
    return out


def attached_count(units, n):
    """Unformed partner pairs with at least one value stack-adjacent to a block
    whose facing value is target-adjacent to it. Only one attachment per pair
    can be cashed, so a pair is credited once."""
    pairs = set()
    for i, (k, seg) in enumerate(units):
        if k != 'F':
            continue
        q = seg[0]
        if i > 0 and units[i - 1][0] == 'B' and tadj(units[i - 1][1][-1], q, n):
            pairs.add(q >> 1)
        elif i + 1 < len(units) and units[i + 1][0] == 'B' and tadj(units[i + 1][1][0], q, n):
            pairs.add(q >> 1)
    return len(pairs)


def phi(units, n):
    """nu minus two per attached pair: an attachment is half a join."""
    return unit_nu(units) - 2 * attached_count(units, n)


def phi_step(units, n):
    """The myopic search, scored with phi instead of nu."""
    base = phi(units, n)
    nu_base = unit_nu(units)
    L = len(units)
    best = None

    def consider(seq, after):
        nonlocal best
        drop = base - phi(after, n)
        if drop <= 0 and unit_nu(after) == nu_base:
            return
        score = drop - len(seq)
        val = score + (0.6 if top_alive(after, n) else 0.0) + 1e-3 * (nu_base - unit_nu(after))
        if best is None or val > best[0]:
            best = (val, seq, after, score)

    for a in range(1, L + 1):
        ua = unit_flip(units, a, n)
        consider((a,), ua)
        for b in range(1, len(ua) + 1):
            consider((a, b), unit_flip(ua, b, n))
    if best is None or best[3] < 0:
        for a in range(1, L + 1):
            ua = unit_flip(units, a, n)
            for b in range(1, len(ua) + 1):
                ub = unit_flip(ua, b, n)
                for c in landings(ub, n):
                    consider((a, b, c), unit_flip(ub, c, n))
    return best


def resolving_word(units, n):
    """At an E1 or E2 position, the cash that forms the attached pair (one unit
    of Phi-debt, paid once per attachment). None elsewhere."""
    from attach_strategy import attachments, cash_word
    kind, seg = units[0]
    if kind == 'F':
        p = seg[0] ^ 1
        pi = unit_of(units, p)
        atts = attachments(units, n)
        if any(qi == pi and ki == pi - 1 for qi, ki in atts) and not any(qi == 0 for qi, _ in atts):
            return cash_word(units, pi, pi - 1, n)
        return None
    qs = outer_neighbour(seg, seg[-1], n)
    if qs is not None and len(units) > 1 and units[1] == ('F', [qs]):
        return [lambda u: 2, lambda u: unit_of(u, qs ^ 1)]
    return None


def phi_play(P, disciplined=False):
    """Returns (debt in nu, physical Phase-1 cuts). With disciplined=True a
    losing position that is E1 or E2 is answered by cashing the attachment."""
    n = len(P)
    units = initial_units(P)
    nu0 = unit_nu(units)
    cuts = []
    for _ in range(10 * n):
        if not free_units(units):
            break
        _, seq, _, score = phi_step(units, n)
        if disciplined and score < 0:
            word = resolving_word(units, n)
            if word is not None:
                for f in word:
                    k = f(units)
                    cuts.append(physical_cut(units, k))
                    units = unit_flip(units, k, n)
                continue
        for k in seq:
            cuts.append(physical_cut(units, k))
            units = unit_flip(units, k, n)
    else:
        raise RuntimeError("phi player did not finish")
    return len(cuts) - (nu0 - 2 * len(units)), cuts


def myopic_step(units, n):
    """Best macro of at most two flips (three if every shorter one loses).

    Score is potential drop minus flips, plus 0.6 if the new top is alive.
    Macros that drop nothing are not played, so the game always progresses.
    """
    base = unit_nu(units)
    L = len(units)
    best = None

    def consider(seq, after):
        nonlocal best
        drop = base - unit_nu(after)
        if drop == 0:
            return
        score = drop - len(seq)
        val = score + (0.6 if top_alive(after, n) else 0.0) + 1e-3 * drop
        if best is None or val > best[0]:
            best = (val, seq, after, score)

    for a in range(1, L + 1):
        ua = unit_flip(units, a, n)
        consider((a,), ua)
        for b in range(1, len(ua) + 1):
            consider((a, b), unit_flip(ua, b, n))
    if best[3] < 0:
        for a in range(1, L + 1):
            ua = unit_flip(units, a, n)
            for b in range(1, len(ua) + 1):
                ub = unit_flip(ua, b, n)
                for c in landings(ub, n):
                    consider((a, b, c), unit_flip(ub, c, n))
    return best


def myopic_play(P):
    """Returns (debt, physical Phase-1 cuts)."""
    n = len(P)
    units = initial_units(P)
    nu0 = unit_nu(units)
    cuts = []
    while free_units(units):
        _, seq, _, _ = myopic_step(units, n)
        for k in seq:
            cuts.append(physical_cut(units, k))
            units = unit_flip(units, k, n)
    return len(cuts) - (nu0 - 2 * len(units)), cuts


def myopic_candidates(units, n, keep):
    """The myopic player's macros, best first, at most `keep` of them."""
    base = unit_nu(units)
    L = len(units)
    found = {}

    def consider(seq, after):
        drop = base - unit_nu(after)
        if drop == 0:
            return
        val = drop - len(seq) + (0.6 if top_alive(after, n) else 0.0) + 1e-3 * drop
        key = tuple((k, tuple(s)) for k, s in after)
        if key not in found or val > found[key][0]:
            found[key] = (val, seq, after)

    for a in range(1, L + 1):
        ua = unit_flip(units, a, n)
        consider((a,), ua)
        for b in range(1, len(ua) + 1):
            consider((a, b), unit_flip(ua, b, n))
    if max(v for v, _, _ in found.values()) < 0:
        for a in range(1, L + 1):
            ua = unit_flip(units, a, n)
            for b in range(1, len(ua) + 1):
                ub = unit_flip(ua, b, n)
                for c in landings(ub, n):
                    consider((a, b, c), unit_flip(ub, c, n))
    return sorted(found.values(), key=lambda t: -t[0])[:keep]


def rollout_play(P, keep=6):
    """At every decision, play each of the myopic player's best `keep` macros,
    finish Phase 1 with the myopic player, and keep the macro that ends best."""
    n = len(P)
    units = initial_units(P)
    nu0 = unit_nu(units)
    cuts = []
    while free_units(units):
        best = None
        for _, seq, after in myopic_candidates(units, n, keep):
            u, flips = after, len(seq)
            while free_units(u):
                _, s2, u, _ = myopic_step(u, n)
                flips += len(s2)
            final = flips + 2 * len(u)
            if best is None or final < best[0]:
                best = (final, seq)
        for k in best[1]:
            cuts.append(physical_cut(units, k))
            units = unit_flip(units, k, n)
    return len(cuts) - (nu0 - 2 * len(units)), cuts


def beam_play(P, width=2000):
    """Beam search over all unit-boundary flips. Returns (debt, physical cuts).

    The ranking key is the running debt. The result is an upper bound on the
    optimal unit-game debt of P, certified by the returned word.
    """
    n = len(P)
    u0 = initial_units(P)
    nu0 = unit_nu(u0)

    def key(units):
        return tuple((k, tuple(s)) for k, s in units)

    frontier = [(0, u0, ())]
    seen = {key(u0): 0}
    best = None
    for _ in range(3 * n):
        nxt = []
        for flips, u, word in frontier:
            for k in range(1, len(u) + 1):
                v = unit_flip(u, k, n)
                f = flips + 1
                kv = key(v)
                if kv in seen and seen[kv] <= f:
                    continue
                seen[kv] = f
                w = word + (physical_cut(u, k),)
                if not free_units(v):
                    debt = f - (nu0 - 2 * len(v))
                    if best is None or debt < best[0]:
                        best = (debt, list(w))
                    continue
                nxt.append((f, v, w))
        if not nxt:
            break
        nxt.sort(key=lambda t: t[0] - (nu0 - unit_nu(t[1])))
        frontier = nxt[:width]
    return best


def anneal(n, score, iters, rng):
    """Simulated annealing over stacks, maximising score(P) = debt - B_0."""
    P = list(range(n))
    rng.shuffle(P)
    cur = (score(P), P)
    best = cur
    for it in range(iters):
        T = 0.03 ** (it / max(iters - 1, 1))
        Q = cur[1][:]
        i, j = sorted(rng.sample(range(n), 2))
        r = rng.random()
        if r < .4:
            Q[i], Q[j] = Q[j], Q[i]
        elif r < .7:
            Q[i:j + 1] = Q[i:j + 1][::-1]
        else:
            Q.insert(j, Q.pop(i))
        sc = score(Q)
        if sc >= cur[0] or rng.random() < math.exp((sc - cur[0]) / T):
            cur = (sc, Q)
            if sc > best[0]:
                best = (sc, Q[:])
    return best


def certify(name, P, width=2000):
    """Myopic and beam Phase-1 words for P, completed to physical sorting words."""
    from unit_game import complete_sort
    row = dict(name=name, stack=P, F0=hunter_counts(P)[0] // 2, B0=hunter_counts(P)[1])
    plays = (('myopic', myopic_play(P)), ('rollout', rollout_play(P)), ('beam', beam_play(P, width)))
    for label, (debt, cuts) in plays:
        r = complete_sort(P, cuts)
        assert r['debt'] == debt
        row[label] = dict(phase1=cuts, debt=debt, total=len(r['word']))
    return row


def main(argv):
    if argv[0] == 'certify':
        import json
        print(json.dumps(certify(argv[1], json.loads(argv[3]), int(argv[2]))))
        return
    mode, n, iters, seed = argv[0], int(argv[1]), int(argv[2]), int(argv[3])
    rng = random.Random(seed)
    if mode == 'myopic':
        score = lambda P: myopic_play(P)[0] - hunter_counts(P)[1]
    elif mode == 'rollout':
        score = lambda P: rollout_play(P)[0] - hunter_counts(P)[1]
    elif mode == 'phi':
        score = lambda P: phi_play(P)[0] - hunter_counts(P)[1]
    elif mode == 'phi-disciplined':
        score = lambda P: phi_play(P, True)[0] - hunter_counts(P)[1]
    elif mode == 'portfolio':
        from attach_strategy import play as attach_play
        score = lambda P: min(attach_play(P)[0], phi_play(P)[0], phi_play(P, True)[0]) - hunter_counts(P)[1]
    elif mode == 'attach':
        from attach_strategy import play as attach_play
        score = lambda P: attach_play(P)[0] - hunter_counts(P)[1]
    else:
        width = int(argv[4]) if len(argv) > 4 else 200
        score = lambda P: beam_play(P, width)[0] - hunter_counts(P)[1]
    sc, P = anneal(n, score, iters, rng)
    F0 = hunter_counts(P)[0] // 2
    print(f"{mode} n={n}: worst debt - B0 found = {sc}, F0 = {F0}, per pair {sc / F0:.3f}")
    print("stack:", P)


if __name__ == '__main__':
    main(sys.argv[1:])


def certify_attach(name, P):
    """Phase-1 words of the attach, Phi-greedy and disciplined players for P,
    completed to physical sorting words."""
    from attach_strategy import play as attach_play
    from unit_game import complete_sort
    row = dict(name=name, stack=P, F0=hunter_counts(P)[0] // 2, B0=hunter_counts(P)[1])
    d, c, _ = attach_play(P)
    plays = (('attach', (d, c)), ('phi', phi_play(P)), ('phi_disciplined', phi_play(P, True)))
    for label, (debt, cuts) in plays:
        r = complete_sort(P, cuts)
        assert r['debt'] == debt
        row[label] = dict(phase1=cuts, debt=debt, total=len(r['word']))
    return row
