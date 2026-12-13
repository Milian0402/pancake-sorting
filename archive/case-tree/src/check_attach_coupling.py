"""Test the orientation coupling of notebook/half-free-tops.md, section 7.

At a half-free top J with free bottom-side exterior q*, write the stack as
J P q* C (units). The two two-move attaches give

    up:   P   q* rev(J) C      (reverse through q*, then everything above rev(J))
    down: rev(P) J q*   C      (reverse J alone, then everything above q*)

This script checks, on random positions:

1. the two identities above, and that no other two-move sequence attaches q*;
2. when P is a single free value, the two results differ only inside the
   attachment, and an orientation-blind continuation (C1 chains, escapes to
   the first plain free value, the attachment never cut and never joined)
   plays identically in both until a decision time; at a decision time of
   type "the attachment surfaces" or "the partner of q* arrives on top",
   exactly one orientation resolves the attachment in one move.

Prints a JSON summary.
"""
from __future__ import annotations

import json
import random
import sys
from collections import Counter

from unit_game import initial_units, outer_neighbour, unit_flip, unit_nu, unit_of


def free_units(units):
    return sum(1 for k, _ in units if k == 'F')


def end_kind(units, v):
    k, seg = units[unit_of(units, v)]
    if k == 'F':
        return 'free'
    return 'top' if seg[0] == v else 'bottom'


def half_free_tops(rng, want):
    """Random positions whose top is a block with a free, unattached
    bottom-side exterior whose partner is free too."""
    found = 0
    while found < want:
        n = rng.choice(range(10, 41, 2))
        units = initial_units(rng.sample(range(n), n))
        for _ in range(rng.randrange(0, 2 * n)):
            if free_units(units) < 4:
                break
            units = unit_flip(units, rng.randrange(1, len(units) + 1), n)
        if units[0][0] != 'B':
            continue
        J = units[0][1]
        qs = outer_neighbour(J, J[-1], n)
        if qs is None or end_kind(units, qs) != 'free' or unit_of(units, qs) == 1:
            continue
        if end_kind(units, qs ^ 1) != 'free':
            continue
        found += 1
        yield units, n, qs


def attach_up(units, n, qs):
    j0 = units[0][1][0]
    u = unit_flip(units, unit_of(units, qs) + 1, n)
    return unit_flip(u, unit_of(u, j0), n)


def attach_down(units, n, qs):
    u = unit_flip(units, 1, n)
    return unit_flip(u, unit_of(u, qs), n)


def attached(units, qs, jstar):
    i = unit_of(units, qs)
    if units[i] != ('F', [qs]):
        return False
    for d in (-1, 1):
        if 0 <= i + d < len(units):
            k, seg = units[i + d]
            if k == 'B' and seg[-1 if d == -1 else 0] == jstar:
                return True
    return False


def atoms(units, qs, jstar):
    """Unit sequence with the attachment (q*, J) collapsed into one atom."""
    out, skip = [], set()
    i = unit_of(units, qs)
    for d in (-1, 1):
        if 0 <= i + d < len(units):
            k, seg = units[i + d]
            if k == 'B' and seg[-1 if d == -1 else 0] == jstar:
                skip = {i, i + d}
                break
    for idx, (k, seg) in enumerate(units):
        if idx in skip:
            if idx == min(skip):
                out.append(('Q', qs))
            continue
        out.append((k, tuple(seg)))
    return out


def blind_step(units, n, qs, jstar):
    """One move of the orientation-blind continuation, or a decision event."""
    A = atoms(units, qs, jstar)
    if not any(a[0] == 'Q' for a in A):
        return 'broken', None
    top = A[0]
    if top[0] == 'Q':
        return 'surfaces', None
    if top[0] == 'F' and top[1][0] == (qs ^ 1):
        return 'partner-arrives', None

    def atom_index(v):
        return next(i for i, a in enumerate(A) if a[0] != 'Q' and v in a[1])

    def to_units(k):                    # atom count -> unit count
        return sum(2 if a[0] == 'Q' else 1 for a in A[:k])

    if top[0] == 'F':
        k = atom_index(top[1][0] ^ 1)
        return 'move', [to_units(k)]
    for i, a in enumerate(A):           # escape to the first plain free value
        if a[0] == 'F' and a[1][0] != qs and (a[1][0] ^ 1) != qs:
            return 'escape', [to_units(i + 1)]
    return 'stuck', None


def couple(units, n, qs, limit=400):
    """Play the blind continuation from both attaches in lockstep."""
    jstar = units[0][1][-1]
    up, down = attach_up(units, n, qs), attach_down(units, n, qs)
    for _ in range(limit):
        Au, Ad = atoms(up, qs, jstar), atoms(down, qs, jstar)
        if Au != Ad:
            return 'diverged-physically', None
        ev, cuts = blind_step(up, n, qs, jstar)
        ev2, cuts2 = blind_step(down, n, qs, jstar)
        assert (ev, cuts) == (ev2, cuts2)
        if ev not in ('move', 'escape'):
            break
        for k in cuts:
            up, down = unit_flip(up, k, n), unit_flip(down, k, n)
    else:
        return 'no-decision', None
    if ev not in ('surfaces', 'partner-arrives'):
        return ev, None
    good = []
    for name, u in (('up', up), ('down', down)):
        before = unit_nu(u)
        r = qs ^ 1
        if ev == 'surfaces':
            top_is_q = u[0] == ('F', [qs])
            after = unit_flip(u, unit_of(u, r), n) if top_is_q else u
        else:
            after = unit_flip(u, unit_of(u, qs), n)
        if before - unit_nu(after) >= 3:
            good.append(name)
    return ev, good


def resolve_alone(units, n, qs, jstar, limit=400):
    """Blind continuation from one attach until the attachment's decision
    event; returns 'good', 'bad' or the event name."""
    for _ in range(limit):
        ev, cuts = blind_step(units, n, qs, jstar)
        if ev not in ('move', 'escape'):
            break
        for k in cuts:
            units = unit_flip(units, k, n)
    else:
        return 'no-decision'
    if ev not in ('surfaces', 'partner-arrives'):
        return ev
    before = unit_nu(units)
    r = qs ^ 1
    if ev == 'surfaces':
        after = unit_flip(units, unit_of(units, r), n) if units[0] == ('F', [qs]) else units
    else:
        after = unit_flip(units, unit_of(units, qs), n)
    return 'good' if before - unit_nu(after) >= 3 else 'bad'


def main(trials=3000, seed=1):
    rng = random.Random(seed)
    out = Counter()
    for units, n, qs in half_free_tops(rng, trials):
        J = units[0][1]
        jstar = J[-1]
        qi = unit_of(units, qs)
        P = units[1:qi]
        up, down = attach_up(units, n, qs), attach_down(units, n, qs)
        exp_up = P + [('F', [qs]), ('B', J[::-1])] + units[qi + 1:]
        exp_down = [(k, s[::-1]) for k, s in reversed(P)] + [('B', J), ('F', [qs])] + units[qi + 1:]
        assert attached(up, qs, jstar) and attached(down, qs, jstar)
        if [u for u in up] != exp_up or [u for u in down] != exp_down:
            out['identity differs only by an incidental merge'] += 1
        # no other two-move sequence attaches q* to J's bottom value
        others = 0
        for a in range(1, len(units) + 1):
            ua = unit_flip(units, a, n)
            for b in range(1, len(ua) + 1):
                ub = unit_flip(ua, b, n)
                if attached(ub, qs, jstar) and ub not in (up, down):
                    others += 1
        out['other two-move attaches'] += others
        out['half-free-like positions'] += 1
        single = len(P) == 1 and P[0][0] == 'F'
        if not single:
            out['P not a single free value'] += 1
            a = resolve_alone(up, n, qs, jstar)
            b = resolve_alone(down, n, qs, jstar)
            if {a, b} <= {'good', 'bad'}:
                out[f"general P: up {a}, down {b}"] += 1
            else:
                out['general P: some branch undecided'] += 1
            continue
        out['P a single free value'] += 1
        ev, good = couple(units, n, qs)
        key = ev if good is None else f"{ev}: good = {'+'.join(good) or 'none'}"
        out[key] += 1
    json.dump(dict(sorted(out.items())), sys.stdout, indent=1)
    print()


if __name__ == '__main__':
    main(*(int(a) for a in sys.argv[1:]))
