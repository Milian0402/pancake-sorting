"""The unit game: Hunter's paired potential played on units, for any stack.

A stack is a list of the values 0..n-1 (n even), top first. Partners are
(2i, 2i+1); target adjacency is cyclic. The unit game starts from the Hunter
blocks of the stack and makes every free value a unit of its own, even when
it is physically attached to a block or cross-paired. Every move reverses a
whole number of top units. A bond is recognised only at the cut of a move:
two partner values, or two blocks whose facing values are target-adjacent.
Every other target adjacency is ignored.

See notebook/unit-game-reduction.md for the statement this module replays:
the physical sorting cost is at most nu_0 + (unit-game debt) + 4.
"""
from __future__ import annotations


def tadj(a: int, b: int, n: int) -> bool:
    return (a - b) % n in (1, n - 1)


def runs(P, n):
    """Maximal stack intervals of target-adjacent values."""
    out, cur = [], [P[0]]
    for x in P[1:]:
        if tadj(cur[-1], x, n):
            cur.append(x)
        else:
            out.append(cur)
            cur = [x]
    out.append(cur)
    return out


def hunter_counts(P):
    """(S, B): free values and Hunter blocks, cyclic target, fixed partners."""
    n = len(P)
    S = B = 0
    for r in runs(P, n):
        vals = set(r)
        inside = [v for v in r if (v ^ 1) in vals]
        S += len(r) - len(inside)
        B += 1 if inside else 0
    return S, B


def hunter_nu(P):
    S, B = hunter_counts(P)
    return 3 * S // 2 + 2 * B


def initial_units(P):
    """Hunter blocks as units, every free value as a unit of its own."""
    n = len(P)
    units = []
    for r in runs(P, n):
        vals = set(r)
        i = 0
        while i < len(r):
            if (r[i] ^ 1) in vals:
                j = i
                while j < len(r) and (r[j] ^ 1) in vals:
                    j += 1
                units.append(('B', r[i:j]))
                i = j
            else:
                units.append(('F', [r[i]]))
                i += 1
    return units


def physical(units):
    return [v for _, seg in units for v in seg]


def unit_nu(units):
    free = sum(1 for k, _ in units if k == 'F')
    blocks = len(units) - free
    assert free % 2 == 0
    return 3 * (free // 2) + 2 * blocks


def bonded(x, y, n):
    """Two stack-adjacent units (x above y) that may merge into one block unit."""
    (kx, a), (ky, b) = x, y
    if kx == 'F' and ky == 'F':
        return a[0] == (b[0] ^ 1)
    return kx == 'B' and ky == 'B' and tadj(a[-1], b[0], n)


def unit_flip(units, k, n, merge='all'):
    """Reverse the first k units, then merge bonded neighbours.

    merge='cut' recognises only the bond created at the cut. merge='all' also
    merges any other stack-adjacent units that now form a bond; this happens
    when a new pair lands next to a matching block end (the C1-attach bonus,
    and the last step of C2). Both rules are sound (Lemma A of the note).
    """
    if not 1 <= k <= len(units):
        raise ValueError("cut outside the stack")
    new = [(kind, seg[::-1]) for kind, seg in reversed(units[:k])] + units[k:]
    if merge == 'cut':
        if k < len(new) and bonded(new[k - 1], new[k], n):
            new[k - 1:k + 1] = [('B', new[k - 1][1] + new[k][1])]
        return new
    i = 0
    while i + 1 < len(new):
        if bonded(new[i], new[i + 1], n):
            new[i:i + 2] = [('B', new[i][1] + new[i + 1][1])]
            i = max(i - 1, 0)
        else:
            i += 1
    return new


def physical_cut(units, k):
    return sum(len(seg) for _, seg in units[:k])


def unit_of(units, v):
    for i, (_, seg) in enumerate(units):
        if v in seg:
            return i
    raise KeyError(v)


def outer_neighbour(seg, end, n):
    vals = set(seg)
    c = [w for w in ((end + 1) % n, (end - 1) % n) if w not in vals]
    return c[0] if c else None


def reference_phase1(units, n, merge='all'):
    """A deliberately simple controller: C1, C3, flip-then-C3, else escape.

    Returns (units, physical cuts, move log). It only demonstrates that the
    unit game is playable on arbitrary stacks; it is not a good controller.
    """
    cuts, log = [], []

    def go(k):
        nonlocal units
        cuts.append(physical_cut(units, k))
        units = unit_flip(units, k, n, merge)

    while any(kind == 'F' for kind, _ in units):
        kind, seg = units[0]
        before, start = unit_nu(units), len(cuts)
        if kind == 'F':
            go(unit_of(units, seg[0] ^ 1))
            tag = 'C1'
        else:
            q = outer_neighbour(seg, seg[0], n)
            qs = outer_neighbour(seg, seg[-1], n)
            qi = None if q is None else unit_of(units, q)
            qsi = None if qs is None else unit_of(units, qs)
            if qi is not None and units[qi][0] == 'B' and units[qi][1][0] == q:
                go(qi)
                tag = 'C3'
            elif qsi is not None and units[qsi][0] == 'B' and units[qsi][1][0] == qs:
                go(1)
                go(unit_of(units, qs))
                tag = 'flip-C3'
            else:
                z = next(i for i, (k, _) in enumerate(units) if k == 'F')
                go(z + 1)
                go(unit_of(units, units[0][1][0] ^ 1))
                tag = 'escape'
        log.append((tag, len(cuts) - start, before - unit_nu(units)))
    return units, cuts, log


def atom_word(units, n):
    """Signed atoms (label, sign, weight), labels 1..m in cyclic target order."""
    info = []
    for _, seg in units:
        vals = set(seg)
        if len(vals) == n:
            start = seg[0]
        else:
            start = next(v for v in seg if (v - 1) % n not in vals)
        info.append((start, 1 if seg[0] == start else -1, len(seg)))
    order = sorted(range(len(info)), key=lambda i: info[i][0])
    label = {i: r + 1 for r, i in enumerate(order)}
    return [(label[i], info[i][1], info[i][2]) for i in range(len(info))]


def all_block_phase(word, P):
    """Theorem 2.1 of notebook/record-proof.md on weighted signed atoms.

    Atoms are contracted after every reduction. Returns (physical cuts, stack).
    """
    m = len(word)
    W = [(lab, lab, s, w) for lab, s, w in word]
    cuts = []

    def pf(k):
        nonlocal P, W
        cut = sum(x[3] for x in W[:k])
        cuts.append(cut)
        P = P[:cut][::-1] + P[cut:]
        W = [(x[0], x[1], -x[2], x[3]) for x in reversed(W[:k])] + W[k:]

    def bond(a, b):
        return (a[2] == 1 and b[2] == 1 and b[0] == a[1] + 1) or \
               (a[2] == -1 and b[2] == -1 and a[0] == b[1] + 1)

    def contract():
        i = 0
        while i + 1 < len(W):
            if bond(W[i], W[i + 1]):
                a, b = W[i], W[i + 1]
                W[i:i + 2] = [(min(a[0], b[0]), max(a[1], b[1]), a[2], a[3] + b[3])]
            else:
                i += 1

    contract()
    while True:
        fz = len(W) - (1 if W[-1][2] == 1 and W[-1][1] == m else 0)
        if fz == 0:
            return cuts, P
        order = sorted(range(fz), key=lambda i: W[i][0])
        rank = {i: r + 1 for r, i in enumerate(order)}
        pos = {rank[i]: i for i in range(fz)}
        sign = {rank[i]: W[i][2] for i in range(fz)}
        lo = {rank[i]: W[i][0] for i in range(fz)}

        def at(label_lo):
            return next(i for i, x in enumerate(W) if x[0] == label_lo)

        r = fz
        if r == 1:
            pf(1)
        elif sign[r] == 1:                                 # Reduction I
            pf(pos[r] + 1)
            pf(r)
        elif any(sign[k] == 1 for k in range(1, r + 1)):   # Reduction II
            k = max(k for k in range(1, r + 1) if sign[k] == 1)
            if pos[k] < pos[k + 1]:
                pf(pos[k + 1] + 1)
                pf(at(lo[k]))
            else:
                pf(pos[k] + 1)
                pf(at(lo[k + 1]))
        elif any(pos[i + 1] < pos[i] for i in range(1, r)):  # Reduction III
            i = next(i for i in range(1, r) if pos[i + 1] < pos[i])
            pf(pos[i + 1] + 1)
            pf(at(lo[i]))
        else:                                              # -1, -2, ..., -r
            for _ in range(r):
                pf(r)
                pf(r - 1)
        contract()


def finish_cyclic_run(P):
    """Cuts taking one cyclic target run to the identity (at most four)."""
    n = len(P)
    target = list(range(n))
    frontier, seen = [(P, [])], {tuple(P)}
    for _ in range(5):
        nxt = []
        for Q, word in frontier:
            if Q == target:
                return word
            for k in range(2, n + 1):
                R = Q[:k][::-1] + Q[k:]
                if tuple(R) not in seen and len(runs(R, n)) <= 2:
                    seen.add(tuple(R))
                    nxt.append((R, word + [k]))
        frontier = nxt
    raise AssertionError("one cyclic run is not within four flips of the identity")


def complete_sort(P, phase1_cuts, merge='all'):
    """Physical sorting word: a unit-game Phase 1, then Theorem 2.1, then <= 4.

    phase1_cuts are physical prefix lengths. Returns a dict with the word and
    the accounting: nu0, Phase-1 flips, blocks handed over, unit-game debt.
    """
    n = len(P)
    units = initial_units(P)
    nu0 = unit_nu(units)
    assert nu0 == hunter_nu(P)
    for cut in phase1_cuts:
        bounds = [physical_cut(units, k) for k in range(len(units) + 1)]
        if cut not in bounds or cut < 1:
            raise ValueError(f"cut {cut} is not at a unit boundary")
        units = unit_flip(units, bounds.index(cut), n, merge)
    if any(kind == 'F' for kind, _ in units):
        raise ValueError("Phase 1 left free values")
    B1 = len(units)
    p2, Q = all_block_phase(atom_word(units, n), physical(units))
    assert len(p2) <= 2 * B1
    p3 = finish_cyclic_run(Q)
    word = list(phase1_cuts) + p2 + p3
    S = list(P)
    for k in word:
        S = S[:k][::-1] + S[k:]
    assert S == list(range(n))
    debt = len(phase1_cuts) - (nu0 - 2 * B1)
    return dict(word=word, nu0=nu0, phase1=len(phase1_cuts), blocks=B1,
                phase2=len(p2), finish=len(p3), debt=debt)
