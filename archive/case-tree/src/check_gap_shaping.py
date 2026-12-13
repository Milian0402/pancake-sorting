"""Route 1 of notebook/half-free-tops.md, section 7: how cheaply can the gap
between a half-free top and its loose exterior be shaped into a single free
value (the free case of Proposition 12)? Prints two counters: the cheapest
Phi-debt of a 1- or 2-move shaping from random half-free-like positions, and
how often the disciplined Phi player meets the free case when it attaches.
"""
import sys, random
sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parent))
from collections import Counter
from check_attach_coupling import half_free_tops
from unit_game import unit_flip, unit_of, outer_neighbour
from probe_unit_game import phi, phi_step, free_units, resolving_word, attached_count
from attach_strategy import end_kind, well_oriented_pairs
from unit_game import initial_units

def coupled_ready(u, n):
    """Top block with free, uncredited bottom-side exterior two units below,
    with a single free unit between them."""
    if u[0][0] != 'B' or len(u) < 3:
        return False
    J = u[0][1]; qs = outer_neighbour(J, J[-1], n)
    if qs is None or u[2] != ('F', [qs]) or u[1][0] != 'F':
        return False
    return end_kind(u, qs ^ 1) == 'free'

def min_shaping_debt(u, n, depth=2):
    if coupled_ready(u, n):
        return 0
    best = None
    base = phi(u, n)
    for a in range(1, len(u) + 1):
        ua = unit_flip(u, a, n)
        if coupled_ready(ua, n):
            d = 1 - (base - phi(ua, n)); best = d if best is None else min(best, d)
        if depth >= 2:
            for b in range(1, len(ua) + 1):
                ub = unit_flip(ua, b, n)
                if coupled_ready(ub, n):
                    d = 2 - (base - phi(ub, n)); best = d if best is None else min(best, d)
    return best

rng = random.Random(1); hist = Counter()
for units, n, qs in half_free_tops(rng, 1500):
    d = min_shaping_debt(units, n)
    hist['unreachable in 2' if d is None else f'shaping debt {d}'] += 1
print('random half-free-like positions:', dict(sorted(hist.items())))

# how often do real plays meet the free case at the moment they attach?
rng = random.Random(2); seen = Counter()
for t in range(300):
    m = rng.choice(range(16, 41, 2)); P = rng.sample(range(m), m)
    u = initial_units(P)
    while free_units(u):
        _, seq, after, score = phi_step(u, m)
        if u[0][0] == 'B' and len(seq) == 2 and attached_count(after, m) > attached_count(u, m) and score == 0:
            seen['attach moves'] += 1
            seen['already single-free gap' if coupled_ready(u, m) else 'longer gap'] += 1
        if score < 0:
            w = resolving_word(u, m)
            if w is not None:
                after = u
                for f in w: after = unit_flip(after, f(after), m)
        u = after
print('attach moments in disciplined phi plays:', dict(seen))
