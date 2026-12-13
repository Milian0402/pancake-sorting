"""Follow every attachment of the attach players from creation to its end.

An attachment is a free value q stack-adjacent to a block whose facing end is
q's non-partner target neighbour w (src/attach_strategy.py). It is keyed by q.
After every single move the ledger records, for each attachment open before
the move, whether it survived, was *cashed* (q's pair formed next to the block
holding w), was *paired away* (q's pair formed elsewhere) or was *broken* (q
still free, no longer attached), and which macro did it.

Also replays the structural lemma of notebook/attachment-repayment.md: in a
position with no well-oriented block pair, no block lies above both of its
value neighbours, so every chain of value-adjacent blocks is cap-shaped in
depth.

Usage: python3 src/attach_ledger.py [--write] [--horizon]
"""
from __future__ import annotations

import json
import random
import sys
from collections import Counter, defaultdict
from pathlib import Path

from attach_strategy import (attachments, choose, choose2, choose3, choose_look, free_count,
                             well_oriented_pairs)
from unit_game import initial_units, outer_neighbour, unit_flip, unit_nu, unit_of

ROOT = Path(__file__).resolve().parents[1]
SUMMARY = ROOT / 'data' / 'unit_game' / 'attach_ledger_summary.json'
CHOOSERS = {'attach': choose, 'attach2': choose2, 'attach3': choose3, 'look': choose_look}


def other_neighbour(q, n):
    return next(x for x in ((q + 1) % n, (q - 1) % n) if x != (q ^ 1))


def attached_values(units, n):
    return {units[qi][1][0] for qi, _ in attachments(units, n)}


def ledger(P, chooser):
    """Macros (tag, debt, pairs formed) and attachment episodes of one play."""
    n = len(P)
    units = initial_units(P)
    stats = Counter()
    macros, episodes = [], []
    open_ep = {q: dict(q=q, start=0, start_tag='initial') for q in attached_values(units, n)}
    while free_count(units):
        nu_b, free_b = unit_nu(units), free_count(units)
        word, tag = chooser(units, n, stats)
        mi = len(macros)
        for f in word:
            units = unit_flip(units, f(units), n)
            now = attached_values(units, n)
            for q in [q for q in open_ep if q not in now]:
                kind, seg = units[unit_of(units, q)]
                how = ('broken' if kind == 'F' else
                       'cashed' if other_neighbour(q, n) in seg else 'paired-away')
                ep = open_ep.pop(q)
                ep.update(end=mi, end_tag=tag, how=how)
                episodes.append(ep)
            for q in now:
                if q not in open_ep:
                    open_ep[q] = dict(q=q, start=mi, start_tag=tag)
        macros.append(dict(tag=tag, debt=len(word) - (nu_b - unit_nu(units)),
                           pairs=(free_b - free_count(units)) // 2))
    for ep in open_ep.values():
        ep.update(end=len(macros), end_tag='end', how='open')
        episodes.append(ep)
    return macros, episodes


def summarize(P, chooser):
    macros, episodes = ledger(P, chooser)
    by_tag = defaultdict(lambda: [0, 0])
    for m in macros:
        by_tag[m['tag']][0] += 1
        by_tag[m['tag']][1] += m['debt']
    fates = Counter('%s -> %s by %s' % (e['start_tag'], e['how'], e['end_tag'])
                    for e in episodes if e['start_tag'].startswith('attach'))
    F = sum(m['pairs'] for m in macros)
    profile, cum, pairs = [], 0, 0
    marks = [F * k // 10 for k in range(1, 11)]
    for m in macros:
        cum += m['debt']
        pairs += m['pairs']
        while marks and pairs >= marks[0]:
            profile.append(cum)
            marks.pop(0)
    return dict(debt=sum(m['debt'] for m in macros), F0=F,
                macros={k: v for k, v in sorted(by_tag.items())},
                attach_fates=dict(sorted(fates.items())), debt_by_tenths=profile)


def chain_violations(units, n):
    """Blocks lying above both value neighbours (impossible when no pair is
    well oriented)."""
    blocks = {i for i, (k, _) in enumerate(units) if k == 'B'}
    bad = 0
    for i in blocks:
        seg = units[i][1]
        if len(seg) == n:
            continue
        nbrs = []
        for e in (seg[0], seg[-1]):
            o = outer_neighbour(seg, e, n)
            j = unit_of(units, o) if o is not None else None
            if j in blocks and j != i and len(seg) + len(units[j][1]) < n:
                nbrs.append(j)
        if len(nbrs) == 2 and i < nbrs[0] and i < nbrs[1]:
            bad += 1
    return bad


def check_chain_lemma(stacks):
    stuck = violations = 0
    for P in stacks:
        n = len(P)
        for chooser in CHOOSERS.values():
            units, stats = initial_units(P), Counter()
            while free_count(units):
                if not well_oriented_pairs(units, n):
                    stuck += 1
                    violations += chain_violations(units, n)
                word, _ = chooser(units, n, stats)
                for f in word:
                    units = unit_flip(units, f(units), n)
    return stuck, violations


def best_continuation(units, n, H):
    """Shortest sequence of at most H unit-boundary flips that lowers nu and
    has debt (flips minus drop) at most 0. Returns its length, or None."""
    def dfs(units, depth, limit, debt, drop):
        for k in range(1, len(units) + 1):
            nxt = unit_flip(units, k, n)
            d = unit_nu(units) - unit_nu(nxt)
            if drop + d >= 1 and debt + 1 - d <= 0:
                return True
            if (depth + 1 < limit and free_count(nxt)
                    and debt + 1 - d - 4 * (limit - depth - 1) <= 0
                    and dfs(nxt, depth + 1, limit, debt + 1 - d, drop + d)):
                return True
        return False
    for h in range(1, H + 1):
        if dfs(units, 0, h, 0, 0):
            return h
    return None


def horizon_census(H=4, max_units=40):
    """At every position where the attach player attaches (on the campaign
    stacks and 200 random stacks, positions with at most max_units units),
    the shortest non-losing continuation."""
    rows = json.loads((ROOT / 'data' / 'unit_game' / 'campaign_instances.json').read_text())['instances']
    rng = random.Random(4)
    stacks = [r['stack'] for r in rows] + [rng.sample(range(n), n) for n in
                                           (rng.choice(range(20, 81, 2)) for _ in range(200))]
    census = Counter()
    for P in stacks:
        n = len(P)
        units, stats = initial_units(P), Counter()
        while free_count(units):
            word, tag = choose(units, n, stats)
            if tag == 'attach' and len(units) <= max_units:
                census[best_continuation(units, n, H)] += 1
            for f in word:
                units = unit_flip(units, f(units), n)
    return census


def hard_stacks():
    """The campaign's grown stacks and the stacks grown against attach2 and
    attach3 (data/unit_game/attach_repair_instances.json)."""
    hard = {}
    for name in ('campaign_instances.json', 'attach_repair_instances.json', 'look_instances.json'):
        for r in json.loads((ROOT / 'data' / 'unit_game' / name).read_text())['instances']:
            if r['stack'] not in hard.values():
                hard[r['name']] = r['stack']
    return hard


def build_summary():
    hard = hard_stacks()
    out: dict = dict(description=(
        "Attachment ledger of notebook/attachment-repayment.md. For the attach player, the "
        "repaired attach2 and attach3 players and the look player on every grown stack: debt by macro type, the fate "
        "of every attachment created by an attach move, and the cumulative debt after each tenth "
        "of the pairs. Also: macros with positive debt on a wider sample, the chain lemma replay, "
        "and the short-continuation census at the attach player's attach positions. Regenerate "
        "with python3 src/attach_ledger.py --write."), players={})
    for who, chooser in CHOOSERS.items():
        out['players'][who] = {name: summarize(P, chooser) for name, P in hard.items()}
    rng = random.Random(23)
    stacks = list(hard.values()) + [rng.sample(range(n), n) for n in rng.choices(range(10, 81, 2), k=200)]
    positive = {}
    for who, chooser in CHOOSERS.items():
        c = Counter()
        for P in stacks:
            for m in ledger(P, chooser)[0]:
                if m['debt'] > 0:
                    c['%s %+d' % (m['tag'], m['debt'])] += 1
        positive[who] = dict(sorted(c.items()))
    out['positive_debt_macros'] = dict(stacks=len(stacks), by_player=positive)
    stuck, violations = check_chain_lemma(stacks)
    out['chain_lemma'] = dict(stacks=len(stacks), positions_without_well_oriented_pair=stuck,
                              blocks_above_both_neighbours=violations)
    census = horizon_census(H=4, max_units=40)
    out['short_continuations'] = dict(
        horizon=4, max_units=40,
        positions_by_shortest_non_losing_length={('none' if h is None else str(h)): c
                                                 for h, c in census.items()})
    return out


def main():
    out = build_summary()
    if '--write' in sys.argv:
        SUMMARY.write_text(json.dumps(out, indent=1, sort_keys=True) + '\n')
    for who, res in out['players'].items():
        for name, s in res.items():
            print(f"{who:8s} {name:22s} debt {s['debt']:4d}  by tenths {s['debt_by_tenths']}")
            for fate, c in s['attach_fates'].items():
                print(f'           {c:3d}  {fate}')
    for key in ('positive_debt_macros', 'chain_lemma', 'short_continuations'):
        print(key, out[key])
    if '--horizon' in sys.argv:
        census = horizon_census(H=3, max_units=120)
        print('shortest non-losing continuation (horizon 3, up to 120 units):',
              {('none' if h is None else h): c for h, c in census.items()})
    return out


if __name__ == '__main__':
    main()
