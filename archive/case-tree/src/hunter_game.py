#!/usr/bin/env python3
"""Bounded-credit energy game for prefix-reversal sorting under Hunter's pairing potential.

Values live on the cycle Z_n (n even). Partner pairs are (2k, 2k+1). The target cycle
alternates partner edges (colour P) and non-partner edges (colour Q), so every value has
one external P-edge and one Q-edge. A maximal run is a path of the cycle; each of its two
end values has exactly one external edge, whose colour is determined by the run: a singleton
has both colours external; for a block, the external colour of each end is its 'type'.

Potential (doubled to stay integral): 2*nu = 3*S + 4*B, where S is the number of free values
(a value whose partner is not in its run: every singleton, every P-typed block end) and B is
the number of covered runs (runs containing a partner edge: every block except a PP pair of
length exactly two). A flip costs 2. Debt is tracked in the same units; a strategy with
running debt <= 2 flips (4 units) proves f(n) <= nu(init) - nu(terminal) + 2 + O(1).

Symbolic states are top-anchored unit lists: tokens and possibly-empty gaps. A token is
('s', id) or ('b', top_id, bot_id, top_type, bot_type, is_pair). Slots are (id, colour);
declared edges bind two free slots of the same colour. The adversary resolves every hidden
choice: junction merges at flips, the run revealed at the top after a flip, and observation
answers (coincidence with a free slot, fresh singleton in a gap, fresh block end in a gap).

The controller's action is: observe some free slots (adversary answers each), then flip at a
unit boundary, then forget tokens down to the cap. Every cycle of the game contains a flip,
so the energy lifting is well founded. Feasible with credit C iff E(root) <= 2C.
"""
from __future__ import annotations

import itertools
import sys
from functools import lru_cache

P, Q = "P", "Q"
OTHER = {P: Q, Q: P}


# ----------------------------------------------------------------------------- state basics

def slots_of(tok):
    """External slots of a token: list of (id, colour)."""
    if tok[0] == "s":
        return [(tok[1], P), (tok[1], Q)]
    _, a, b, ta, tb, _pair = tok
    return [(a, ta), (b, tb)]


def top_end(tok):
    return (tok[1], None) if tok[0] == "s" else (tok[1], tok[3])


def bot_end(tok):
    return (tok[1], None) if tok[0] == "s" else (tok[2], tok[4])


def end_slots(tok, which):
    """Slots available at the top ('top') or bottom ('bot') end of a token."""
    if tok[0] == "s":
        return [(tok[1], P), (tok[1], Q)]
    _, a, b, ta, tb, _ = tok
    return [(a, ta)] if which == "top" else [(b, tb)]


def reverse_tok(tok):
    if tok is None or tok[0] == "s":
        return tok
    _, a, b, ta, tb, pair = tok
    return ("b", b, a, tb, ta, pair)


def covered(tok):
    return tok[0] == "b" and not (tok[5] and tok[3] == P)


def token_pot(t):
    if t[0] == "s":
        return 3
    return 3 * ((t[3] == P) + (t[4] == P)) + 4 * covered(t)


def potential2(units):
    S = B = 0
    for t in units:
        if t is None:
            continue
        if t[0] == "s":
            S += 1
        else:
            S += (t[3] == P) + (t[4] == P)
            B += covered(t)
    return 3 * S + 4 * B


def canonical(units, edges):
    mapping = {}
    out = []
    for t in units:
        if t is None:
            if out and out[-1] is None:
                continue
            out.append(None)
            continue
        if t[0] == "s":
            if t[1] not in mapping:
                mapping[t[1]] = len(mapping)
            out.append(("s", mapping[t[1]]))
        else:
            _, a, b, ta, tb, pair = t
            for x in (a, b):
                if x not in mapping:
                    mapping[x] = len(mapping)
            out.append(("b", mapping[a], mapping[b], ta, tb, pair))
    while out and out[-1] is None:
        pass  # keep trailing gap: it represents the unexplored bottom
        break
    e = frozenset(
        tuple(sorted(((mapping[x], c), (mapping[y], d)))) for (x, c), (y, d) in edges
        if x in mapping and y in mapping
    )
    return tuple(out), e


def is_terminal(units, edges):
    toks = [t for t in units if t is not None]
    if len(toks) != 1 or None in units or toks[0][0] != "b":
        return False
    t = toks[0]
    return tuple(sorted(((t[1], t[3]), (t[2], t[4])))) in edges


def bound_slots(edges):
    return {s for e in edges for s in e}


def free_slots(units, edges):
    bs = bound_slots(edges)
    return [s for t in units if t is not None for s in slots_of(t) if s not in bs]


def components(units, edges):
    """Union-find over ids using block interiors and declared edges; returns parent map."""
    parent = {}

    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    def union(x, y):
        rx, ry = find(x), find(y)
        if rx != ry:
            parent[rx] = ry
            return True
        return False

    for t in units:
        if t is None:
            continue
        if t[0] == "s":
            parent.setdefault(t[1], t[1])
        else:
            parent.setdefault(t[1], t[1])
            parent.setdefault(t[2], t[2])
            union(t[1], t[2])
    for (x, _), (y, _) in edges:
        union(x, y)
    return parent, find, union


def would_close_cycle(units, edges, x, y):
    parent, find, _ = components(units, edges)
    return find(x) == find(y)


# ----------------------------------------------------------------------------- moves

def merge_tokens(X, Y, colour, next_id):
    """Merge token X (whose bottom end meets Y's top end) with Y along an edge of `colour`."""
    if X[0] == "s" and Y[0] == "s":
        # new pair: external colours are the other colour
        t = OTHER[colour]
        return ("b", X[1], Y[1], t, t, True), next_id
    if X[0] == "s":
        # X's far end is X itself, external colour = other colour
        _, a, b, ta, tb, _ = Y
        return ("b", X[1], b, OTHER[colour], tb, False), next_id
    if Y[0] == "s":
        _, a, b, ta, tb, _ = X
        return ("b", a, Y[1], ta, OTHER[colour], False), next_id
    _, a, b, ta, tb, _ = X
    _, c, d, tc, td, _ = Y
    return ("b", a, d, ta, td, False), next_id


def fresh_tokens(colour, next_id):
    """Fresh runs whose facing end has external colour `colour`, facing end first.

    Yields (token, ids_used) with the facing end as the TOP end of the token; caller may
    reverse if the facing end should be at the bottom."""
    s = ("s", next_id)
    yield s, 1
    # pair with both ends of this colour
    yield ("b", next_id, next_id + 1, colour, colour, True), 2
    # longer block: other end colour either
    for tc in (P, Q):
        yield ("b", next_id, next_id + 1, colour, tc, False), 2


def flip_outcomes(units, edges, k, next_id):
    """All adversarial outcomes of reversing the prefix of k units. Returns list of
    (units', edges', next_id')."""
    prefix = [reverse_tok(t) for t in reversed(units[:k])]
    rest = list(units[k:])
    X = prefix[-1]  # a token (top-anchored)
    assert X is not None
    xb = end_slots(X, "bot")
    outcomes = []

    def finish(pre, rst, eds, nid, drop):
        # reveal cascade: the new top must be a token (reveals are potential-neutral)
        u = pre + rst
        if u[0] is None:
            res = [([("s", nid)] + u, eds, nid + 1, drop)]
            for ta in (P, Q):
                res.append(([("b", nid, nid + 1, ta, ta, True)] + u, eds, nid + 2, drop))
                for tb in (P, Q):
                    res.append(([("b", nid, nid + 1, ta, tb, False)] + u, eds, nid + 2, drop))
            return res
        return [(u, eds, nid, drop)]

    bs = bound_slots(edges)

    def junction_with_token(pre, Y, rst_after, eds, nid):
        """pre ends with X; Y is the token right below; rst_after is what follows Y."""
        yt = end_slots(Y, "top")
        res = []
        bound_pair = None
        for sx in xb:
            for sy in yt:
                if sx[1] == sy[1] and tuple(sorted((sx, sy))) in eds:
                    bound_pair = (sx, sy)
        if bound_pair is not None:
            merged, nid2 = merge_tokens(pre[-1], Y, bound_pair[0][1], nid)
            eds2 = eds - {tuple(sorted(bound_pair))}
            drop = token_pot(pre[-1]) + token_pot(Y) - token_pot(merged)
            res.extend(finish(pre[:-1] + [merged], rst_after, eds2, nid2, drop))
            return res
        # no-merge branch always possible
        res.extend(finish(pre, [Y] + rst_after, eds, nid, 0))
        # merge branches on matching free colours
        for sx in xb:
            if sx in bs:
                continue
            for sy in yt:
                if sy in bs or sy[1] != sx[1]:
                    continue
                closing = would_close_cycle(units, edges, sx[0], sy[0])
                merged, nid2 = merge_tokens(pre[-1], Y, sx[1], nid)
                drop = token_pot(pre[-1]) + token_pot(Y) - token_pot(merged)
                if closing:
                    # the value cycle is complete: no hidden values exist, all gaps are empty
                    pre2 = [t for t in pre[:-1] if t is not None] + [merged]
                    rst2 = [t for t in rst_after if t is not None]
                    res.append((pre2 + rst2, eds, nid2, drop))
                else:
                    res.extend(finish(pre[:-1] + [merged], rst_after, eds, nid2, drop))
        return res

    if not rest:
        outcomes.extend(finish(prefix, [], edges, next_id, 0))
        return outcomes
    below = rest[0]
    if below is not None:
        outcomes.extend(junction_with_token(prefix, below, rest[1:], edges, next_id))
        return outcomes
    # below is a gap: it may be empty (junction with the next unit) or hold a hidden run
    if len(rest) > 1 and rest[1] is not None:
        outcomes.extend(junction_with_token(prefix, rest[1], rest[2:], edges, next_id))
    # nonempty gap, no merge
    outcomes.extend(finish(prefix, rest, edges, next_id, 0))
    # nonempty gap, merge with its hidden top run along a free colour of x
    for sx in xb:
        if sx in bs:
            continue
        for tok, used in fresh_tokens(sx[1], next_id):
            merged, nid2 = merge_tokens(prefix[-1], tok, sx[1], next_id + used)
            drop = token_pot(prefix[-1]) + token_pot(tok) - token_pot(merged)
            outcomes.extend(finish(prefix[:-1] + [merged], rest, edges, nid2, drop))
    return outcomes


def observe_outcomes(units, edges, slot, next_id):
    """Adversary answers 'where is the neighbour on slot (id, colour)?'."""
    x, c = slot
    bs = bound_slots(edges)
    res = []
    # coincidence with a free slot of the same colour on another token
    for t in units:
        if t is None:
            continue
        for sy in slots_of(t):
            if sy == slot or sy in bs or sy[1] != c or sy[0] == x:
                continue
            new_edges = edges | {tuple(sorted((slot, sy)))}
            if would_close_cycle(units, edges, x, sy[0]):
                # the value cycle closes: every value is tracked, so all gaps are empty
                res.append(([t for t in units if t is not None], new_edges, next_id, 0))
                continue
            res.append((list(units), new_edges, next_id, 0))
    # fresh run inside some gap, facing end bound to the slot
    for gi, t in enumerate(units):
        if t is not None:
            continue
        for tok, used in fresh_tokens(c, next_id):
            facing = (next_id, c)
            for oriented in ((tok, facing), (reverse_tok(tok), facing)) if tok[0] == "b" else ((tok, facing),):
                tk, fs = oriented
                new_units = units[:gi] + [None, tk, None] + units[gi + 1:]
                res.append((new_units, edges | {tuple(sorted((slot, fs)))}, next_id + used, 0))
    return res


# ----------------------------------------------------------------------------- solver

MAX_STATES = 2_000_000


def GUARD(n_states):
    return None


class Game:
    def __init__(self, cap_tokens, credit_flips, max_obs=2):
        self.cap = cap_tokens
        self.credit = 2 * credit_flips  # half-units
        self.max_obs = max_obs
        self.E = {}
        self.succ = {}

    def key(self, units, edges, obs=0):
        cu, ce = canonical(units, edges)
        return (cu, ce, obs)

    def token_count(self, units):
        return sum(1 for t in units if t is not None)

    def forget_variants(self, units, edges):
        """Forget tokens down to the cap; controller chooses which (never the top token)."""
        n_tok = self.token_count(units)
        if n_tok <= self.cap:
            yield units, edges
            return
        idxs = [i for i, t in enumerate(units) if t is not None and i != 0]
        for drop in itertools.combinations(idxs, n_tok - self.cap):
            u = list(units)
            for i in drop:
                u[i] = None
            ids = {t[1] for t in u if t is not None} | {t[2] for t in u if t is not None and t[0] == "b"}
            e = frozenset(ed for ed in edges if ed[0][0] in ids and ed[1][0] in ids)
            yield tuple(u), e

    def controller_actions(self, units, edges, next_id, obs):
        """Yield (label, [(kind, outcomes)]) where kind='flip' has cost 2 and observation
        branches have cost 0; each outcome is (units, edges, next_id) or 'TERMINAL'."""
        # flips at every unit boundary k (prefix of k units, k>=1 ... reversing a single
        # singleton is a no-op; allow k>=1 for blocks)
        for k in range(1, len(units) + 1):
            if k == 1 and units[0] is not None and units[0][0] == "s":
                continue
            outs = flip_outcomes(list(units), edges, k, next_id)
            yield ("flip", k), outs
        # observations of any free slot, at most max_obs between flips
        if obs < self.max_obs:
            for slot in free_slots(units, edges):
                yield ("obs", slot), observe_outcomes(list(units), edges, slot, next_id)

    def solve(self, roots, max_iter=200):
        # explore reachable states lazily with bounded observation depth per turn
        from collections import deque
        states = {}
        order = []
        queue = deque()
        for r in roots:
            k = self.key(*r[:2])
            if k not in states:
                states[k] = r[2]
                order.append(k)
                queue.append(k)
        terminal = set()
        while queue:
            k = queue.popleft()
            units, edges, obs = k
            nid = states[k]
            if is_terminal(units, edges):
                terminal.add(k)
                self.succ[k] = []
                continue
            trans = []
            for label, outs in self.controller_actions(units, edges, nid, obs):
                next_obs = 0 if label[0] == "flip" else obs + 1
                branch = []
                cost = 2 if label[0] == "flip" else 0
                for o in outs:
                    if o[0] == "TERMINAL":
                        branch.append(("T", o[1] - cost))
                        continue
                    u2, e2, nid2, drop = o
                    gain = drop - cost
                    # forget choices belong to the controller: min over variants
                    variants = []
                    for u3, e3 in self.forget_variants(tuple(u2), e2):
                        k3 = self.key(u3, e3, next_obs)
                        if k3 not in states:
                            states[k3] = nid2
                            order.append(k3)
                            queue.append(k3)
                        variants.append((k3, gain))
                    branch.append(("S", variants))
                trans.append((label, branch))
            self.succ[k] = trans
            if len(states) > MAX_STATES:
                raise RuntimeError("state explosion")
            if len(states) % 5000 == 0:
                GUARD(len(states))
        print(f"explored {len(states)} states", flush=True)
        INF = self.credit + 1
        E = {k: 0 for k in states}
        self.terminal = terminal
        for it in range(max_iter):
            changed = False
            for k in order:
                if k in terminal:
                    continue
                if not self.succ[k]:
                    E[k] = INF
                    continue
                best = INF
                for label, branch in self.succ[k]:
                    worst = 0
                    for kind, payload in branch:
                        if kind == "T":
                            val = max(0, -payload)
                        else:
                            val = min((INF if E[k3] >= INF else max(0, E[k3] - gain)) for k3, gain in payload)
                        worst = max(worst, val)
                        if worst >= INF:
                            break
                    best = min(best, worst)
                if best > E[k]:
                    E[k] = min(best, INF)
                    changed = True
            if not changed:
                break
        self.E = E
        return E


def roots_for():
    """Initial revealed tops with everything else hidden."""
    rs = [([("s", 0), None], frozenset(), 1)]
    for ta in (P, Q):
        rs.append(([("b", 0, 1, ta, ta, True), None], frozenset(), 2))
        for tb in (P, Q):
            rs.append(([("b", 0, 1, ta, tb, False), None], frozenset(), 2))
    return rs


def main():
    cap = int(sys.argv[1]) if len(sys.argv) > 1 else 3
    credit = int(sys.argv[2]) if len(sys.argv) > 2 else 2
    max_obs = int(sys.argv[3]) if len(sys.argv) > 3 else 2
    g = Game(cap, credit, max_obs)
    roots = roots_for()
    E = g.solve(roots)
    INF = g.credit + 1
    for r in roots:
        k = g.key(*r[:2])
        print("root", r[0], "energy", E[k], "(INF=%d)" % INF)
    infeasible = sum(1 for v in E.values() if v >= INF)
    print(f"cap {cap} credit {credit}: {len(E)} states, {infeasible} infeasible")


if __name__ == "__main__":
    main()
