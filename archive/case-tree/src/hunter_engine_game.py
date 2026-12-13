#!/usr/bin/env python3
"""Engine variant of the Hunter energy game: the bottom run is always tracked.

Roots: a revealed top unit, a possibly-empty gap, and a tracked bottom run (the engine).
The bottom tracked unit is never forgotten, so "flip everything above the engine" is always
an available, deterministic move once the engine's exterior has been observed. A hard state
cap and an RSS guard abort the run instead of growing.

usage: hunter_engine_game.py <cap_tokens> <credit_flips> [max_obs] [max_states] [max_rss_mb]
"""
import itertools
import resource
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import hunter_game as hg  # noqa: E402

P, Q = hg.P, hg.Q


def peak_rss_mib():
    """macOS reports bytes, Linux reports KiB."""
    peak = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    return peak / (1024 * 1024 if sys.platform == "darwin" else 1024)


class EngineGame(hg.Game):
    def __init__(self, cap_tokens, credit_flips, max_obs=2, max_states=800_000, max_rss_mb=3000):
        super().__init__(cap_tokens, credit_flips, max_obs)
        self.max_states = max_states
        self.max_rss_mb = max_rss_mb

    def forget_variants(self, units, edges):
        """Forget down to the cap; never the top token, never the bottom (engine) token."""
        n_tok = self.token_count(units)
        if n_tok <= self.cap:
            yield units, edges
            return
        last = max(i for i, t in enumerate(units) if t is not None)
        idxs = [i for i, t in enumerate(units) if t is not None and i not in (0, last)]
        need = n_tok - self.cap
        if need > len(idxs):
            return  # cannot respect the cap without touching protected tokens: prune
        for drop in itertools.combinations(idxs, need):
            u = list(units)
            for i in drop:
                u[i] = None
            ids = {t[1] for t in u if t is not None} | {t[2] for t in u if t is not None and t[0] == "b"}
            e = frozenset(ed for ed in edges if ed[0][0] in ids and ed[1][0] in ids)
            yield tuple(u), e

    restrict_obs = False

    def controller_actions(self, units, edges, next_id, obs):
        """Flips at every boundary; observations only on the top unit's and the engine's
        free slots when restrict_obs is set (a sound restriction of the controller)."""
        if not self.restrict_obs:
            yield from super().controller_actions(units, edges, next_id, obs)
            return
        for k in range(1, len(units) + 1):
            if k == 1 and units[0] is not None and units[0][0] == "s":
                continue
            outs = hg.flip_outcomes(list(units), edges, k, next_id)
            yield ("flip", k), outs
        if obs < self.max_obs:
            last = max(i for i, t in enumerate(units) if t is not None)
            allowed = set()
            for idx in (0, last):
                t = units[idx]
                if t is not None:
                    allowed |= set(hg.slots_of(t))
            for slot in hg.free_slots(units, edges):
                if slot in allowed:
                    yield ("obs", slot), hg.observe_outcomes(list(units), edges, slot, next_id)

    def guard(self, n_states):
        rss_mb = peak_rss_mib()
        if n_states % 50000 == 0:
            print(f"  explored {n_states} states, rss {rss_mb:.0f} MiB", flush=True)
        if rss_mb > self.max_rss_mb:
            raise RuntimeError(f"rss {rss_mb:.0f} MiB exceeded cap {self.max_rss_mb} MiB")


def solve_compact(self, roots, max_iter=200):
    """Memory-lean solve: states interned to ints, transitions stored as int tuples.

    Same semantics as hunter_game.Game.solve; the controller minimizes over actions and
    forget variants, the adversary maximizes over outcomes, infeasibility propagates."""
    from collections import deque
    hg_is_terminal = hg.is_terminal
    index = {}          # key -> int
    keys = []           # int -> key
    nids = []           # int -> next_id
    succ = []           # int -> list of branches; branch = ("T", int) or ("S", tuple of (sid, gain))
    queue = deque()

    def intern(k, nid):
        i = index.get(k)
        if i is None:
            i = len(keys)
            index[k] = i
            keys.append(k)
            nids.append(nid)
            succ.append(None)
            queue.append(i)
        return i

    for r in roots:
        intern(self.key(*r[:2]), r[2])
    terminal = set()
    while queue:
        i = queue.popleft()
        units, edges, obs = keys[i]
        nid = nids[i]
        if hg_is_terminal(units, edges):
            terminal.add(i)
            succ[i] = []
            continue
        trans = []
        for label, outs in self.controller_actions(units, edges, nid, obs):
            next_obs = 0 if label[0] == "flip" else obs + 1
            cost = 2 if label[0] == "flip" else 0
            branch = []
            for o in outs:
                if o[0] == "TERMINAL":
                    branch.append(("T", o[1] - cost))
                    continue
                u2, e2, nid2, drop = o
                gain = drop - cost
                variants = tuple((intern(self.key(u3, e3, next_obs), nid2), gain)
                                 for u3, e3 in self.forget_variants(tuple(u2), e2))
                if not variants:
                    branch = None       # this action cannot respect the cap: drop the action
                    break
                branch.append(("S", variants))
            if branch is not None:
                trans.append(branch)
        succ[i] = trans
        n = len(keys)
        if n > hg.MAX_STATES:
            raise RuntimeError("state explosion")
        if n % 5000 == 0:
            hg.GUARD(n)
    n = len(keys)
    print(f"explored {n} states", flush=True)
    INF = self.credit + 1
    E = [0] * n
    for _ in range(max_iter):
        changed = False
        for i in range(n):
            if i in terminal:
                continue
            trans = succ[i]
            if not trans:
                if E[i] != INF:
                    E[i] = INF
                    changed = True
                continue
            best = INF
            for branch in trans:
                worst = 0
                for kind, payload in branch:
                    if kind == "T":
                        val = max(0, -payload)
                    else:
                        val = min((INF if E[j] >= INF else max(0, E[j] - gain)) for j, gain in payload)
                    if val > worst:
                        worst = val
                        if worst >= INF:
                            break
                if worst < best:
                    best = worst
            if best > E[i]:
                E[i] = min(best, INF)
                changed = True
        if not changed:
            break
    self.E = {keys[i]: E[i] for i in range(n)}
    return self.E


EngineGame.solve = solve_compact


def unit_types(first_id):
    """All unit shapes with fresh ids starting at first_id: (units, next_id)."""
    yield ("s", first_id), first_id + 1
    for ta in (P, Q):
        yield ("b", first_id, first_id + 1, ta, ta, True), first_id + 2
        for tb in (P, Q):
            yield ("b", first_id, first_id + 1, ta, tb, False), first_id + 2


def engine_roots():
    roots = []
    for top, nid1 in unit_types(0):
        for eng, nid2 in unit_types(nid1):
            roots.append(([top, None, eng], frozenset(), nid2))
    return roots


def main():
    cap = int(sys.argv[1]) if len(sys.argv) > 1 else 4
    credit = int(sys.argv[2]) if len(sys.argv) > 2 else 3
    max_obs = int(sys.argv[3]) if len(sys.argv) > 3 else 2
    max_states = int(sys.argv[4]) if len(sys.argv) > 4 else 800_000
    max_rss = int(sys.argv[5]) if len(sys.argv) > 5 else 3000
    g = EngineGame(cap, credit, max_obs, max_states, max_rss)
    g.restrict_obs = "--restrict-obs" in sys.argv

    hg.MAX_STATES = max_states
    hg.GUARD = g.guard
    roots = engine_roots()
    print(f"engine game: cap {cap} credit {credit} obs {max_obs}; {len(roots)} roots", flush=True)
    E = g.solve(roots)
    INF = g.credit + 1
    feasible = 0
    for r in roots:
        k = g.key(*r[:2])
        e = E[k]
        feasible += e < INF
        print("root top", r[0][0], "engine", r[0][2], "energy", e, "(INF=%d)" % INF)
    infeasible = sum(1 for v in E.values() if v >= INF)
    rss_mb = peak_rss_mib()
    print(f"cap {cap} credit {credit}: {len(E)} states, {infeasible} infeasible, "
          f"{feasible}/{len(roots)} roots feasible, peak rss {rss_mb:.0f} MiB")


if __name__ == "__main__":
    main()
