#!/usr/bin/env python3
"""Retained-material successor game (RMSG) over the published 18/11 leaves.

Semantics
---------
A state is a top-to-bottom list of units: ('g',) an opaque, possibly-empty gap,
or ('t', top_id, bottom_id) a maximal run (top_id == bottom_id: singleton).
Declared edges are known target adjacencies between run ends. Every run the
controller has ever seen stays tracked forever (nothing is forgotten).

An episode: the adversary picks an archived leaf L and an embedding of L's
initial pattern into the state. L's blocks must map to tracked blocks (fresh
blocks are never allowed: a fresh block is an initial block and carries a
12m+3 potential margin, more than any P2 deficit). L's singletons map to
tracked singletons or to fresh singletons placed inside gaps. L's gaps absorb
arbitrary segments of the state. Gaps may be declared empty. The embedding is
valid only if replaying L's cuts on the combined structure reproduces L's own
merge sequence exactly (otherwise the configuration does not match L).

Replay is the exact object-level prefix reversal used by the certificate:
reverse the prefix (swapping block ends), then merge at the new junction iff
the touching ends are a declared edge.
"""
from __future__ import annotations

import gzip
import json
import re
import sys
from collections import Counter
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

A_W, B_W, C_W = 1799, 2395, 1100

Unit = tuple


def parse_state(line: str):
    """Return (units, cut_index). Units: ('g',) | ('s', X) | ('b', P|None, Q|None)."""
    units = []
    cut = None
    for tok in line.split():
        parts = tok.split("|")
        for k, part in enumerate(parts):
            if k > 0:
                cut = len(units)
            if not part:
                continue
            units.append(parse_unit(part))
    return units, cut


def parse_unit(part: str):
    if part == "_":
        return ("g",)
    if "*" in part:
        raise ValueError("star leaf")
    if "~" not in part:
        if not re.fullmatch(r"[A-Z]", part):
            raise ValueError(f"bad unit {part!r}")
        return ("s", part)
    m = re.fullmatch(r"([A-Z]?)~([A-Z]?)", part)
    if not m:
        raise ValueError(f"bad unit {part!r}")
    return ("b", m.group(1) or None, m.group(2) or None)


def pattern_letters(units):
    letters = {}
    for idx, u in enumerate(units):
        if u[0] == "s":
            letters[u[1]] = (idx, "s")
        elif u[0] == "b":
            if u[1]:
                letters[u[1]] = (idx, "top")
            if u[2]:
                letters[u[2]] = (idx, "bot")
    return letters


def declared_pairs(units):
    """Consecutive letters both present and not the two ends of one block."""
    letters = pattern_letters(units)
    pairs = []
    for x in sorted(letters):
        y = chr(ord(x) + 1)
        if y not in letters:
            continue
        ix, _ = letters[x]
        iy, _ = letters[y]
        if ix == iy and units[ix][0] == "b":
            continue
        pairs.append((x, y))
    return pairs


class Leaf:
    def __init__(self, rec):
        self.name = rec["name"]
        self.section = rec["section"]
        self.dB = int(rec["delta_blocks"])
        self.dS = int(rec["delta_singletons"])
        self.flips = int(rec["flips"])
        self.states = []
        self.cuts = []
        for line in rec["states"]:
            units, cut = parse_state(line)
            self.states.append(units)
            self.cuts.append(cut)
        self.units = self.states[0]
        self.pairs = declared_pairs(self.units)
        self.letters = pattern_letters(self.units)
        # facet slack: drop - cost
        self.drop = -A_W * self.dS - B_W * self.dB
        self.slack = self.drop - C_W * self.flips
        self.vector = (self.dB, self.dS, self.flips)
        self.merge_trace = None  # filled by selftest

    @property
    def is_p2(self):
        return self.vector == (-2, -1, 6)

    @property
    def is_p1(self):
        return self.vector == (1, -5, 6)


def instantiate(units, id_of_letter, fresh):
    """Turn pattern units into id units; anonymous ends get fresh ids."""
    out = []
    for u in units:
        if u[0] == "g":
            out.append(("g",))
        elif u[0] == "s":
            i = id_of_letter[u[1]]
            out.append(("t", i, i))
        else:
            a = id_of_letter[u[1]] if u[1] else fresh()
            b = id_of_letter[u[2]] if u[2] else fresh()
            out.append(("t", a, b))
    return out


def edge(a, b):
    return (a, b) if a < b else (b, a)


def apply_cut(units, cut, edges):
    """Exact prefix reversal at unit boundary `cut`; returns (units, edges, merge)."""
    if cut < 1 or cut > len(units):
        raise ValueError("cut outside state")
    prefix = []
    for u in reversed(units[:cut]):
        if u[0] == "g":
            prefix.append(u)
        else:
            prefix.append(("t", u[2], u[1]))
    rest = list(units[cut:])
    merge = None
    if prefix and rest and prefix[-1][0] == "t" and rest[0][0] == "t":
        a = prefix[-1][2]  # bottom end of reversed top unit = original top end
        c = rest[0][1]
        if edge(a, c) in edges:
            merged = ("t", prefix[-1][1], rest[0][2])
            edges = edges - {edge(a, c)}
            merge = (a, c)
            prefix[-1] = merged
            rest = rest[1:]
    return tuple(prefix + rest), edges, merge


def replay(units, cuts, edges):
    trace = []
    for cut in cuts:
        if cut is None:
            break
        units, edges, merge = apply_cut(units, cut, edges)
        trace.append(merge)
    return units, edges, trace


# ---------------------------------------------------------------- self test


def selftest(leaves):
    ok = bad = 0
    for leaf in leaves:
        counter = [1000]

        def fresh():
            counter[0] += 1
            return counter[0]

        id_of = {x: i for i, x in enumerate(sorted(leaf.letters))}
        units = instantiate(leaf.units, id_of, fresh)
        edges = frozenset(edge(id_of[x], id_of[y]) for x, y in leaf.pairs)
        final, _edges, trace = replay(units, [c for c in leaf.cuts if c is not None], edges)
        # map back to letters
        letter_of = {i: x for x, i in id_of.items()}

        def back(u):
            if u[0] == "g":
                return ("g",)
            a, b = u[1], u[2]
            if a == b and a in letter_of:
                return ("s", letter_of[a])
            return ("b", letter_of.get(a), letter_of.get(b))

        got = [back(u) for u in final]
        want = leaf.states[-1]
        if got == want and len(trace) == leaf.flips:
            ok += 1
            leaf.merge_trace = tuple(
                None if m is None else (letter_of[m[0]], letter_of[m[1]]) for m in trace
            )
        else:
            bad += 1
            if bad <= 5:
                print("MISMATCH", leaf.name, "\n  got ", got, "\n  want", want, "\n  trace", trace)
    print(f"selftest: ok={ok} bad={bad}")
    return bad == 0


# ------------------------------------------------------------ RMSG states


def canonical(units, edges):
    """Rename ids by first appearance; collapse adjacent gaps."""
    mapping = {}
    out = []
    for u in units:
        if u[0] == "g":
            if out and out[-1][0] == "g":
                continue
            out.append(("g",))
            continue
        a, b = u[1], u[2]
        for x in (a, b):
            if x not in mapping:
                mapping[x] = len(mapping)
        out.append(("t", mapping[a], mapping[b]))
    e = frozenset(edge(mapping[a], mapping[b]) for a, b in edges if a in mapping and b in mapping)
    return tuple(out), e


def valid_structure(units, edges):
    """Capacity (singleton 2, block end 1) and forest check."""
    cap = {}
    parent = {}

    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    def union(x, y):
        rx, ry = find(x), find(y)
        if rx == ry:
            return False
        parent[rx] = ry
        return True

    for u in units:
        if u[0] != "t":
            continue
        a, b = u[1], u[2]
        if a == b:
            if a in cap:
                return False
            cap[a] = 2
            parent[a] = a
        else:
            for x in (a, b):
                if x in cap:
                    return False
                cap[x] = 1
                parent[x] = x
            union(a, b)
    used = Counter()
    for a, b in edges:
        if a not in cap or b not in cap:
            return False
        used[a] += 1
        used[b] += 1
        if not union(a, b):
            return False  # cycle among tracked material
    return all(used[x] <= cap[x] for x in cap)


class Embedder:
    """Enumerate embeddings of a leaf pattern into a state."""

    def __init__(self, leaf: Leaf, state_units, state_edges, next_id: int):
        self.leaf = leaf
        self.L = leaf.units
        self.S = list(state_units)
        self.edges = state_edges
        self.next_id = next_id
        self.results = []
        self.stats = {}

    def run(self, limit=None):
        self.limit = limit
        self._rec(0, 0, [], {}, [0], self.next_id)
        return self.results

    def _rec(self, i, j, combined, letter_id, boundaries, next_id):
        if self.limit is not None and len(self.results) >= self.limit:
            return
        L, S = self.L, self.S
        if i == len(L):
            if j != len(S):
                return
            self._finish(combined, letter_id, boundaries, next_id)
            return
        unit = L[i]
        if unit[0] == "g":
            # absorb any Σ-segment S[j:k]
            for k in range(j, len(S) + 1):
                seg = S[j:k]
                add = list(seg) if seg else [("g",)]
                # a gap absorbing a segment keeps its own possibly-empty slack on both sides:
                # represent as gap + seg + gap, collapsing later. Only needed if seg has
                # objects; the surrounding hidden material may be empty (adversary's choice).
                if seg:
                    add = [("g",)] + list(seg) + [("g",)]
                new_comb = combined + add
                self._rec(i + 1, k, new_comb, letter_id, boundaries + [len(new_comb)], next_id)
            return
        if j > len(S):
            return
        # option: declare current Σ-gap empty and skip it
        if j < len(S) and S[j][0] == "g":
            self._rec(i, j + 1, combined, letter_id, boundaries, next_id)
        if unit[0] == "s":
            x = unit[1]
            if j < len(S) and S[j][0] == "t" and S[j][1] == S[j][2]:
                sid = S[j][1]
                if sid in letter_id.values():
                    return
                nl = dict(letter_id)
                nl[x] = sid
                nc = combined + [S[j]]
                self._rec(i + 1, j + 1, nc, nl, boundaries + [len(nc)], next_id)
            if j < len(S) and S[j][0] == "g":
                # fresh singleton inside this gap. Hidden material around it is
                # represented only by the pattern's own gap units (adjacent pattern
                # objects must be physically adjacent), so emit no gap here.
                nl = dict(letter_id)
                nl[x] = next_id
                nc = combined + [("t", next_id, next_id)]
                # stay inside the gap: subsequent units may also land here
                self._rec(i + 1, j, nc, nl, boundaries + [len(nc)], next_id + 1)
            return
        # block unit: must map onto a tracked block at S[j]
        if j < len(S) and S[j][0] == "t" and S[j][1] != S[j][2]:
            top, bot = S[j][1], S[j][2]
            nl = dict(letter_id)
            if unit[1]:
                if top in nl.values():
                    return
                nl[unit[1]] = top
            if unit[2]:
                if bot in nl.values():
                    return
                nl[unit[2]] = bot
            nc = combined + [S[j]]
            self._rec(i + 1, j + 1, nc, nl, boundaries + [len(nc)], next_id)

    def _finish(self, combined, letter_id, boundaries, next_id):
        leaf = self.leaf
        self.stats["alignments"] = self.stats.get("alignments", 0) + 1
        # declared edges
        edges = set(self.edges)
        for x, y in leaf.pairs:
            edges.add(edge(letter_id[x], letter_id[y]))
        # anonymous block ends already carry Σ ids (blocks map to tracked blocks)
        units = tuple(combined)
        if not valid_structure(units, edges):
            self.stats["invalid_structure"] = self.stats.get("invalid_structure", 0) + 1
            return
        # boundaries[k] = combined length after k pattern units
        cuts = []
        for c in leaf.cuts:
            if c is None:
                break
            cuts.append(boundaries[c])
        final, fedges, trace = replay(units, cuts, frozenset(edges))
        # merges must match the leaf's own merge trace (letters -> ids)
        want = tuple(
            None if m is None else edge(letter_id[m[0]], letter_id[m[1]]) for m in leaf.merge_trace
        )
        got = tuple(None if m is None else edge(*m) for m in trace)
        if want != got:
            self.stats["trace_mismatch"] = self.stats.get("trace_mismatch", 0) + 1
            return
        self.results.append((final, fedges, letter_id, next_id))
        if not hasattr(self, "combined"):
            self.combined = []
        self.combined.append((units, frozenset(edges), cuts))


def state_key(units, edges):
    return canonical(units, edges)


def partner_map(units, edges):
    p = {}
    for a, b in edges:
        p.setdefault(a, set()).add(b)
        p.setdefault(b, set()).add(a)
    return p


def dominates(small, big):
    """Is `small` (units, edges) a sub-state of `big`?

    Order-preserving injection of small's objects into big's objects with the same
    type and orientation; consecutive small objects without a gap between them
    must be adjacent in big; if small starts with an object so must big (with the
    image on top); every image end has exactly the mapped partners of the small
    end (so free ends stay free and known partners are preserved). Extra material
    of big lies where small has gaps. Any adversary play from small can then be
    replayed from big with the extra material as spectators.
    """
    su, se = small
    bu, be = big
    sobj = [(i, u) for i, u in enumerate(su) if u[0] == "t"]
    bobj = [(i, u) for i, u in enumerate(bu) if u[0] == "t"]
    if len(sobj) > len(bobj):
        return None
    sp = partner_map(su, se)
    bp = partner_map(bu, be)

    def gap_between(units, i, j):
        return any(units[k][0] == "g" for k in range(i + 1, j))

    result = []

    def rec(si, bi, mapping):
        if si == len(sobj):
            # check edges exactly
            inv = {}
            for a, b in mapping.items():
                inv[b] = a
            for a, b in mapping.items():
                want = {mapping[x] for x in sp.get(a, set())}
                got = bp.get(b, set())
                if want != got:
                    return False
            result.append(dict(mapping))
            return True
        s_idx, s_unit = sobj[si]
        for bj in range(bi, len(bobj)):
            b_idx, b_unit = bobj[bj]
            is_single_s = s_unit[1] == s_unit[2]
            is_single_b = b_unit[1] == b_unit[2]
            if is_single_s != is_single_b:
                continue
            # top anchoring / adjacency constraints
            if si == 0:
                if su[0][0] == "t" and (bu[0][0] != "t" or b_idx != 0):
                    continue
            else:
                prev_s_idx, _ = sobj[si - 1]
                prev_b_idx = mapping_positions[-1]
                if not gap_between(su, prev_s_idx, s_idx) and (b_idx != prev_b_idx + 1):
                    continue
            m = dict(mapping)
            if is_single_s:
                m[s_unit[1]] = b_unit[1]
            else:
                m[s_unit[1]] = b_unit[1]
                m[s_unit[2]] = b_unit[2]
            mapping_positions.append(b_idx)
            ok = rec(si + 1, bj + 1, m)
            mapping_positions.pop()
            if ok:
                return True
        return False

    mapping_positions = []
    if rec(0, 0, {}):
        return result[0]
    return None


def block_profile(units, edges):
    """Human-readable summary: blocks with end status (K=known partner, F=free)."""
    partner = {}
    for a, b in edges:
        partner.setdefault(a, []).append(b)
        partner.setdefault(b, []).append(a)
    singles = {u[1] for u in units if u[0] == "t" and u[1] == u[2]}
    desc = []
    for u in units:
        if u[0] == "g":
            desc.append("_")
        elif u[1] == u[2]:
            p = partner.get(u[1], [])
            desc.append(f"s{u[1]}[{len(p)}]")
        else:
            def st(x):
                p = partner.get(x, [])
                if not p:
                    return "F"
                return "S" if p[0] in singles else "B"
            desc.append(f"B{u[1]}{st(u[1])}~{u[2]}{st(u[2])}")
    return " ".join(desc)


def load_leaves(path):
    """Load the 2,295 physical leaves from either a compiled controller bundle
    (compile_published_controller.py --bundle-out) or the archived certificate itself."""
    path = str(path)
    if path.endswith(".json"):
        b = json.load(open(path))
        records = [rec for rec in b["leaves"] if rec["kind"] == "physical"]
    else:
        from verify_published_certificate import parse_certificate
        text = gzip.open(path, "rt").read()
        records = []
        for case in parse_certificate(text):
            records.append(
                {
                    "name": case.name,
                    "section": case.name.split("-")[0],
                    "delta_blocks": case.delta_blocks,
                    "delta_singletons": case.delta_singletons,
                    "flips": case.flips,
                    "states": list(case.states),
                }
            )
    leaves = []
    for rec in records:
        try:
            leaves.append(Leaf(rec))
        except ValueError:
            continue  # the starred induction leaf 9-1c-p is not a physical macro
    return leaves


def initial_state_for(leaf: Leaf):
    """Instantiate the leaf's own pattern, replay its word: the post-leaf state."""
    counter = [0]

    def fresh():
        counter[0] += 1
        return counter[0] - 1

    id_of = {}
    for x in sorted(leaf.letters):
        id_of[x] = fresh()
    units = instantiate(leaf.units, id_of, fresh)
    edges = frozenset(edge(id_of[x], id_of[y]) for x, y in leaf.pairs)
    final, fedges, _ = replay(units, [c for c in leaf.cuts if c is not None], edges)
    return tuple(final), fedges, counter[0]


_WORKER = {}


def _worker_init(bundle_path, allowed_names):
    leaves = load_leaves(bundle_path)
    selftest_quiet(leaves)
    by_name = {l.name: l for l in leaves}
    _WORKER["allowed"] = [by_name[n] for n in allowed_names]


def selftest_quiet(leaves):
    import io, contextlib
    with contextlib.redirect_stdout(io.StringIO()):
        return selftest(leaves)


def _expand_one(task):
    """Expand one frontier state over all allowed leaves (runs in a worker)."""
    units, edges, next_id, path, chain, per_leaf_limit = task
    allowed = _WORKER["allowed"]
    sb = sum(1 for u in units if u[0] == "t" and u[1] != u[2])
    out = []
    for leaf in allowed:
        if sum(1 for u in leaf.units if u[0] == "b") > sb:
            continue
        emb = Embedder(leaf, units, edges, next_id).run(limit=per_leaf_limit)
        for final, fedges, letter_id, nid in emb:
            k = state_key(final, fedges)
            cum = chain[-1][1] + leaf.slack
            pump_kind = None
            for anc_key, anc_slack in chain:
                if cum - anc_slack >= 0:
                    continue
                if anc_key == k:
                    pump_kind = ("exact", anc_key, cum - anc_slack)
                    break
                if dominates(anc_key, k) is not None:
                    pump_kind = ("dominance", anc_key, cum - anc_slack)
                    break
            out.append((k, leaf.name, leaf.slack, pump_kind))
    return path, chain, out


def parallel_search(bundle_path, leaves, start_leaf_name, depth, allowed, workers, per_leaf_limit=None,
                    verbose=True, max_frontier=None):
    import multiprocessing as mp

    by_name = {l.name: l for l in leaves}
    start = by_name[start_leaf_name]
    units, edges, next_id = initial_state_for(start)
    key0 = state_key(units, edges)
    frontier = [(key0[0], key0[1], next_id, [start_leaf_name], [(key0, 0)])]
    seen = {key0}
    pumps = []
    ctx = mp.get_context("fork")
    with ctx.Pool(workers, initializer=_worker_init, initargs=(bundle_path, [l.name for l in allowed])) as pool:
        for d in range(1, depth + 1):
            tasks = [(u, e, n, p, c, per_leaf_limit) for (u, e, n, p, c) in frontier]
            new_frontier = []
            embeddings = Counter()
            for path, chain, out in pool.imap_unordered(_expand_one, tasks, chunksize=1):
                for k, leaf_name, slack, pump_kind in out:
                    embeddings[slack] += 1
                    if pump_kind is not None:
                        pumps.append((path + [leaf_name], pump_kind[1], k, pump_kind[2], pump_kind[0]))
                    if k in seen:
                        continue
                    seen.add(k)
                    cu, ce = k
                    nid2 = max([x for u in cu if u[0] == "t" for x in (u[1], u[2])], default=-1) + 1
                    new_frontier.append((cu, ce, nid2, path + [leaf_name], chain + [(k, chain[-1][1] + slack)]))
            if verbose:
                print(f"depth {d}: frontier {len(frontier)} -> new states {len(new_frontier)}; "
                      f"embeddings by slack {dict(embeddings)}; pumps {len(pumps)}", flush=True)
            if max_frontier and len(new_frontier) > max_frontier:
                import random
                random.seed(0)
                new_frontier = random.sample(new_frontier, max_frontier)
                print(f"  (frontier sampled down to {max_frontier})", flush=True)
            frontier = new_frontier
            if pumps:
                break
    return pumps, frontier


def verify_pump(leaves, start_leaf_name, cycle_names, rounds, verbose=True):
    """Replay the leaf sequence `cycle_names` repeatedly. In each round, enumerate
    all embedding sequences of the given leaves from the round's start state and keep
    the end states that dominate that start (a sub-state after a net deficit). If
    every round succeeds the adversary can pump the deficit indefinitely."""
    by_name = {l.name: l for l in leaves}
    start = by_name[start_leaf_name]
    units, edges, next_id = initial_state_for(start)
    cur = [(state_key(units, edges), next_id)]
    total = 0
    for r in range(1, rounds + 1):
        found = []
        for (cu, ce), nid in cur:
            states = [((cu, ce), nid, 0)]
            for name in cycle_names:
                leaf = by_name[name]
                nxt = []
                for (su, se), snid, slack in states:
                    for final, fedges, _lid, _n in Embedder(leaf, su, se, snid).run():
                        k = state_key(final, fedges)
                        nid2 = max([x for u in k[0] if u[0] == "t" for x in (u[1], u[2])], default=-1) + 1
                        nxt.append((k, nid2, slack + leaf.slack))
                # dedupe
                dd = {}
                for k, n, s in nxt:
                    dd.setdefault(k, (n, s))
                states = [(k, n, s) for k, (n, s) in dd.items()]
            for k, n, s in states:
                if s < 0 and dominates((cu, ce), k) is not None:
                    found.append((k, n, s))
        dd = {}
        for k, n, s in found:
            dd.setdefault(k, (n, s))
        found = [(k, n, s) for k, (n, s) in dd.items()]
        if verbose:
            print(f"round {r}: {len(cur)} start states -> {len(found)} dominating end states"
                  + (f"; example slack {found[0][2]}, objects {sum(1 for u in found[0][0][0] if u[0]=='t')}" if found else ""),
                  flush=True)
        if not found:
            return False, r
        total += 1
        # keep a bounded set of continuation states
        cur = [(k, n) for k, n, s in found[:8]]
    return True, rounds


def search(leaves, start_leaf_name, depth, allowed, targets, per_leaf_limit=None, verbose=True,
           pump=True):
    """BFS over adversary episodes. Each frontier entry carries its ancestor chain
    [(state_key, cumulative_slack)] so that pumpable negative cycles (a later state
    dominating an earlier one after a net deficit) can be detected."""
    by_name = {l.name: l for l in leaves}
    start = by_name[start_leaf_name]
    units, edges, next_id = initial_state_for(start)
    key0 = state_key(units, edges)
    frontier = [(units, edges, next_id, [start_leaf_name], [(key0, 0)])]
    seen = {key0}
    hits = []
    pumps = []
    target_list = sorted(targets, key=lambda l: l.name)

    def nblocks(units):
        return sum(1 for u in units if u[0] == "t" and u[1] != u[2])

    def nsingles(units):
        return sum(1 for u in units if u[0] == "t" and u[1] == u[2])

    # test targets at the start state too
    for units, edges, next_id, path, chain in frontier:
        for leaf in target_list:
            if nblocks(leaf.units) > nblocks(units):
                continue
            emb = Embedder(leaf, units, edges, next_id).run(limit=1)
            if emb:
                hits.append((path + [leaf.name], units, edges, emb[0][2]))
    for d in range(1, depth + 1):
        new_frontier = []
        embeddable = Counter()
        target_tests = 0
        for units, edges, next_id, path, chain in frontier:
            sb = nblocks(units)
            for leaf in allowed:
                if nblocks(leaf.units) > sb:
                    continue
                emb = Embedder(leaf, units, edges, next_id).run(limit=per_leaf_limit)
                if not emb:
                    continue
                embeddable[leaf.vector] += 1
                for final, fedges, letter_id, nid in emb:
                    k = state_key(final, fedges)
                    cum = chain[-1][1] + leaf.slack
                    # exact recurrence along this path = rigorous cycle
                    for anc_key, anc_slack in chain:
                        if anc_key == k and cum - anc_slack < 0:
                            pumps.append((path + [leaf.name], anc_key, k, cum - anc_slack, "exact"))
                            break
                    if k in seen:
                        continue
                    seen.add(k)
                    cu, ce = k
                    nid2 = max([x for u in cu if u[0] == "t" for x in (u[1], u[2])], default=-1) + 1
                    new_chain = chain + [(k, chain[-1][1] + leaf.slack)]
                    new_frontier.append((cu, ce, nid2, path + [leaf.name], new_chain))
                    # pump check: does this state dominate an ancestor after a net deficit?
                    if pump:
                        for anc_key, anc_slack in chain:
                            if new_chain[-1][1] - anc_slack < 0 and dominates(anc_key, k) is not None:
                                pumps.append((path + [leaf.name], anc_key, k, new_chain[-1][1] - anc_slack, "dominance"))
                                break
                    # test every target on the new state
                    tb = nblocks(cu)
                    for tl in target_list:
                        if nblocks(tl.units) > tb:
                            continue
                        target_tests += 1
                        temb = Embedder(tl, cu, ce, nid2).run(limit=1)
                        if temb:
                            hits.append((path + [leaf.name, tl.name], cu, ce, temb[0][2]))
        if verbose:
            print(f"depth {d}: frontier {len(frontier)} -> new states {len(new_frontier)}; "
                  f"leaf-embeddings by vector {dict(embeddable)}; target tests {target_tests}; "
                  f"target hits so far {len(hits)}; pumps {len(pumps)}",
                  flush=True)
        frontier = new_frontier
        if pumps:
            break
    return hits, frontier, pumps


def main():
    import argparse

    ap = argparse.ArgumentParser()
    ap.add_argument("bundle", help="compiled bundle .json or data/published_18_11_certificate.txt.gz")
    ap.add_argument("--selftest", action="store_true")
    ap.add_argument("--start", default="8-8c-n")
    ap.add_argument("--depth", type=int, default=2)
    ap.add_argument("--allowed", default="zero", help="zero | p1 | all | slack<=N")
    ap.add_argument("--targets", default="p2")
    ap.add_argument("--limit", type=int, default=None)
    ap.add_argument("--show", type=int, default=5)
    ap.add_argument("--diag", default=None, help="leaf name: report embedding diagnostics at depth 1")
    ap.add_argument("--workers", type=int, default=0, help="parallel pump search without target scan")
    ap.add_argument("--max-frontier", type=int, default=None)
    ap.add_argument("--verify-pump", default=None, help="comma-separated leaf cycle to replay from --start")
    ap.add_argument("--rounds", type=int, default=4)
    args = ap.parse_args()

    leaves = load_leaves(args.bundle)
    print(f"loaded {len(leaves)} physical leaves")
    if not selftest(leaves):
        return 1
    if args.verify_pump:
        ok, r = verify_pump(leaves, args.start, args.verify_pump.split(","), args.rounds)
        print("PUMP VERIFIED for", r, "rounds" if ok else "rounds (FAILED at this round)")
        return 0
    if args.diag:
        by_name = {l.name: l for l in leaves}
        units, edges, nid = initial_state_for(by_name[args.start])
        print("state:", block_profile(units, edges))
        print("state units:", units, "edges:", sorted(edges))
        leaf = by_name[args.diag]
        print("leaf pattern:", leaf.states[0], "pairs:", leaf.pairs)
        emb = Embedder(leaf, units, edges, nid)
        res = emb.run()
        print("stats:", emb.stats, "valid embeddings:", len(res))
        for final, fedges, letter_id, _ in res[:3]:
            print("  letter map:", letter_id)
            print("  result:", block_profile(final, fedges))
        return 0
    if args.selftest:
        vec = Counter(l.vector for l in leaves)
        print("vectors:", sorted(vec.items(), key=lambda kv: -kv[1])[:12])
        return 0

    if args.allowed == "zero":
        allowed = [l for l in leaves if l.slack == 0]
    elif args.allowed == "p1":
        allowed = [l for l in leaves if l.is_p1]
    elif args.allowed == "p1hard":
        allowed = [l for l in leaves if l.is_p1 or l.name in ("8-8c-a", "8-8c-n")]
    elif args.allowed.startswith("slack<="):
        lim = int(args.allowed.split("<=")[1])
        allowed = [l for l in leaves if l.slack <= lim]
    else:
        allowed = leaves
    if args.targets == "p2":
        targets = {l for l in leaves if l.is_p2}
    elif args.targets == "hard":
        targets = {l for l in leaves if l.name in ("8-8c-a", "8-8c-n")}
    else:
        targets = {l for l in leaves if l.slack < 0}
    print(f"allowed leaves: {len(allowed)}; targets: {len(targets)}")

    by_name = {l.name: l for l in leaves}
    units, edges, _ = initial_state_for(by_name[args.start])
    print("start state:", block_profile(units, edges))
    if args.workers:
        pumps, frontier = parallel_search(args.bundle, leaves, args.start, args.depth, allowed,
                                          args.workers, per_leaf_limit=args.limit,
                                          max_frontier=args.max_frontier)
        print(f"pumpable negative cycles: {len(pumps)}")
        for path, anc, cur, slack, kind in pumps[: args.show]:
            print("  [", kind, "] path", " -> ".join(path), "net slack", slack)
            print("    ancestor", block_profile(*anc))
            print("    current ", block_profile(*cur))
        return 0
    hits, frontier, pumps = search(leaves, args.start, args.depth, allowed, targets,
                                   per_leaf_limit=args.limit)
    print(f"target hits: {len(hits)}")
    shown = Counter()
    for path, units, edges, letter_id in hits:
        tgt = path[-1]
        if shown[tgt] >= 1 or sum(shown.values()) >= args.show:
            continue
        shown[tgt] += 1
        print("  path", " -> ".join(path))
        print("    from state", block_profile(units, edges))
    print(f"pumpable negative cycles: {len(pumps)}")
    for path, anc, cur, slack, kind in pumps[: args.show]:
        print("  [", kind, "] path", " -> ".join(path), "net slack", slack)
        print("    ancestor", block_profile(*anc))
        print("    current ", block_profile(*cur))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
