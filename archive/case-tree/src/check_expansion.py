#!/usr/bin/env python3
"""Independent verifier for expand_cases.py.

The matcher here is the reference implementation of the case semantics
described in expand_cases.py and RESEARCH.md. It shares no expansion logic
with the expander; it only agrees on the TSV format.

Three checks:

structural  Every child differs from its parent by exactly one legal move
            (one closure, one edge, or one shape inserted into one gap with
            its coupling edge), ids stay in bounds, ids stay unique across
            tokens, capacities are respected, and the id graph including
            block internals stays acyclic.

mini        Exhaustive model check of the expansion rule on small synthetic
            parents: for every stack of size n (n in a small range) and
            every mini parent, if the stack matches the parent it must
            match at least one child (coverage), and any stack matching a
            child must match the parent (validity).

sample      Constructive check on the real parents: generate random stacks
            that match each parent (verified by the matcher, rejection
            sampled), then require each to match at least one child.

Usage:
  python3 src/check_expansion.py structural parents.tsv children.tsv
  python3 src/check_expansion.py mini [--nmax 7]
  python3 src/check_expansion.py sample parents.tsv children.tsv [--per-case 20]
"""

import argparse
import itertools
import random
import sys

sys.setrecursionlimit(10000)


# ---------------------------------------------------------------------------
# shared parsing (format only)
# ---------------------------------------------------------------------------

def parse_case_line(line):
    cols = line.rstrip("\n").split("\t")
    tokens = []
    for tok in cols[2].split(";"):
        tokens.append(None if tok == "g" else tuple(map(int, tok.split(","))))
    edges = set()
    if len(cols) > 3 and cols[3]:
        for e in cols[3].split(","):
            a, b = map(int, e.split("-"))
            edges.add((min(a, b), max(a, b)))
    closed = set()
    if len(cols) > 4 and cols[4]:
        closed = {int(x) for x in cols[4].split(",")}
    return cols[0], cols[1] if len(cols) > 1 else "", tokens, edges, closed


def load(path):
    rows = []
    for line in open(path):
        if line.startswith("id\t") or not line.strip():
            continue
        rows.append(parse_case_line(line))
    return rows


# ---------------------------------------------------------------------------
# reference matcher
# ---------------------------------------------------------------------------

def runs_of(sigma):
    """Maximal value-runs of a permutation, as (start, end, vtop, vbot)."""
    runs = []
    i = 0
    while i < len(sigma):
        j = i
        while j + 1 < len(sigma) and abs(sigma[j + 1] - sigma[j]) == 1:
            j += 1
        runs.append((i, j, sigma[i], sigma[j]))
        i = j + 1
    return runs


def matches(tokens, edges, closed, sigma):
    """True when sigma (a tuple permutation of 1..n, top first) matches the
    case. Tokens map in order to whole maximal runs, the first token to the
    first run, no-gap neighbors to consecutive runs, gaps absorb zero or
    more runs, and a trailing non-gap token must take the last run. nu is
    read off the runs and checked against edges and closures."""
    n = len(sigma)
    runs = runs_of(sigma)
    toks = [t for t in tokens if t is not None]
    # gap structure: gaps_before[k] = is there a gap between token k-1 and k
    gaps_before = []
    trailing_gap = False
    pending_gap = False
    seen_first = False
    for t in tokens:
        if t is None:
            pending_gap = True
        else:
            gaps_before.append(pending_gap if seen_first else False)
            pending_gap = False
            seen_first = True
    trailing_gap = pending_gap
    if not toks:
        return False

    def nu_ok(assign):
        for a, b in edges:
            if abs(assign[a] - assign[b]) != 1:
                return False
        for c in closed:
            if assign[c] not in (1, n):
                return False
        vals = list(assign.values())
        return len(set(vals)) == len(vals)

    def try_assign(k, run_idx, assign):
        if k == len(toks):
            if not trailing_gap and run_idx != len(runs):
                return False
            return nu_ok(assign)
        lo = run_idx if k > 0 else 0
        hi = (run_idx + 1) if (k == 0 or not gaps_before[k]) else len(runs)
        if k == 0:
            hi = 1
        for r in range(lo, hi):
            if r >= len(runs):
                break
            start, end, vtop, vbot = runs[r]
            a, b = toks[k]
            length = end - start + 1
            if a == b:
                if length != 1:
                    continue
                new = {a: vtop}
            else:
                if length < 2:
                    continue
                new = {a: vtop, b: vbot}
            conflict = False
            for key, val in new.items():
                if key in assign and assign[key] != val:
                    conflict = True
                    break
            if conflict:
                continue
            nxt = dict(assign)
            nxt.update(new)
            # prune edges fully assigned
            ok = True
            for ea, eb in edges:
                if ea in nxt and eb in nxt and abs(nxt[ea] - nxt[eb]) != 1:
                    ok = False
                    break
            if ok and try_assign(k + 1, r + 1, nxt):
                return True
        return False

    return try_assign(0, 0, {})


# ---------------------------------------------------------------------------
# structural check
# ---------------------------------------------------------------------------

def token_ids(tokens):
    ids = []
    for t in tokens:
        if t is None:
            continue
        ids.extend([t[0]] if t[0] == t[1] else list(t))
    return ids


def structure_ok(tokens, edges, closed, report):
    ids = token_ids(tokens)
    if len(ids) != len(set(ids)):
        report.append("duplicate id across tokens")
        return False
    if any(i < 0 or i >= 32 for i in ids):
        report.append("id out of bounds")
        return False
    if len(tokens) > 32:
        report.append("too many tokens")
        return False
    if tokens and tokens[0] is None:
        report.append("leading gap breaks anchoring")
        return False
    for i in range(len(tokens) - 1):
        if tokens[i] is None and tokens[i + 1] is None:
            report.append("adjacent gaps")
            return False
    cap = {}
    for t in tokens:
        if t is None:
            continue
        if t[0] == t[1]:
            cap[t[0]] = 2
        else:
            cap[t[0]] = cap.get(t[0], 0) + 1
            cap[t[1]] = cap.get(t[1], 0) + 1
    used = {i: 0 for i in cap}
    for a, b in edges:
        if a not in cap or b not in cap:
            report.append("edge references unknown id")
            return False
        used[a] += 1
        used[b] += 1
    for c in closed:
        if c not in cap:
            report.append("closure references unknown id")
            return False
        used[c] += 1
    if any(used[i] > cap[i] for i in cap):
        report.append("capacity exceeded")
        return False
    if len(closed) > 2:
        report.append("more than two closed endpoints")
        return False
    # acyclicity over ids: block internals plus declared edges
    parent = {}

    def find(x):
        parent.setdefault(x, x)
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    for t in tokens:
        if t is not None and t[0] != t[1]:
            ra, rb = find(t[0]), find(t[1])
            if ra == rb:
                report.append("cycle through block internals")
                return False
            parent[rb] = ra
    for a, b in sorted(edges):
        ra, rb = find(a), find(b)
        if ra == rb:
            report.append("cycle through edges")
            return False
        parent[rb] = ra
    return True


def one_move_apart(ptoks, pedges, pclosed, ctoks, cedges, cclosed, report):
    dc = cclosed - pclosed
    de = cedges - pedges
    if pclosed - cclosed or pedges - cedges:
        report.append("child dropped a parent constraint")
        return False
    if ptoks == ctoks:
        if len(dc) == 1 and not de:
            return True
        if len(de) == 1 and not dc:
            return True
        report.append("same tokens but not exactly one closure or edge added")
        return False
    if dc:
        report.append("token change combined with closure")
        return False
    if len(de) != 1:
        report.append("token change needs exactly one new edge")
        return False
    if len(ctoks) != len(ptoks) + 2:
        report.append("token count did not grow by two")
        return False
    for i, t in enumerate(ptoks):
        if t is None:
            cand = ptoks[:i] + [None]
            rest = ptoks[i + 1:]
            if (len(ctoks) >= i + 3 and ctoks[:i + 1] == cand
                    and ctoks[i + 1] is not None and ctoks[i + 2] is None
                    and ctoks[i + 3:] == rest):
                ins = ctoks[i + 1]
                new_ids = {ins[0], ins[1]} - set(token_ids(ptoks))
                (ea, eb), = de
                if not new_ids & {ea, eb}:
                    report.append("insertion edge does not touch the new token")
                    return False
                return True
    report.append("token change is not a single gap insertion")
    return False


def check_structural(parents_path, children_path):
    parents = {pid: (t, e, c) for pid, _, t, e, c in load(parents_path)}
    bad = 0
    n_children = 0
    seen_parents = set()
    for cid, pid, ctoks, cedges, cclosed in load(children_path):
        n_children += 1
        report = []
        if pid not in parents:
            print(f"{cid}: unknown parent {pid}")
            bad += 1
            continue
        seen_parents.add(pid)
        ptoks, pedges, pclosed = parents[pid]
        if not structure_ok(ctoks, cedges, cclosed, report):
            print(f"{cid}: {report}")
            bad += 1
            continue
        if not one_move_apart(ptoks, pedges, pclosed, ctoks, cedges, cclosed,
                              report):
            print(f"{cid}: {report}")
            bad += 1
    print(f"structural: {n_children} children over {len(seen_parents)} parents"
          f" checked, {bad} violations")
    return bad == 0


# ---------------------------------------------------------------------------
# mini model check
# ---------------------------------------------------------------------------

def mini_parents():
    """Small synthetic parents covering all token shapes, gap layouts,
    consistent edge sets of size <= 2 and closures of size <= 1."""
    out = []
    shapes = ["S", "B"]
    for ntok in (1, 2, 3):
        for kinds in itertools.product(shapes, repeat=ntok):
            for gapbits in itertools.product((0, 1), repeat=ntok):
                # gapbits[i] = gap before token i (i>0) ; gapbits[0] = trailing
                tokens = []
                nid = 0
                for i, kind in enumerate(kinds):
                    if i > 0 and gapbits[i]:
                        tokens.append(None)
                    if kind == "S":
                        tokens.append((nid, nid))
                        nid += 1
                    else:
                        tokens.append((nid, nid + 1))
                        nid += 2
                if gapbits[0]:
                    tokens.append(None)
                cap = {}
                for t in tokens:
                    if t is None:
                        continue
                    if t[0] == t[1]:
                        cap[t[0]] = 2
                    else:
                        cap[t[0]] = 1
                        cap[t[1]] = 1
                tok_of = {}
                for idx, t in enumerate(tokens):
                    if t is None:
                        continue
                    for e in set(t):
                        tok_of[e] = idx
                pairs = [p for p in itertools.combinations(sorted(cap), 2)
                         if tok_of[p[0]] != tok_of[p[1]]]
                edge_sets = [set()]
                edge_sets += [{p} for p in pairs]
                edge_sets += [{p, q} for p, q in
                              itertools.combinations(pairs, 2)]
                for edges in edge_sets:
                    used = {i: 0 for i in cap}
                    ok = True
                    for a, b in edges:
                        used[a] += 1
                        used[b] += 1
                    if any(used[i] > cap[i] for i in cap):
                        continue
                    rep = []
                    if not structure_ok(tokens, edges, set(), rep):
                        continue
                    for closed in [set()] + [{i} for i in sorted(cap)
                                             if used[i] < cap[i]]:
                        out.append((tokens, edges, closed))
    return out


def check_mini(nmax):
    sys.path.insert(0, "src")
    from expand_cases import expand  # rule under test; matcher stays ours
    parents = mini_parents()
    random.seed(7)
    print(f"mini parents: {len(parents)}")
    cov_fail = val_fail = 0
    tested = 0
    for n in range(4, nmax + 1):
        perms = list(itertools.permutations(range(1, n + 1)))
        for tokens, edges, closed in parents:
            kids = expand(tokens, edges, closed)
            if kids is None:
                continue
            kid_cases = [(kt, ke, kc) for kt, ke, kc, _ in kids]
            for sigma in perms:
                pm = matches(tokens, edges, closed, sigma)
                if pm:
                    tested += 1
                    if not any(matches(kt, ke, kc, sigma)
                               for kt, ke, kc in kid_cases):
                        cov_fail += 1
                        if cov_fail <= 5:
                            print(f"COVERAGE HOLE n={n} sigma={sigma} "
                                  f"parent={tokens} {sorted(edges)} {closed}")
                if n <= 6:
                    for kt, ke, kc in kid_cases:
                        if matches(kt, ke, kc, sigma) and not pm:
                            val_fail += 1
                            if val_fail <= 5:
                                print(f"VALIDITY BREAK n={n} sigma={sigma} "
                                      f"child={kt} {sorted(ke)} {kc}")
        print(f"  n={n} done, parent-matching stacks so far: {tested}")
    print(f"mini: {tested} matching (parent, stack) pairs, "
          f"coverage holes: {cov_fail}, validity breaks: {val_fail}")
    return cov_fail == 0 and val_fail == 0


# ---------------------------------------------------------------------------
# constructive sampling on real parents
# ---------------------------------------------------------------------------

def sample_stack(tokens, edges, closed, rng):
    """Build a random concrete stack intended to match the case; the caller
    re-verifies with the matcher and rejection-samples."""
    toks = [t for t in tokens if t is not None]
    ids = sorted(set(token_ids(tokens)))
    # components over ids: block internals + edges, each a path
    adj = {i: [] for i in ids}
    for t in toks:
        if t[0] != t[1]:
            adj[t[0]].append((t[1], "blk"))
            adj[t[1]].append((t[0], "blk"))
    for a, b in edges:
        adj[a].append((b, "edge"))
        adj[b].append((a, "edge"))
    # block lengths (span for blk links); edges have span 1
    blocklen = {}
    for t in toks:
        if t[0] != t[1]:
            blocklen[frozenset(t)] = rng.randint(2, 3)
    # walk each path component, laying out consecutive values
    comp_vals = {}
    seen = set()
    strips = []
    for i in ids:
        if i in seen:
            continue
        deg = len(adj[i])
        if deg > 1:
            continue
        chain = [i]
        seen.add(i)
        prev = None
        cur = i
        while True:
            nxts = [(v, k) for v, k in adj[cur] if v != prev]
            if not nxts:
                break
            prev, cur = cur, nxts[0][0]
            chain.append(cur)
            seen.add(cur)
        offs = {chain[0]: 0}
        pos = 0
        for a, b in zip(chain, chain[1:]):
            kind = next(k for v, k in adj[a] if v == b)
            span = blocklen[frozenset((a, b))] - 1 if kind == "blk" else 1
            pos += span
            offs[b] = pos
        strips.append((chain, offs, pos))
    for i in ids:
        if i not in seen:  # isolated id in a cycle would be a bug upstream
            strips.append(([i], {i: 0}, 0))
            seen.add(i)

    filler_per_gap = [rng.randint(0, 2) for t in tokens if t is None]
    n_tracked = sum(1 if t[0] == t[1] else blocklen[frozenset(t)] for t in toks)
    n = n_tracked + sum(filler_per_gap) + rng.randint(0, 2)

    # place strips on the value line 1..n without overlap
    slots = list(range(1, n + 1))
    rng.shuffle(strips)
    nu = {}
    lo = 1
    order = sorted(strips, key=lambda s: -s[2])
    closed_ids = set(closed)
    # closures need their id at value 1 or n; try to honor, matcher verifies
    bases = []
    hi = n
    for chain, offs, span in order:
        want_low = any(c in closed_ids and offs[c] == 0 for c in chain)
        want_high = any(c in closed_ids and offs[c] == span for c in chain)
        flip = rng.random() < 0.5
        if lo + span > hi:
            return None
        if want_low or (not want_high and flip):
            base = lo
            lo += span + 2
        else:
            base = hi - span
            hi -= span + 2
        bases.append((chain, offs, base, rng.random() < 0.5))
    for chain, offs, base, invert in bases:
        span = max(offs.values())
        for cid, off in offs.items():
            nu[cid] = base + (span - off if invert else off)
    if len(set(nu.values())) != len(nu):
        return None
    for c in closed_ids:
        if nu[c] not in (1, n):
            # force by shifting that component to touch a boundary
            return None

    used_vals = set()
    for t in toks:
        if t[0] == t[1]:
            used_vals.add(nu[t[0]])
        else:
            a, b = nu[t[0]], nu[t[1]]
            used_vals.update(range(min(a, b), max(a, b) + 1))
    free_vals = [v for v in range(1, n + 1) if v not in used_vals]
    if len(free_vals) < sum(filler_per_gap):
        return None
    rng.shuffle(free_vals)

    stack = []
    gap_idx = 0
    for t in tokens:
        if t is None:
            take = filler_per_gap[gap_idx]
            gap_idx += 1
            for _ in range(take):
                stack.append(free_vals.pop())
        elif t[0] == t[1]:
            stack.append(nu[t[0]])
        else:
            a, b = nu[t[0]], nu[t[1]]
            step = 1 if b > a else -1
            stack.extend(range(a, b + step, step))
    stack.extend(free_vals)  # leftovers go to the bottom only if trailing gap
    if free_vals and tokens[-1] is not None:
        return None
    # relabel to a permutation of 1..len(stack) preserving adjacency
    vals = sorted(stack)
    if vals != list(range(1, len(stack) + 1)):
        rank = {v: i + 1 for i, v in enumerate(vals)}
        consec = all(b - a == 1 for a, b in zip(vals, vals[1:]))
        if not consec:
            return None  # value gaps would change adjacency; reject
        stack = [rank[v] for v in stack]
    return tuple(stack)


def check_sample(parents_path, children_path, per_case, seed=11):
    parents = {pid: (t, e, c) for pid, _, t, e, c in load(parents_path)}
    kids_of = {}
    for cid, pid, ct, ce, cc in load(children_path):
        kids_of.setdefault(pid, []).append((ct, ce, cc))
    rng = random.Random(seed)
    holes = 0
    checked = 0
    skipped = 0
    for pid, (ptoks, pedges, pclosed) in parents.items():
        got = 0
        tries = 0
        while got < per_case and tries < per_case * 40:
            tries += 1
            sigma = sample_stack(ptoks, pedges, pclosed, rng)
            if sigma is None:
                continue
            if not matches(ptoks, pedges, pclosed, sigma):
                continue
            got += 1
            checked += 1
            if not any(matches(ct, ce, cc, sigma)
                       for ct, ce, cc in kids_of.get(pid, [])):
                holes += 1
                if holes <= 5:
                    print(f"COVERAGE HOLE parent={pid} sigma={sigma}")
        if got == 0:
            skipped += 1
    print(f"sample: {checked} matching stacks across {len(parents)} parents "
          f"({skipped} parents yielded no sample), coverage holes: {holes}")
    return holes == 0


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("mode", choices=["structural", "mini", "sample"])
    ap.add_argument("paths", nargs="*")
    ap.add_argument("--nmax", type=int, default=7)
    ap.add_argument("--per-case", type=int, default=20)
    args = ap.parse_args()
    if args.mode == "structural":
        ok = check_structural(args.paths[0], args.paths[1])
    elif args.mode == "mini":
        ok = check_mini(args.nmax)
    else:
        ok = check_sample(args.paths[0], args.paths[1], args.per_case)
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
