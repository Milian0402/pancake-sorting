#!/usr/bin/env python3
"""Consolidated experiments behind notebook/restart-rate-attack.md.

Never-break cyclic adjacency game: engine, exhaustive offline sweeps,
adversarial families, and the capped anonymity minimax (uniform and typed
potential scoring, run-maximality enforced on adversary placements).
Single process, stdlib only. Run with PYTHONHASHSEED=0.

Commands:
  verify                          engine vs swing13 trace + swing12 table
  sweep N [N...]                  exhaustive reverse-BFS offline sweep
  ladder K [K...]                 all-domino ladder worst case (n = 2K)
  minimax MODE K A c B1,B2,.. N.. typed capped game, B scanned
  seeded MODE K A c B N [N...]    typed capped game from a seeded 2-block
  uniform MODE K p q N [N...]     uniform-scored capped game (superseded)
  trace-ladder K                  optimal offline line for the ladder
  trace-minimax N K MODE typed A B c   optimal minimax line (typed)
  trace-minimax N K MODE p q           optimal minimax line (uniform)
"""
import itertools, random, sys, time

# ============================== engine ==============================

"""Never-break cyclic adjacency game engine.

State: tuple of blocks, top of stack first. Block = (t, b, l): value at the
block's top position, value at its bottom position, length. Values live on
the cycle Z_n (adjacency mod n). A block is a contiguous arc read
monotonically (+1 or -1 mod n) from t to b.

Flip at cut j (1 <= j < m): reverse the order of the first j blocks and flip
each one's orientation ((t,b,l) -> (b,t,l)). The one new junction is between
the old top value state[0][0] (now at the bottom of the flipped prefix) and
the top value of block j+1. If those are cycle-adjacent the two blocks merge
(directions are automatically compatible because each value occurs once).

Done: single block (m == 1).
"""

def flip(state, j, n):
    """Apply never-break flip at cut j. Returns (new_state, merged_bool).
    j == len(state) flips the whole stack (legal, never merges)."""
    pre = tuple((b, t, l) for (t, b, l) in reversed(state[:j]))
    rest = state[j:]
    if not rest:
        return pre, False
    land = pre[-1][1]          # old top value, now bottom of flipped prefix
    tgt = rest[0][0]           # top value of the block below the cut
    if (land + 1) % n == tgt or (land - 1) % n == tgt:
        tb, _, tl = pre[-1]
        _, bb, bl = rest[0]
        merged = (tb, bb, tl + bl)
        return pre[:-1] + (merged,) + rest[1:], True
    return pre + rest, False


def moves(state, n):
    m = len(state)
    for j in range(1, m + 1):
        yield flip(state, j, n)


def bfs_min_flips(start, n, cap=64, want_partial=False):
    """Min flips to reach a single block. Optionally also the min flips to
    reach each merge count (partial credit curve)."""
    m0 = len(start)
    if m0 == 1:
        return (0, {}) if want_partial else 0
    seen = {start}
    frontier = [start]
    depth = 0
    partial = {}
    while frontier and depth < cap:
        depth += 1
        nxt = []
        for s in frontier:
            for s2, merged in moves(s, n):
                if s2 in seen:
                    continue
                seen.add(s2)
                mm = m0 - len(s2)
                if mm and mm not in partial:
                    partial[mm] = depth
                if len(s2) == 1:
                    return (depth, partial) if want_partial else depth
                nxt.append(s2)
        frontier = nxt
    return (None, partial) if want_partial else None


def parse_perm(perm):
    """Concrete permutation (tuple of values 0..n-1, top first) -> block state."""
    n = len(perm)
    blocks = []
    i = 0
    while i < n:
        j = i
        if j + 1 < n:
            d = (perm[j + 1] - perm[j]) % n
            if d in (1, n - 1):
                step = d
                while j + 1 < n and (perm[j + 1] - perm[j]) % n == step:
                    j += 1
        blocks.append((perm[i], perm[j], j - i + 1))
        i = j + 1
    return tuple(blocks)


def show(state):
    return " ".join(f"[{t}..{b}]x{l}" if l > 1 else f"{t}" for (t, b, l) in state)


# ===================== offline exhaustive sweep =====================

"""E2: exact min never-break flips-to-done for EVERY state at n=7,8 (and 9 if
it fits), via reverse BFS from the sorted (single-block) sinks.

Outputs: worst dist per block-count m, worst ratio dist/(m-1), witnesses,
and family extracts (all-singletons, all-dominoes, block-3+singletons).
"""

def raw_flip(state, j):
    return tuple((b, t, l) for (t, b, l) in reversed(state[:j])) + state[j:]

def bdirs(t, b, l, n):
    """All directions consistent with (t, b, l); two when l == n/2 + 1."""
    if l == 1:
        return ()
    return tuple(d for d in (1, -1) if (t + d * (l - 1)) % n == b)

def valid(s, n):
    """True iff the blocks of s partition Z_n into consistent arcs."""
    total = set()
    amb = None
    for (t, b, l) in s:
        if l == 1:
            if t != b or t in total:
                return False
            total.add(t)
            continue
        ds = bdirs(t, b, l, n)
        if not ds:
            return False
        if len(ds) == 2:
            if amb is not None:
                return False
            amb = (t, b, l)
            continue
        vals = {(t + ds[0] * i) % n for i in range(l)}
        if len(vals) != l or vals & total:
            return False
        total |= vals
    if amb is None:
        return len(total) == n
    t, b, l = amb
    rem = set(range(n)) - total
    if len(rem) != l:
        return False
    return any({(t + d * i) % n for i in range(l)} == rem for d in (1, -1))

def preds(sp, n):
    """All states s with a never-break flip s -> sp."""
    out = []
    m = len(sp)
    # (a) non-merging predecessors (including the whole-stack flip j == m)
    for j in range(1, m + 1):
        s = raw_flip(sp, j)
        s2, merged = flip(s, j, n)
        if not merged:
            # involution guarantees s2 == sp when no merge
            out.append(s)
    # (b) merging predecessors: split block i at k, unflip at cut i+1
    for i, (t, b, l) in enumerate(sp):
        if l < 2:
            continue
        for d in bdirs(t, b, l, n):
            for k in range(1, l):
                C = (t, (t + d * (k - 1)) % n, k)
                D = ((t + d * k) % n, b, l - k)
                spp = sp[:i] + (C, D) + sp[i + 1:]
                if not valid(spp, n):
                    continue
                s = raw_flip(spp, i + 1)
                s2, merged = flip(s, i + 1, n)
                if merged and s2 == sp:
                    out.append(s)
    return out

def sweep(n, report_every=500000):
    t0 = time.time()
    # terminals: single blocks
    seeds = []
    for t in range(n):
        for d in (1, -1):
            seeds.append(((t, (t + d * (n - 1)) % n, n),))
    dist = {}
    frontier = []
    for s in seeds:
        dist[s] = 0
        frontier.append(s)
    depth = 0
    while frontier:
        depth += 1
        nxt = []
        for sp in frontier:
            for s in preds(sp, n):
                if s not in dist:
                    dist[s] = depth
                    nxt.append(s)
        frontier = nxt
        print(f"  n={n} depth {depth}: +{len(nxt)} states "
              f"(total {len(dist)}) {time.time()-t0:.1f}s", flush=True)
    return dist

def contracted(s, n):
    """True iff no false boundary: no positionally consecutive blocks whose
    touching ends are value-adjacent (a parsed permutation is contracted, and
    forward never-break play preserves it)."""
    for i in range(len(s) - 1):
        lo = s[i][1]        # bottom value of upper block
        hi = s[i + 1][0]    # top value of lower block
        if (lo + 1) % n == hi or (lo - 1) % n == hi:
            return False
    return True

def analyze(dist, n):
    worst_per_m = {}
    wit_per_m = {}
    fam = {"singl": (0, None), "domino": (0, None), "blk3": (0, None)}
    ncontr = 0
    for s, d in dist.items():
        m = len(s)
        if m == 1 or not contracted(s, n):
            continue
        ncontr += 1
        if d > worst_per_m.get(m, -1):
            worst_per_m[m] = d
            wit_per_m[m] = s
        if all(l == 1 for (_, _, l) in s):
            if d > fam["singl"][0]:
                fam["singl"] = (d, s)
        if n % 2 == 0 and all(l == 2 for (_, _, l) in s):
            if d > fam["domino"][0]:
                fam["domino"] = (d, s)
        if m == n - 2 and sorted(l for (_, _, l) in s) == [1] * (n - 3) + [3]:
            if d > fam["blk3"][0]:
                fam["blk3"] = (d, s)
    print(f"n={n}: states={len(dist)} (contracted, m>1: {ncontr})")
    for m in sorted(worst_per_m):
        d = worst_per_m[m]
        print(f"  m={m:2d} blocks: worst dist={d:2d}  ratio={d/(m-1):.3f}  "
              f"witness: {show(wit_per_m[m])}")
    best = max(((d / (len(s) - 1), s, d) for s, d in dist.items()
                if len(s) > 1 and contracted(s, n)), key=lambda x: x[0])
    print(f"  GLOBAL worst ratio (contracted): {best[0]:.4f} at "
          f"{show(best[1])} (dist {best[2]}, m={len(best[1])})")
    for k, (d, s) in fam.items():
        if s is not None:
            print(f"  family {k}: worst dist={d} m={len(s)} "
                  f"ratio={d/(len(s)-1):.3f}  witness: {show(s)}")

def validate(dist, n, trials=60):
    random.seed(0)
    keys = list(dist.keys())
    for _ in range(trials):
        s = random.choice(keys)
        if len(s) == 1:
            continue
        fwd = bfs_min_flips(s, n)
        assert fwd == dist[s], (show(s), fwd, dist[s])
    print(f"  validation vs forward BFS: {trials} random states OK")


# ======================= adversarial families =======================

"""E2b: offline exchange rate at scale. Forward BFS on designed families:
- all-domino states (density 1/2): n=8,10,12
- k hostile dominoes + singletons (low density): n=9..12
Exhaustive over stack orders and orientations (value phase fixed by rotation
symmetry where valid). Reports worst dist, ratio per merge, witness.
"""

def all_domino_starts(n):
    """All contracted stacks of n/2 dominoes; phase fixed to pairs (0,1),(2,3)...
    by rotation symmetry (the other matching phase is a rotation by 1)."""
    k = n // 2
    pairs = [(2 * i, 2 * i + 1) for i in range(k)]
    for order in itertools.permutations(range(k)):
        for bits in range(1 << k):
            st = []
            for idx, o in enumerate(order):
                a, b = pairs[o]
                if (bits >> idx) & 1:
                    st.append((b, a, 2))
                else:
                    st.append((a, b, 2))
            st = tuple(st)
            if contracted(st, n):
                yield st

def mixed_starts(n, dominoes):
    """dominoes = list of value pairs (a, a+1); the rest singletons.
    All stack orders x orientations."""
    used = set()
    for (a, b) in dominoes:
        used.add(a); used.add(b)
    singles = [v for v in range(n) if v not in used]
    objs = [("d", i) for i in range(len(dominoes))] + [("s", v) for v in singles]
    for order in itertools.permutations(objs):
        nd = len(dominoes)
        for bits in range(1 << nd):
            st = []
            for (kind, x) in order:
                if kind == "s":
                    st.append((x, x, 1))
                else:
                    a, b = dominoes[x]
                    if (bits >> x) & 1:
                        st.append((b, a, 2))
                    else:
                        st.append((a, b, 2))
            st = tuple(st)
            if contracted(st, n):
                yield st

def family_worst(gen, n, label, cap=64):
    t0 = time.time()
    worst = (-1, None)
    cnt = 0
    for st in gen:
        cnt += 1
        d = bfs_min_flips(st, n, cap=cap)
        if d > worst[0]:
            worst = (d, st)
    d, st = worst
    m = len(st)
    print(f"{label}: starts={cnt} worst dist={d} merges={m-1} "
          f"ratio={d/(m-1):.3f} witness: {show(st)} [{time.time()-t0:.1f}s]",
          flush=True)
    return worst


# ==================== capped anonymity minimax ======================

"""E3: capped anonymity minimax (the reveal-game restart-rate measurement).

State: tuple of n slots, each a known value in 0..n-1 or None. The lazy
adversary owns every None slot, memoryless (repo-game over-approximation:
no-merge fiat at anonymous junctions, re-choosable after forgets).

Strategy moves:
  flip(d), d=1..n: cost 1. Illegal if the cut is inside a known block
    (slots d, d+1 known and cycle-adjacent). Junction (old slot 1 value vs
    old slot d+1 value): merges iff both known and cycle-adjacent (the
    adversary never gifts an anonymous merge). If the new top is None the
    adversary commits it (its choice of pool value).
  observe(w): cost 0. Legal iff w in pool, w cycle-adjacent to a known
    value, and #known < K. Adversary answers: place w at any None slot p,
    optionally as a face-down pair (also commit w's far neighbor w' at the
    None slot directly above p) when w' is in the pool.
  forget(i): cost 0. Slot i>1 known -> None (value re-pools).

Objective: W = q*flips - p*merges, adversary maximizes, strategy minimizes,
terminal = single known block spanning the stack (W += 0 there). Merges are
junction contractions only (adversary concessions are not merges).
Value iteration; no negative cycles because in-block boundary count is
monotone nondecreasing and flips cost q > 0.
"""

INF = float("inf")


def make_game(n, K, p, q, cap_mode="slots", A=None, B=None, c=None):
    """Uniform scoring (A=B) when A is None: flip cost q, merge credit p.
    Typed scoring otherwise: flip cost c, merge drops 2A-B / A / B by the
    junction run sizes (repo potential), forgets charged by knowledge-
    potential loss, endpoint-only."""
    NONE = n  # sentinel for canon
    typed = A is not None

    def adj(a, b):
        return (a - b) % n in (1, n - 1)

    def runs_at(stack):
        """List of (start_index, length) of maximal known runs."""
        out = []
        i = 0
        while i < n:
            if stack[i] is None:
                i += 1
                continue
            j = i
            while j + 1 < n and stack[j + 1] is not None and adj(stack[j], stack[j + 1]):
                j += 1
            out.append((i, j - i + 1))
            i = j + 1
        return out

    def tokens(stack):
        """Number of maximal known runs (repo-style tokens)."""
        t = 0
        prev_known = False
        for v in stack:
            if v is not None and not prev_known:
                t += 1
            prev_known = v is not None
        return t

    def canon(stack):
        best = None
        best_real = None
        for refl in (False, True):
            for c in range(n):
                real = tuple(
                    None if v is None else (((n - v) if refl else v) + c) % n
                    for v in stack)
                key = tuple(NONE if v is None else v for v in real)
                if best is None or key < best:
                    best = key
                    best_real = real
        return best_real

    def in_block(stack, d):
        # boundary between slot d and d+1 (1-indexed), stack 0-indexed
        a, b = stack[d - 1], stack[d]
        return a is not None and b is not None and adj(a, b)

    def done(stack):
        if any(v is None for v in stack):
            return False
        return all(in_block(stack, d) for d in range(1, n))

    def pool_of(stack):
        known = {v for v in stack if v is not None}
        return [v for v in range(n) if v not in known]

    def flip_apply(stack, d):
        return tuple(reversed(stack[:d])) + stack[d:]

    def successors(stack):
        """Yield (cost_units, kind, list_of_next_states) where the adversary
        picks the worst state in the list. kind is 'min-edge': each yielded
        item is one strategy move; its value = cost + max over the list."""
        pool = pool_of(stack)
        known_cnt = n - len(pool)

        def extends(s3, i):
            """Placement at slot i creates an in-block boundary with an
            already-known neighbor slot (violates run maximality)."""
            v = s3[i]
            if i > 0 and s3[i - 1] is not None and adj(s3[i - 1], v):
                return True
            if i + 1 < n and s3[i + 1] is not None and adj(s3[i + 1], v):
                return True
            return False

        def junction_drop(s2, d):
            """Typed potential drop of the junction merge at boundary d of s2
            (both slots known and adjacent). Sizes of the two pieces."""
            i = d - 1
            while i - 1 >= 0 and s2[i - 1] is not None and adj(s2[i - 1], s2[i]):
                i -= 1
            up_len = d - i
            j = d
            while j + 1 < n and s2[j + 1] is not None and adj(s2[j], s2[j + 1]):
                j += 1
            down_len = j - d + 1
            if up_len == 1 and down_len == 1:
                return 2 * A - B
            if up_len == 1 or down_len == 1:
                return A
            return B

        # --- flips
        for d in range(1, n + 1):
            if d < n and in_block(stack, d):
                continue
            s2 = flip_apply(stack, d)
            merged = 0
            if d < n:
                a, b = s2[d - 1], s2[d]
                if a is not None and b is not None and adj(a, b):
                    merged = 1
            if typed:
                cost = c - (junction_drop(s2, d) if merged else 0)
            else:
                cost = q - p * merged
            tag = "flip+MERGE" if merged else "flip"
            if s2[0] is None:
                outs = []
                gifts = []
                for v in pool:
                    s3 = list(s2)
                    s3[0] = v
                    s3 = tuple(s3)
                    (gifts if extends(s3, 0) else outs).append(s3)
                # maximality: the adversary materializes only non-extending
                # tops unless the pool forces a gift
                yield cost, (outs if outs else gifts), tag
            else:
                yield cost, [s2], tag
        # --- observes
        room = (tokens(stack) < K) if cap_mode == "tokens" else (known_cnt < K)
        if room and known_cnt > 0:
            known = {v for v in stack if v is not None}
            for w in pool:
                near = [u for u in (w - 1, w + 1) if (u % n) in known]
                if not near:
                    continue
                u = near[0] % n
                wf = (2 * w - u) % n  # far neighbor of w
                outs = []
                gifts = []
                for i, v in enumerate(stack):
                    if v is not None:
                        continue
                    s3 = list(stack)
                    s3[i] = w
                    s3 = tuple(s3)
                    (gifts if extends(s3, i) else outs).append(s3)
                    if wf in pool and wf != w and i > 0 and stack[i - 1] is None:
                        s4 = list(stack)
                        s4[i] = w
                        s4[i - 1] = wf
                        s4 = tuple(s4)
                        # the pair's internal boundary is declared at birth;
                        # its outer boundaries must be non-extending
                        ok = not (i - 2 >= 0 and s4[i - 2] is not None
                                  and adj(s4[i - 2], wf))
                        ok = ok and not (i + 1 < n and s4[i + 1] is not None
                                         and adj(s4[i + 1], w))
                        (outs if ok else gifts).append(s4)
                if outs or gifts:
                    yield 0, (outs if outs else gifts), "observe"
        # --- forgets (not the top slot), endpoint-of-run only; charged A per
        # slot (the maximal re-harvest of the freed value), which is the
        # cheapest sound charge: anything less admits credit farming
        if typed:
            for i in range(1, n):
                if stack[i] is None:
                    continue
                up_in = in_block(stack, i)                    # (i-1, i)
                dn_in = i + 1 < n and in_block(stack, i + 1)  # (i, i+1)
                if up_in and dn_in:
                    continue  # interior slots not forgettable
                s3 = list(stack)
                s3[i] = None
                yield A, [tuple(s3)], "forget"
        else:
            for i in range(1, n):
                if stack[i] is not None:
                    refund = 0
                    if in_block(stack, i):
                        refund += 1
                    if i + 1 < n and in_block(stack, i + 1):
                        refund += 1
                    s3 = list(stack)
                    s3[i] = None
                    yield p * refund, [tuple(s3)], "forget"

    return canon, done, successors


def solve(n, K, p, q, max_rounds=400, verbose=False, cap_mode="slots",
          A=None, B=None, c=None, seed_block=0):
    canon, done, successors = make_game(n, K, p, q, cap_mode=cap_mode,
                                        A=A, B=B, c=c)
    if seed_block:
        st = [None] * n
        for i in range(seed_block):
            st[i] = i
        start = canon(tuple(st))
    else:
        start = canon(tuple([None] * n))
    # discover reachable states (canonical) and cache edges
    edges = {}
    stack_list = [start]
    seen = {start}
    while stack_list:
        s = stack_list.pop()
        if done(s):
            edges[s] = None
            continue
        es = []
        for cost, outs, _tag in successors(s):
            octs = [canon(o) for o in outs]
            for o in octs:
                if o not in seen:
                    seen.add(o)
                    stack_list.append(o)
            es.append((cost, octs))
        edges[s] = es
    # value iteration to fixpoint
    V = {s: (0 if e is None else INF) for s, e in edges.items()}
    for rnd in range(max_rounds):
        changed = False
        for s, es in edges.items():
            if es is None:
                continue
            best = INF
            for cost, outs in es:
                worst = max(V[o] for o in outs)
                if worst < INF and cost + worst < best:
                    best = cost + worst
            if best < V[s] - 1e-9:
                V[s] = best
                changed = True
        guard = (A if A is not None else p) * 6 * n
        if V[start] < -guard:
            raise RuntimeError("negative cycle: unsound scoring")
        if not changed:
            break
    return V[start], len(edges), rnd


# ============================= tracers ==============================

"""E4: extract optimal lines.
(a) offline optimal trace for the k-domino ladder (why batching fails);
(b) minimax optimal line of the capped anonymity game (the adversary's
    forcing pattern; check whether the strategy ever forgets on-line).
"""




def offline_trace(start, n):
    # BFS with parents, then replay
    seen = {start: (None, None)}
    frontier = [start]
    goal = None
    while frontier and goal is None:
        nxt = []
        for s in frontier:
            for j in range(1, len(s) + 1):
                s2, merged = flip(s, j, n)
                if s2 not in seen:
                    seen[s2] = (s, j)
                    if len(s2) == 1:
                        goal = s2
                        break
                    nxt.append(s2)
            if goal:
                break
        frontier = nxt
    path = []
    cur = goal
    while cur is not None:
        par, j = seen[cur]
        path.append((cur, j))
        cur = par
    path.reverse()
    merges = restarts = 0
    prev = None
    for (s, j) in path:
        if prev is not None:
            tag = "MERGE" if len(s) < len(prev) else "restart"
            if tag == "MERGE":
                merges += 1
            else:
                restarts += 1
            print(f"  cut {j}: {show(s)}   <{tag}>")
        else:
            print(f"  start: {show(s)}")
        prev = s
    print(f"  total: {len(path)-1} flips, {merges} merges, {restarts} restarts")


def ladder(k):
    n = 2 * k
    st = tuple((2 * i + 1, 2 * i, 2) for i in range(k))
    return st, n


def minimax_trace(n, K, p, q, mode, max_steps=80, A=None, B=None, c=None):
    canon, done, successors = make_game(n, K, p, q, cap_mode=mode,
                                        A=A, B=B, c=c)
    start = canon(tuple([None] * n))
    edges = {}
    todo = [start]
    seen = {start}
    while todo:
        s = todo.pop()
        if done(s):
            edges[s] = None
            continue
        es = []
        for cost, outs, tag in successors(s):
            octs = [canon(o) for o in outs]
            for o in octs:
                if o not in seen:
                    seen.add(o)
                    todo.append(o)
            es.append((cost, octs, tag))
        edges[s] = es
    V = {s: (0 if e is None else INF) for s, e in edges.items()}
    for rnd in range(400):
        changed = False
        for s, es in edges.items():
            if es is None:
                continue
            best = INF
            for cost, outs, _t in es:
                worst = max(V[o] for o in outs)
                if worst < INF and cost + worst < best:
                    best = cost + worst
            if best < V[s] - 1e-9:
                V[s] = best
                changed = True
        if not changed:
            break

    def pstack(s):
        return "".join("." if v is None else str(v) for v in s)

    s = start
    flips = merges = 0
    print(f"minimax line n={n} K={K}({mode}) r={p}/{q}, V={V[s]:g}")
    for step in range(max_steps):
        es = edges[s]
        if es is None:
            break
        # strategy: argmin move
        best, bm = INF, None
        for cost, outs, tag in es:
            worst = max(V[o] for o in outs)
            if worst < INF and cost + worst < best:
                best = cost + worst
                bm = (cost, outs, tag)
        cost, outs, tag = bm
        # adversary: argmax successor
        nxt = max(outs, key=lambda o: V[o])
        fc = c if A is not None else q
        if tag == "flip":
            flips += 1
            kind = "flip(restart)"
        elif tag == "flip+MERGE":
            flips += 1
            merges += 1
            kind = f"flip(MERGE,drop={fc-cost:g})"
        else:
            kind = tag.upper()
        print(f"  {pstack(s)} --[{kind} c={cost:g}]--> {pstack(nxt)}  "
              f"V:{V[s]:g}->{V[nxt]:g}")
        s = nxt
    print(f"  totals: flips={flips} merges={merges}")


# =============================== CLI ================================

def _verify():
    n = 9
    perm = tuple(v - 1 for v in (1, 7, 8, 9, 5, 3, 6, 4, 2))
    start = parse_perm(perm)
    d = bfs_min_flips(start, n)
    print("swing13 start:", show(start), "min never-break flips:", d,
          "(recorded: 7)")
    state = start
    merges = 0
    for ec in (4, 3, 6, 7, 5, 8, 2):
        acc = 0
        bj = None
        for idx, (t, b, l) in enumerate(state):
            acc += l
            if acc == ec:
                bj = idx + 1
                break
        state, merged = flip(state, bj, n)
        merges += merged
    print("trace replay merges:", merges, "(recorded: 6), final blocks:",
          len(state))
    for n2 in (7, 8, 9):
        worst = {}
        singles = list(range(3, n2))
        for order in itertools.permutations(range(n2 - 2)):
            for orient in (0, 1):
                blocks = []
                for o in order:
                    if o == 0:
                        blocks.append((0, 2, 3) if orient == 0 else (2, 0, 3))
                    else:
                        v = singles[o - 1]
                        blocks.append((v, v, 1))
                st = tuple(blocks)
                if not contracted(st, n2):
                    continue
                _, partial = bfs_min_flips(st, n2, want_partial=True)
                partial[len(st) - 1] = bfs_min_flips(st, n2)
                for mm, fl in partial.items():
                    worst[mm] = max(worst.get(mm, 0), fl)
        print(f"n={n2} block-3 worst partial curve:",
              {mm: worst[mm] for mm in sorted(worst)})
    print("swing12 reference: n=7 {1:1,2:2,3:4,4:5} n=8 {1:1,2:2,3:3,4:5,"
          "5:6} n=9 {1:1,2:2,3:3,4:5,5:6,6:7}")


def main():
    cmd = sys.argv[1]
    if cmd == "verify":
        _verify()
    elif cmd == "sweep":
        for n in (int(x) for x in sys.argv[2:]):
            d = sweep(n)
            validate(d, n)
            analyze(d, n)
    elif cmd == "ladder":
        for k in (int(x) for x in sys.argv[2:]):
            n = 2 * k
            family_worst(all_domino_starts(n), n, f"n={n} all-domino")
    elif cmd == "minimax":
        mode = sys.argv[2]
        K, A, c = int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5])
        Bs = [int(x) for x in sys.argv[6].split(",")]
        for n in (int(x) for x in sys.argv[7:]):
            cells = []
            best = None
            for B in Bs:
                val, nstates, _ = solve(n, K, 0, 0, cap_mode=mode,
                                        A=A, B=B, c=c)
                cells.append(f"B={B}: W={val:g}")
                best = val if best is None else min(best, val)
            print(f"n={n} K={K}({mode}) A/c={A}/{c}: " + "  ".join(cells)
                  + f"   [best W={best:g}]", flush=True)
    elif cmd == "seeded":
        mode = sys.argv[2]
        K, A, c, B = (int(x) for x in sys.argv[3:7])
        prev = None
        for n in (int(x) for x in sys.argv[7:]):
            val, nstates, _ = solve(n, K, 0, 0, cap_mode=mode, A=A, B=B,
                                    c=c, seed_block=2)
            inc = "" if prev is None else f"  dW={val - prev:+g}"
            print(f"n={n} K={K}({mode}) A/c={A}/{c} B={B} seeded: "
                  f"W={val:g}{inc}", flush=True)
            prev = val
    elif cmd == "uniform":
        mode = sys.argv[2]
        K, p, q = int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5])
        for n in (int(x) for x in sys.argv[6:]):
            val, nstates, _ = solve(n, K, p, q, cap_mode=mode)
            print(f"n={n} K={K}({mode}) r={p}/{q}: W={val:g} "
                  f"states={nstates}", flush=True)
    elif cmd == "trace-ladder":
        k = int(sys.argv[2])
        st, n = ladder(k)
        print(f"ladder k={k} (n={n}):")
        offline_trace(st, n)
    elif cmd == "trace-minimax":
        n, K = int(sys.argv[2]), int(sys.argv[3])
        mode = sys.argv[4]
        if sys.argv[5] == "typed":
            A, B, c = (int(x) for x in sys.argv[6:9])
            minimax_trace(n, K, 0, 0, mode, A=A, B=B, c=c)
        else:
            p, q = int(sys.argv[5]), int(sys.argv[6])
            minimax_trace(n, K, p, q, mode)
    else:
        print(__doc__)


if __name__ == "__main__":
    main()
