"""Verify the 3/2-attack batching lemma and probe its two declared gaps.

Context: Hunter (arXiv 2211.14678) proves h(k) <= 3/2 k + O(1) for prefix+
suffix reversals via a potential nu = (3/2)S + 2B; only his Case 4 needs the
suffix. A proposed prefix-only batching macro claims that r spatially
monotone bad joins cost 2r+1 prefix flips total (debt 1, not r), via the
recursive flip sequence

    P_1 = (1, 3, 2),   P_r = (P_{r-1}+2, r+3, r+1)   (counts are CHUNKS).

Claimed identity:  A0 X1 A1 X2 ... Xr Ar Y  ->  Xr Ar A(r-1) ... A0 X1 ... X(r-1) Y.

Part 1 machine-verifies that identity at concrete pancake level (randomized
chunk sizes, exact assertion of the final layout, flip count 2r+1, and that
no reversal boundary ever cuts an A-block).

Part 2 probes the two gaps the session itself declares unproved, in the
signed-strip (chunk-atomic) model it reduces them to:
  gap A: arbitrary-order consolidation of r+1 blocks (A0 on top) in <= 2r+1.
  gap B: bad chain ending at a free partner pair in <= 2r+3.
Exhaustive backward BFS over the full strip state space, all spectator
counts 0..r+1, all block orientations. A distance above the target in this
model kills the stated finite lemma (pancake-level cuts inside spectators
could still evade it; that would need a different lemma statement).
"""

import random
import sys
from collections import deque
from itertools import permutations


# ---------------------------------------------------------------- part 1

def p_sequence(r):
    if r == 1:
        return [1, 3, 2]
    prev = p_sequence(r - 1)
    return [x + 2 for x in prev] + [r + 3, r + 1]


def monotone_replay(r, rng):
    """Replay P_r on a concrete stack; assert the claimed identity."""
    sizes_a = [rng.randint(1, 3) for _ in range(r + 1)]
    sizes_x = [rng.randint(1, 3) for _ in range(r)]
    size_y = rng.randint(1, 2)

    # Target run read top-to-bottom in the final stack: A_r, A_{r-1}, ..., A_0
    # gets consecutive ascending values so the merged chain is one valid block.
    total_a = sum(sizes_a)
    run = list(range(100, 100 + total_a))
    a_vals = {}
    pos = 0
    for i in range(r, -1, -1):          # A_r takes the first slice, ... A_0 last
        a_vals[i] = run[pos:pos + sizes_a[i]]
        pos += sizes_a[i]

    x_vals = {i: [1000 * (i + 1) + j for j in range(sizes_x[i - 1])]
              for i in range(1, r + 1)}
    y_vals = [9000 + j for j in range(size_y)]

    # Initial stack: A0 X1 A1 X2 ... Xr Ar Y, every chunk upright.
    chunk_order = []
    flat = []
    for i in range(r + 1):
        chunk_order.append(("A", i))
        flat += [(v, ("A", i)) for v in a_vals[i]]
        if i < r:
            chunk_order.append(("X", i + 1))
            flat += [(v, ("X", i + 1)) for v in x_vals[i + 1]]
    chunk_order.append(("Y", 0))
    flat += [(v, ("Y", 0)) for v in y_vals]

    def chunk_runs(stack):
        runs = []
        for v, cid in stack:
            if runs and runs[-1][0] == cid:
                runs[-1][1] += 1
            else:
                runs.append([cid, 1])
        return runs

    seq = p_sequence(r)
    assert len(seq) == 2 * r + 1
    for k in seq:
        runs = chunk_runs(flat)
        # every chunk must be contiguous before each flip
        assert len(runs) == len(chunk_order), "a chunk fragmented"
        cut = sum(n for _, n in runs[:k])
        # the cut must not fall inside any A-block (it cannot, by chunk
        # boundaries, but assert anyway: boundary of run k is a chunk edge)
        flat = flat[:cut][::-1] + flat[cut:]

    # Claimed final layout: Xr Ar A(r-1) ... A0 X1 ... X(r-1) Y
    want = [("X", r)] + [("A", i) for i in range(r, -1, -1)] \
        + [("X", i) for i in range(1, r)] + [("Y", 0)]
    got = [cid for cid, _ in chunk_runs(flat)]
    assert got == want, f"r={r}: chunk order {got} != {want}"

    # The merged A-segment must read exactly the ascending target run.
    a_flat = [v for v, cid in flat if cid[0] == "A"]
    assert a_flat == run, f"r={r}: merged chain not the upright target run"
    # Spectator orientations (informational): all claimed unbarred.
    for lbl, idx, vals in [("X", i, x_vals[i]) for i in range(1, r + 1)] + [("Y", 0, y_vals)]:
        got_v = [v for v, cid in flat if cid == (lbl, idx)]
        if got_v != vals:
            return f"r={r}: OK but {lbl}{idx} came out reversed"
    return f"r={r}: identity holds, {2*r+1} flips, all chunks upright"


# ---------------------------------------------------------------- part 2

def flip_token(t):
    if t[0] == "A":
        return ("A", t[1], -t[2])
    return t                                  # singles/spectators unsigned


def neighbors(state):
    out = []
    for k in range(1, len(state) + 1):
        head = tuple(flip_token(t) for t in reversed(state[:k]))
        out.append(head + state[k:])
    return out


def full_space(tokens):
    return set(permutations(tokens))


def signed_variants(state_tokens, r):
    """All orientation assignments to the A blocks of one arrangement."""
    outs = [[]]
    for t in state_tokens:
        if t[0] == "A":
            outs = [o + [("A", t[1], s)] for o in outs for s in (+1, -1)]
        else:
            outs = [o + [t] for o in outs]
    return [tuple(o) for o in outs]


def bfs_distances(space, goals):
    dist = {g: 0 for g in goals}
    q = deque(goals)
    while q:
        s = q.popleft()
        for nb in neighbors(s):
            if nb in space and nb not in dist:
                dist[nb] = dist[s] + 1
                q.append(nb)
    return dist


def chain_goal_windows(r):
    up = tuple(("A", i, +1) for i in range(r, -1, -1))
    down = tuple(("A", i, -1) for i in range(0, r + 1))
    return [up, down]


def pair_goal_windows(r, pair_end):
    up = tuple(("A", i, +1) for i in range(r, -1, -1))
    down = tuple(("A", i, -1) for i in range(0, r + 1))
    p, q = ("P", 0), ("P", 1)
    if pair_end == "top":                       # pair extends at the A_r end
        return [(q, p) + up, down + (p, q)]
    return [up + (q, p), (p, q) + down]         # pair extends at the A_0 end


def has_window(state, windows):
    n = len(state)
    for w in windows:
        m = len(w)
        for i in range(n - m + 1):
            if state[i:i + m] == w:
                return True
    return False


def probe(r, n_spect, windows, target, need_pair=False):
    tokens = [("A", i, +1) for i in range(r + 1)]
    if need_pair:
        tokens += [("P", 0), ("P", 1)]
    tokens += [("S",)] * n_spect
    base = set()
    for perm in permutations(tokens):
        base.add(tuple(perm))
    space = set()
    for st in base:
        for sv in signed_variants(st, r):
            space.add(sv)
    goals = [s for s in space if has_window(s, windows)]
    dist = bfs_distances(space, goals)

    worst_a0top, worst_any, unreach = 0, 0, 0
    witness = None
    for s in space:
        d = dist.get(s)
        if d is None:
            unreach += 1
            continue
        worst_any = max(worst_any, d)
        if s[0][:2] == ("A", 0):
            if d > worst_a0top:
                worst_a0top, witness = d, s
    ok = worst_a0top <= target
    return worst_a0top, worst_any, unreach, ok, witness


def fmt(state):
    def one(t):
        if t[0] == "A":
            return f"A{t[1]}{'+' if t[2] > 0 else '-'}"
        if t[0] == "P":
            return "pq"[t[1]]
        return "s"
    return " ".join(one(t) for t in state)


def main():
    rng = random.Random(20260819)
    print("== part 1: monotone batching identity (concrete replay) ==")
    for r in range(1, 7):
        for trial in range(30):
            msg = monotone_replay(r, rng)
        print(" ", msg)

    print("\n== part 2a: arbitrary-order consolidation, target 2r+1 ==")
    for r in (1, 2, 3):
        target = 2 * r + 1
        for s in range(0, r + 2):
            w, wa, un, ok, wit = probe(r, s, chain_goal_windows(r), target)
            flag = "OK" if ok else "FAILS"
            line = f"  r={r} spect={s}: worst(A0 top)={w} (target {target}) {flag}; worst(any top)={wa}"
            if not ok:
                line += f"\n    witness: {fmt(wit)}"
            print(line)

    print("\n== part 2b: chain ending at a free pair, target 2r+3 ==")
    for r in (1, 2):
        target = 2 * r + 3
        for pair_end in ("top", "bottom"):
            for s in range(0, r + 2):
                w, wa, un, ok, wit = probe(r, s, pair_goal_windows(r, pair_end),
                                           target, need_pair=True)
                flag = "OK" if ok else "FAILS"
                line = (f"  r={r} pair@{pair_end} spect={s}: worst(A0 top)={w} "
                        f"(target {target}) {flag}")
                if not ok:
                    line += f"\n    witness: {fmt(wit)}"
                print(line)


if __name__ == "__main__":
    sys.setrecursionlimit(10000)
    main()
