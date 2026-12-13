"""Split-recount probe: go/kill gate for the block-splitting fallback of the
3/2 batching route.

The strip-model checker (check_three_halves_batching.py, part 2b) shows a bad
chain ending at a free pair needs up to 2r+4 (<= 2 spectators) or 2r+5
(3 spectators) prefix flips when blocks are atomic. The 3/2 route budgets
2r+3, or 2r+4 with one unit of debt covered by the potential drop. This probe
asks whether PANCAKE-LEVEL play, i.e. allowing prefix flips that cut inside
A-blocks, recovers that budget on the checker's part-2b witnesses.

Model: stacks of distinct integers, any prefix flip of length >= 2 legal.
Realization of a strip witness (top-to-bottom token list):
  - each A-block = m consecutive integers (m = 2 default; m = 3 variant for
    selected witnesses), A_i+ ascending top-to-bottom, A_i- descending;
  - values are assigned so that the strip goal windows map exactly onto
    "all chain+pair values form one contiguous consecutive run": for
    pair@top (pair extends at the A_r end) q = 0, p = 1, A_r = 2..m+1, ...,
    A_0 = m*r+2..m(r+1)+1; for pair@bottom (A_0 end) A_r = 0..m-1, ...,
    A_0 = m*r..m(r+1)-1, q = m(r+1), p = m(r+1)+1. Either way the target
    values are exactly 0..m(r+1)+1.
  - spectators = far-apart singletons 100, 150, 200 (no value adjacency with
    anything, so they can never join a run and are always "free").
Goal set: the target values occupy contiguous stack positions and read as a
monotone consecutive run (either orientation); spectators anywhere. Over
distinct integers a maximal |diff|=1 run is automatically monotone, and the
run forces the full value order, so this goal set is exactly the image of the
checker's two goal windows: no goal state is missed and none is added.

Exactness of the pancake optimum. Strip moves embed into pancake moves (a
strip flip of j tokens is a pancake flip at the corresponding boundary, and a
sign flip of the top block alone is a pancake flip of length m >= 2), so the
no-split strip distance U is an upper bound on the pancake distance L. We
compute L exactly with a two-sided search:
  1. one COMPLETE backward BFS ball of radius RB around the goal set, shared
     by every witness with the same (n, n_targets);
  2. a complete level-by-level forward BFS from the witness, recording every
     meet with the ball.
Every meet value d_f(v) + ball(v) is the length of a real path, so best >= L.
Conversely, on an optimal path the node v at position max(0, L-RB) has
d_goal(v) <= RB (so v is in the ball, with exact distance) and
d_f(v) <= L-RB; once the forward search completes depth L-RB the meet at v
yields exactly L, so best == L as soon as best <= depth + RB or
depth >= U - RB. Both stopping rules are checked; for n <= 8 the result is
additionally re-verified by a plain full-space forward BFS.

Potential recount. Along one optimal flip sequence we track the signed-strip
run proxy ``nu_runs = (3/2) S + 2 B``, with S = number of pancakes not
stack-adjacent to a value neighbour (|diff| = 1) and B = number of maximal
|diff|=1 runs of length >= 2. This is not Hunter's paired cyclic potential;
see ``notebook/hunter-potential-correction.md``. ``nu_runs`` is a state
function, and every goal state of a witness has the same
nu_end = 1.5 * n_spect + 2 (one merged run, spectators free), so
nu_drop = nu_start - nu_end is path- and endpoint-independent. The route's
accounting closes at a boundary iff flips <= nu_drop + 1.

Witness set: for every failing (r, pair_end, spect) combo of part 2b we take
ALL A0-top states at the worst distance (the checker prints one of them; the
printed ones are cross-checked against the exact strings the checker emits
under PYTHONHASHSEED=0, and their strip distances are re-verified by an
independent forward BFS in the strip model).

Run:    PYTHONHASHSEED=0 python3 src/split_recount_probe.py
Output: data/split_recount_probe.tsv (witness, no_split_dist, split_dist,
        nu_drop, verdict, plus identifying columns) and a stdout report.
Deterministic under PYTHONHASHSEED=0 (enforced).
"""

import os
import sys
from collections import deque
from itertools import permutations

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from check_three_halves_batching import (  # noqa: E402
    pair_goal_windows, has_window, signed_variants, bfs_distances,
    neighbors as strip_neighbors, fmt)

SPECT_VALUES = (100, 150, 200)      # byte-sized, pairwise far, far from chain
RB = 4                              # backward ball radius

# The exact part-2b FAILS lines the checker prints under PYTHONHASHSEED=0.
EXPECTED_PRINTED = {
    (1, "top", 1): (6, "A0+ A1+ p s q"),
    (1, "top", 2): (6, "A0- s q s A1+ p"),
    (1, "bottom", 1): (6, "A0+ p A1+ s q"),
    (1, "bottom", 2): (6, "A0+ s A1- p s q"),
    (2, "top", 1): (8, "A0+ A1+ q A2- s p"),
    (2, "top", 2): (8, "A0+ q A2- s A1+ s p"),
    (2, "top", 3): (9, "A0- s A1+ A2+ s q s p"),
    (2, "bottom", 1): (8, "A0+ p A1+ A2+ s q"),
    (2, "bottom", 2): (8, "A0+ s q s A1+ p A2+"),
    (2, "bottom", 3): (9, "A0+ s p s A1+ A2+ s q"),
}

# Size-3 variant runs (fmt strings); includes the two 2r+5 headline witnesses.
SIZE3_WITNESSES = {
    "A0+ A1+ p s q",              # r=1 pair@top spect=1
    "A0- s A1+ A2+ s q s p",      # r=2 pair@top spect=3, 9 flips
    "A0+ s p s A1+ A2+ s q",      # r=2 pair@bottom spect=3, 9 flips (headline)
}


def require_hashseed():
    if os.environ.get("PYTHONHASHSEED") != "0":
        sys.exit("run as: PYTHONHASHSEED=0 python3 src/split_recount_probe.py "
                 "(witness selection must match the checker's set iteration)")


# ------------------------------------------------------------ strip side

def strip_space(r, n_spect, pair_end):
    """Same construction/insertion order as the checker's probe()."""
    tokens = [("A", i, +1) for i in range(r + 1)]
    tokens += [("P", 0), ("P", 1)]
    tokens += [("S",)] * n_spect
    base = set()
    for perm in permutations(tokens):
        base.add(tuple(perm))
    space = set()
    for st in base:
        for sv in signed_variants(st, r):
            space.add(sv)
    windows = pair_goal_windows(r, pair_end)
    goals = [s for s in space if has_window(s, windows)]
    return space, goals, windows


def collect_witnesses():
    """Per failing part-2b combo: the checker-printed witness plus every
    A0-top state at the worst distance."""
    combos = []
    for r in (1, 2):
        for pair_end in ("top", "bottom"):
            for s in range(0, r + 2):
                space, goals, windows = strip_space(r, s, pair_end)
                dist = bfs_distances(space, goals)
                worst, printed = 0, None
                for st in space:                    # checker's iteration
                    d = dist.get(st)
                    if d is None or st[0][:2] != ("A", 0):
                        continue
                    if d > worst:
                        worst, printed = d, st
                if worst <= 2 * r + 3:
                    continue
                exp = EXPECTED_PRINTED[(r, pair_end, s)]
                assert (worst, fmt(printed)) == exp, (
                    f"witness drift vs checker at r={r} pair@{pair_end} "
                    f"spect={s}: got ({worst}, {fmt(printed)}), want {exp}")
                argmax = sorted(st for st in space
                                if st[0][:2] == ("A", 0)
                                and dist.get(st) == worst)
                combos.append(dict(r=r, pair_end=pair_end, spect=s,
                                   worst=worst, printed=printed,
                                   argmax=argmax, windows=windows))
    return combos


def strip_forward_dist(state, windows):
    """Independent forward BFS in the strip model (validation only)."""
    if has_window(state, windows):
        return 0
    seen = {state}
    frontier = [state]
    d = 0
    while frontier:
        d += 1
        nxt = []
        for s in frontier:
            for t in strip_neighbors(s):
                if t in seen:
                    continue
                seen.add(t)
                if has_window(t, windows):
                    return d
                nxt.append(t)
        frontier = nxt
    raise AssertionError("strip goal unreachable")


# ---------------------------------------------------------- pancake side

def realize(state, r, pair_end, m):
    """Concrete stack (bytes, index 0 = top) for a strip witness."""
    t = m * (r + 1)
    if pair_end == "top":
        q_val, p_val = 0, 1
        lo = {i: 2 + (r - i) * m for i in range(r + 1)}
    else:
        lo = {i: (r - i) * m for i in range(r + 1)}
        q_val, p_val = t, t + 1
    stack, si = [], 0
    for tok in state:
        if tok[0] == "A":
            vals = list(range(lo[tok[1]], lo[tok[1]] + m))
            stack += vals if tok[2] > 0 else vals[::-1]
        elif tok == ("P", 0):
            stack.append(p_val)
        elif tok == ("P", 1):
            stack.append(q_val)
        else:
            stack.append(SPECT_VALUES[si])
            si += 1
    n_targets = t + 2                      # target values are 0..t+1
    assert sorted(v for v in stack if v < 100) == list(range(n_targets))
    return bytes(stack), n_targets


def goal_states(n, n_targets):
    """All stacks where 0..n_targets-1 sit contiguously as a monotone run."""
    run_up = list(range(n_targets))
    spect = list(SPECT_VALUES[:n - n_targets])
    outs = []
    for startpos in range(n - n_targets + 1):
        for run in (run_up, run_up[::-1]):
            for perm in permutations(spect):
                rest = list(perm)
                outs.append(bytes(rest[:startpos] + run + rest[startpos:]))
    return outs


def backward_ball(goals, radius):
    """Complete BFS ball around the goal set.
    Maps state -> (dist_to_goal, flip_len that moves one step toward goal)."""
    ball = {g: (0, 0) for g in goals}
    frontier = list(goals)
    for d in range(1, radius + 1):
        nxt = []
        for s in frontier:
            n = len(s)
            for k in range(2, n + 1):
                t = s[:k][::-1] + s[k:]
                if t not in ball:
                    ball[t] = (d, k)
                    nxt.append(t)
        frontier = nxt
        if not frontier:
            break
    return ball


def walk_to_goal(s, ball):
    path = [s]
    d, k = ball[s]
    while d > 0:
        s = s[:k][::-1] + s[k:]
        path.append(s)
        d, k = ball[s]
    return path


def pancake_optimum(start, ball, upper):
    """Exact distance from start to the goal set, plus one optimal path.
    Requires: ball complete to radius RB, true distance <= upper."""
    if start in ball:
        return ball[start][0], walk_to_goal(start, ball)
    seen = {start: (0, 0)}
    frontier = [start]
    best, meet = None, None
    d = 0
    while True:
        d += 1
        nxt = []
        for s in frontier:
            n = len(s)
            for k in range(2, n + 1):
                t = s[:k][::-1] + s[k:]
                if t in seen:
                    continue
                seen[t] = (d, k)
                b = ball.get(t)
                if b is not None and (best is None or d + b[0] < best):
                    best, meet = d + b[0], t
                nxt.append(t)
        frontier = nxt
        if best is not None and best <= d + RB:
            break                       # provably optimal (see module doc)
        if d >= upper - RB:
            break                       # L <= upper forces a meet by here
        assert frontier, "forward frontier died before the guarantee depth"
    assert best is not None, "no meet by the guaranteed depth; bound violated"
    fwd = []
    s = meet
    while s != start:
        _, k = seen[s]
        fwd.append(s)
        s = s[:k][::-1] + s[k:]
    fwd.append(start)
    fwd.reverse()
    path = fwd + walk_to_goal(meet, ball)[1:]
    assert len(path) - 1 == best
    return best, path


def full_bfs_dist(start, goalset):
    """Plain full forward BFS (small n only; independent validation)."""
    if start in goalset:
        return 0
    seen = {start}
    frontier = [start]
    d = 0
    while frontier:
        d += 1
        nxt = []
        for s in frontier:
            n = len(s)
            for k in range(2, n + 1):
                t = s[:k][::-1] + s[k:]
                if t in seen:
                    continue
                seen.add(t)
                if t in goalset:
                    return d
                nxt.append(t)
        frontier = nxt
    raise AssertionError("pancake goal unreachable")


# ------------------------------------------------------------- potential

def nu_terms(stack):
    n = len(stack)
    S = 0
    for i, v in enumerate(stack):
        adj = (i > 0 and abs(stack[i - 1] - v) == 1) or \
              (i + 1 < n and abs(stack[i + 1] - v) == 1)
        if not adj:
            S += 1
    B = 0
    i = 0
    while i + 1 < n:
        if abs(stack[i + 1] - stack[i]) == 1:
            j = i + 1
            while j + 1 < n and abs(stack[j + 1] - stack[j]) == 1:
                j += 1
            B += 1
            i = j
        else:
            i += 1
    return S, B


def nu_value(stack):
    S, B = nu_terms(stack)
    return 1.5 * S + 2 * B


def flip_len_between(a, b):
    for k in range(2, len(a) + 1):
        if a[:k][::-1] + a[k:] == b:
            return k
    raise AssertionError("consecutive path states differ by no legal flip")


def replay(path):
    """Per-step (flip_len, cuts_run, state, S, B, nu). First row has flip 0."""
    rows = []
    for idx, st in enumerate(path):
        if idx == 0:
            k, cuts = 0, False
        else:
            prev = path[idx - 1]
            k = flip_len_between(prev, st)
            cuts = k < len(prev) and abs(prev[k - 1] - prev[k]) == 1
        S, B = nu_terms(st)
        rows.append((k, cuts, st, S, B, 1.5 * S + 2 * B))
    return rows


def verdict_of(r, split, nu_drop):
    covered = split <= nu_drop + 1
    if split <= 2 * r + 3:
        return "RECOVERS_2R+3"
    tag = "COVERED" if covered else "UNCOVERED"
    if split == 2 * r + 4:
        return f"AT_2R+4_{tag}"
    return f"AT_2R+{split - 2 * r}_{tag}"


# ------------------------------------------------------------------ main

def main():
    require_hashseed()
    root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    combos = collect_witnesses()
    print(f"collected {len(combos)} failing part-2b combos, "
          f"{sum(len(c['argmax']) for c in combos)} worst-distance witnesses")

    # Validate the printed witnesses' strip distances independently.
    for c in combos:
        d = strip_forward_dist(c["printed"], c["windows"])
        assert d == c["worst"], (c, d)
    print("printed witnesses match the checker output; strip distances "
          "re-verified by forward BFS\n")

    # Build the worklist: every argmax witness at m=2, selected ones at m=3.
    work = []
    for c in combos:
        for st in c["argmax"]:
            is_printed = (st == c["printed"])
            work.append(dict(combo=c, state=st, m=2, printed=is_printed))
            if fmt(st) in SIZE3_WITNESSES:
                work.append(dict(combo=c, state=st, m=3, printed=is_printed))

    for w in work:
        c = w["combo"]
        start, n_targets = realize(w["state"], c["r"], c["pair_end"], w["m"])
        w["start"], w["nt"], w["n"] = start, n_targets, len(start)

    # Group by (n, n_targets): shared goal set and backward ball.
    classes = sorted({(w["n"], w["nt"]) for w in work})
    results = []
    for n, nt in classes:
        goals = goal_states(n, nt)
        goalset = set(goals)
        ball = backward_ball(goals, RB)
        batch = [w for w in work if (w["n"], w["nt"]) == (n, nt)]
        print(f"class n={n} targets={nt}: {len(goals)} goals, "
              f"ball(radius {RB}) = {len(ball)} states, "
              f"{len(batch)} witnesses")
        for w in batch:
            c = w["combo"]
            upper = c["worst"]
            split, path = pancake_optimum(w["start"], ball, upper)
            assert split <= upper
            assert path[0] == w["start"] and path[-1] in goalset
            for a, b in zip(path, path[1:]):
                flip_len_between(a, b)          # legality of every step
            if n <= 8:                          # independent re-verification
                assert full_bfs_dist(w["start"], goalset) == split
            rows = replay(path)
            nu_start, nu_end = rows[0][5], rows[-1][5]
            assert nu_end == 1.5 * (n - nt) + 2
            drop = nu_start - nu_end
            drops = [rows[i - 1][5] - rows[i][5] for i in range(1, len(rows))]
            assert abs(sum(drops) - drop) < 1e-9
            w.update(split=split, path=path, rows=rows,
                     nu_start=nu_start, nu_end=nu_end, drop=drop,
                     verdict=verdict_of(c["r"], split, drop))
            results.append(w)
        del ball, goalset, goals

    # ---------------------------------------------------------- reporting
    def describe(w):
        c = w["combo"]
        return (f"r={c['r']} pair@{c['pair_end']} spect={c['spect']} "
                f"m={w['m']}  [{fmt(w['state'])}]")

    print("\n== detail: checker-printed witnesses (and size-3 variants) ==")
    for w in results:
        if not (w["printed"] or w["m"] == 3):
            continue
        c = w["combo"]
        print(f"\n{describe(w)}")
        print(f"  no_split={c['worst']}  split={w['split']}  "
              f"nu_drop={w['drop']:.1f}  budget(nu_drop+1)={w['drop'] + 1:.1f}"
              f"  2r+3={2 * c['r'] + 3}  -> {w['verdict']}")
        for k, cuts, st, S, B, v in w["rows"]:
            head = "start   " if k == 0 else f"flip {k:2d}{'*' if cuts else ' '}"
            print(f"    {head} {' '.join(f'{x:3d}' for x in st)}   "
                  f"nu={v:5.1f} (S={S}, B={B})")
        print("    (* = the flip boundary cuts a |diff|=1 run: "
              "a genuine block split)")

    print("\n== summary over ALL worst-distance witnesses ==")
    print("combo                          witnesses  no_split  split(min..max)"
          "  verdicts")
    for c in combos:
        ws = [w for w in results if w["combo"] is c and w["m"] == 2]
        splits = sorted(w["split"] for w in ws)
        vs = {}
        for w in ws:
            vs[w["verdict"]] = vs.get(w["verdict"], 0) + 1
        vstr = ", ".join(f"{k}:{v}" for k, v in sorted(vs.items()))
        print(f"r={c['r']} pair@{c['pair_end']:6s} spect={c['spect']}   "
              f"{len(ws):4d}       {c['worst']}        "
              f"{splits[0]}..{splits[-1]}       {vstr}")

    # ------------------------------------------------------------- TSV
    out = os.path.join(root, "data", "split_recount_probe.tsv")
    results.sort(key=lambda w: (w["combo"]["r"], w["combo"]["pair_end"],
                                w["combo"]["spect"], w["m"], fmt(w["state"])))
    with open(out, "w") as f:
        f.write("witness\tr\tpair_end\tspect\tblock_size\tprinted\t"
                "no_split_dist\tsplit_dist\tnu_drop\tverdict\n")
        for w in results:
            c = w["combo"]
            f.write(f"{fmt(w['state'])}\t{c['r']}\t{c['pair_end']}\t"
                    f"{c['spect']}\t{w['m']}\t{'yes' if w['printed'] else 'no'}"
                    f"\t{c['worst']}\t{w['split']}\t{w['drop']:.1f}\t"
                    f"{w['verdict']}\n")
    print(f"\nwrote {out} ({len(results)} rows)")

    # ------------------------------------------------------ final verdict
    m2 = [w for w in results if w["m"] == 2]
    n_recover = sum(w["verdict"] == "RECOVERS_2R+3" for w in m2)
    n_cov4 = sum(w["verdict"] == "AT_2R+4_COVERED" for w in m2)
    bad = [w for w in m2 if w["verdict"] not in
           ("RECOVERS_2R+3", "AT_2R+4_COVERED")]
    improved = sum(w["split"] < w["combo"]["worst"] for w in m2)
    print(f"\nsize-2 rows: {len(m2)}; splits strictly improved the distance "
          f"on {improved}; RECOVERS_2R+3 on {n_recover}; "
          f"AT_2R+4_COVERED on {n_cov4}; worse on {len(bad)}")
    if not bad:
        print("VERDICT: GO - with block splits allowed, every worst-case "
              "witness closes at <= 2r+4 with flips <= nu_drop + 1 "
              "(and the ones listed RECOVERS_2R+3 close at 2r+3 outright).")
    else:
        print("VERDICT: KILL for these witnesses - block splits do NOT "
              "recover the budget on:")
        for w in bad:
            print(f"  {describe(w)}  split={w['split']} "
                  f"nu_drop={w['drop']:.1f}")
    m3 = [w for w in results if w["m"] == 3]
    if m3:
        print(f"size-3 variants: {len(m3)} run")
        for w3 in m3:
            w2 = next(w for w in m2 if w["state"] == w3["state"]
                      and w["combo"] is w3["combo"])
            same = (w2["split"] == w3["split"] and w2["drop"] == w3["drop"])
            note = ("matches size-2" if same else
                    f"DIFFERS from size-2 (m=2 split={w2['split']}, "
                    f"m=3 split={w3['split']}): split gains are size-"
                    f"dependent, so m=2 'recovers' rows are not size-robust")
            print(f"  {describe(w3)}  split={w3['split']} "
                  f"nu_drop={w3['drop']:.1f}  -> {note}")


if __name__ == "__main__":
    main()
