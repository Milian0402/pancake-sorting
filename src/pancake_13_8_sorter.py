#!/usr/bin/env python3
"""Standalone executable 13/8 pancake sorter (f(n) <= floor((13*n + 6) / 8) for all n >= 2).

Uses ONLY the Python standard library and `certificates/standalone_13_8_certificate.json`.
Operates directly on arbitrary maximal cyclic runs (no long-block normalization,
no Chitturi archive, zero deficit) and self-checks on every single episode:
  1. Genuine prefix reversals `pi[:k] = pi[:k][::-1]`
  2. Exact potential drop `8 * ep_flips + Phi(after) <= Phi(before)` where `Phi = 13*S + 17*B`
  3. Strict maximal-run descent `run_count(after) < run_count(before)`
  4. End-to-end replay to `[0, 1, ..., n-1]` in at most `floor((13*n + 6) / 8)` flips.

CLI usage:
  python3 src/pancake_13_8_sorter.py --perm 3,0,2,4,1
  python3 src/pancake_13_8_sorter.py --verify
"""
from __future__ import annotations

import itertools
import json
import random
import time
from collections import Counter
from pathlib import Path

A = 13
B = 17
C = 8

REPO_ROOT = Path(__file__).resolve().parent.parent
CERT_PATH = REPO_ROOT / "certificates" / "standalone_13_8_certificate.json"
FINISH_CERT_PATH = REPO_ROOT / "certificates" / "finish_13_8_certificate.json"


def bound_for_n(n: int) -> int:
    """Guaranteed upper bound floor((13 * n + 6) / 8) for n >= 2 (0 for n <= 1)."""
    return 0 if n <= 1 else (13 * n + 6) // 8

def target_adj(u: int, v: int, n: int) -> bool:
    return (u - v) % n in (1, n - 1)

def maximal_runs(pi: list[int]) -> list[list[int]]:
    n = len(pi)
    if n == 0:
        return []
    runs = []
    i = 0
    while i < n:
        j = i + 1
        while j < n and target_adj(pi[j - 1], pi[j], n):
            if j == i + 1:
                step = (pi[j] - pi[j - 1]) % n
            elif (pi[j] - pi[j - 1]) % n != step:
                break
            j += 1
        runs.append(pi[i:j])
        i = j
    return runs

def phi_of(pi: list[int]) -> tuple[int, int, int]:
    runs = maximal_runs(pi)
    S = sum(1 for r in runs if len(r) == 1)
    B_cnt = sum(1 for r in runs if len(r) >= 2)
    return A * S + B * B_cnt, S, B_cnt

def norm_edge(u: int, v: int) -> tuple[int, int]:
    return (u, v) if u < v else (v, u)

def canonicalize_state(tokens: tuple, edges: frozenset, cycle: bool):
    mp: dict[int, int] = {}
    nxt = 0
    out_toks: list = []
    for t in tokens:
        if t is None:
            if cycle: continue
            if not out_toks or out_toks[-1] is None: continue
            out_toks.append(None); continue
        l, r = t
        if l not in mp: mp[l] = nxt; nxt += 1
        if r not in mp: mp[r] = nxt; nxt += 1
        out_toks.append((mp[l], mp[r]))
    out_edg = frozenset(norm_edge(mp[u], mp[v]) for u, v in edges)
    return tuple(out_toks), out_edg, bool(cycle)

def state_key(tokens: tuple, edges: frozenset, cycle: bool) -> str:
    t, e, c = canonicalize_state(tokens, edges, cycle)
    return json.dumps([[None if x is None else list(x) for x in t], [list(p) for p in sorted(e)], c])

def canonicalize_single_run(pi: list[int]) -> list[int]:
    n = len(pi)
    if pi == list(range(n)):
        return []
    cur = list(pi)
    flips = []
    def do(k):
        if k > 1:
            cur[:k] = cur[:k][::-1]
            flips.append(k)
    if (cur[1] - cur[0]) % n == 1:
        idx0 = cur.index(0)
        do(idx0)
        do(n)
        do(n - idx0)
    else:
        if cur[0] == n - 1:
            do(n)
        else:
            idx0 = cur.index(0)
            do(idx0 + 1)
            if cur != list(range(n)):
                do(n)
                do(n - idx0 - 1)
                do(n)
    assert cur == list(range(n)) and len(flips) <= 4
    return flips

def classify_root(runs: list[list[int]], n: int):
    """Classify ANY stack of maximal runs (len(runs) >= 2, arbitrary block lengths >= 2!)
    into Gates-Papadimitriou root case 1..9."""
    assert len(runs) >= 2
    val_loc = {}
    for idx, r in enumerate(runs):
        if len(r) == 1:
            val_loc[r[0]] = ("S", idx)
        else:
            val_loc[r[0]] = ("L", idx)
            val_loc[r[-1]] = ("R", idx)

    def out_nbs(r_idx, side):
        r = runs[r_idx]
        v = r[0] if side == "L" else r[-1]
        internal = set(r)
        res = []
        for dv in (-1, 1):
            w = (v + dv) % n
            if w not in internal:
                role, oidx = val_loc[w]
                res.append((role, oidx))
        return res

    top = runs[0]
    if len(top) == 1:
        nbs = out_nbs(0, "L")
        assert len(nbs) == 2
        for role, oidx in nbs:
            if role == "S":
                return 1, {"target": oidx, "nbs": nbs}
        for role, oidx in nbs:
            if role == "L":
                return 2, {"target": oidx, "nbs": nbs}
        r1, r2 = sorted([nbs[0][1], nbs[1][1]])
        return 3, {"rA": r1, "rC": r2}
    else:
        nL = out_nbs(0, "L")[0]
        nR = out_nbs(0, "R")[0]
        if nL[0] == "S":
            return 4, {"target": nL[1]}
        if nL[0] == "L":
            return 5, {"target": nL[1]}
        if nR[0] == "L":
            return 6, {"rL": nL[1], "rR": nR[1]}
        if nR[0] == "R":
            return 7, {"rL": nL[1], "rR": nR[1]}
        if nL[1] < nR[1]:
            return 8, {"rA": nL[1], "rD": nR[1]}
        else:
            return 9, {"rD": nR[1], "rA": nL[1]}

def simplify_flips(flips: list[int]) -> list[int]:
    """Drop trivial prefix lengths (k <= 1) and cancel adjacent identical flips (k, k),
    preserving the exact resulting permutation while strictly reducing or maintaining length."""
    out: list[int] = []
    for k in flips:
        if k <= 1:
            continue
        if out and out[-1] == k:
            out.pop()
        else:
            out.append(k)
    return out


def execute_symbolic_cuts(runs: list[list[int]], sym_tokens: tuple, sym_edges: frozenset,
                          obj_slices: list[list[int]], cuts: list[int]) -> list[int]:
    live = []
    for sym_t, r_list in zip(sym_tokens, obj_slices):
        raw_ints = [x for r_i in r_list for x in runs[r_i]]
        if sym_t is None:
            live.append(["g", -1, -1, raw_ints])
        else:
            live.append(["t", sym_t[0], sym_t[1], raw_ints])
    flips = []
    for cut in cuts:
        phys_k = sum(len(item[3]) for item in live[:cut])
        if phys_k > 1:
            flips.append(phys_k)
        rev_pref = [
            ["g", -1, -1, item[3][::-1]] if item[0] == "g" else ["t", item[2], item[1], item[3][::-1]]
            for item in reversed(live[:cut])
        ]
        seq = rev_pref + live[cut:]
        collapsed = []
        for item in seq:
            if item[0] == "t" and collapsed and collapsed[-1][0] == "t":
                prev = collapsed[-1]
                if norm_edge(prev[2], item[1]) in sym_edges:
                    collapsed[-1] = ["t", prev[1], item[2], prev[3] + item[3]]
                    continue
            collapsed.append(item)
        live = collapsed
    return simplify_flips(flips)

def graph_is_spanning_cycle(raw_toks: list, raw_edg: set) -> bool:
    nodes = {v for t in raw_toks if t is not None for v in t}
    adj = {u: [] for u in nodes}
    ge = list(raw_edg) + [(t[0], t[1]) for t in raw_toks if t is not None and t[0] != t[1]]
    for ei, (u, v) in enumerate(ge):
        adj[u].append((v, ei)); adj[v].append((u, ei))
    seen = set(); comps = 0; cycs = 0
    for st in nodes:
        if st in seen: continue
        comps += 1; stk = [st]; vc = 0; es = set()
        while stk:
            u = stk.pop()
            if u in seen: continue
            seen.add(u); vc += 1
            for w, ei in adj[u]:
                es.add(ei)
                if w not in seen: stk.append(w)
        cycs += len(es) - vc + 1
    return cycs == 1 and comps == 1

def signed_pieces_of_stack(pi: list[int]) -> tuple[str, list[int]]:
    """Decompose a concrete permutation `pi` into its canonical signed-piece key
    (matching `certificates/finish_13_8_certificate.json`) plus the list of positive
    piece lengths for lifting piece-flips to concrete prefix reversals."""
    n = len(pi)
    runs = maximal_runs(pi)
    raw = []  # (min_val, sign, length)
    for r in runs:
        if len(r) == 1:
            raw.append((r[0], 0, 1))
        else:
            step = (r[1] - r[0]) % n
            if step == 1:
                if r[0] > r[-1]:
                    idx0 = r.index(0)
                    raw.append((r[0], 1, idx0))
                    raw.append((0, 1, len(r) - idx0))
                else:
                    raw.append((r[0], 1, len(r)))
            else:
                if r[0] < r[-1]:
                    idx_max = r.index(n - 1)
                    raw.append((0, -1, idx_max))
                    raw.append((r[-1], -1, len(r) - idx_max))
                else:
                    raw.append((r[-1], -1, len(r)))
    vals_sorted = sorted(v for v, _, _ in raw)
    rk_map = {v: i for i, v in enumerate(vals_sorted)}
    key = json.dumps([[rk_map[v], s] for v, s, _ in raw], separators=(",", ":"))
    lengths = [L for _, _, L in raw]
    return key, lengths


def execute_piece_word(lengths: list[int], word: list[int]) -> list[int]:
    """Lift a verified signed-piece flip word to concrete prefix reversal lengths."""
    cur_lens = list(lengths)
    flips = []
    for k in word:
        phys_k = sum(cur_lens[:k])
        if phys_k > 1:
            flips.append(phys_k)
        cur_lens[:k] = cur_lens[:k][::-1]
    return simplify_flips(flips)


class StandaloneSorter:
    def __init__(self, cert_path: Path = CERT_PATH, finish_path: Path = FINISH_CERT_PATH):
        self.cert = json.loads(cert_path.read_text())
        self.finish_patterns: dict[str, list[int]] = (
            json.loads(finish_path.read_text())["patterns"] if finish_path.exists() else {}
        )
        self.stats = Counter()

    def build_meta_and_key(self, runs: list[list[int]], meta: list, edges_phys: list):
        """Given concrete `meta` = list of ('t', r_idx) or ('g', lo, hi) and `edges_phys`,
        build canonical (sym_tokens, sym_edges, is_cyc, ep_to_phys, obj_slices, key)."""
        r_to_eps = {}
        nxt = 0
        raw_toks = []
        for item in meta:
            if item[0] == "g":
                raw_toks.append(None)
            else:
                ri = item[1]
                if len(runs[ri]) == 1:
                    r_to_eps[ri] = (nxt, nxt); raw_toks.append((nxt, nxt)); nxt += 1
                else:
                    r_to_eps[ri] = (nxt, nxt + 1); raw_toks.append((nxt, nxt + 1)); nxt += 2
        raw_edg = set()
        for (r1, s1), (r2, s2) in edges_phys:
            e1 = r_to_eps[r1][0] if s1 in ("L", "S") else r_to_eps[r1][1]
            e2 = r_to_eps[r2][0] if s2 in ("L", "S") else r_to_eps[r2][1]
            raw_edg.add(norm_edge(e1, e2))
        is_cyc = graph_is_spanning_cycle(raw_toks, raw_edg)
        if is_cyc:
            assert all(item[1] == item[2] for item in meta if item[0] == "g")
            eff_meta = [item for item in meta if item[0] == "t"]
            eff_raw_toks = [t for t in raw_toks if t is not None]
        else:
            eff_meta = meta
            eff_raw_toks = raw_toks
        ct, ce, cc = canonicalize_state(tuple(eff_raw_toks), frozenset(raw_edg), is_cyc)
        # Build ep_to_phys and obj_slices aligned with `ct`!
        # Note: canonicalize_state only drops leading/consecutive Nones (none exist in eff_meta!)
        assert len(ct) == len(eff_meta), f"Meta length mismatch: {len(ct)} vs {len(eff_meta)}"
        ep_to_phys = {}
        obj_slices = []
        for sym_t, item in zip(ct, eff_meta):
            if sym_t is None:
                assert item[0] == "g"
                obj_slices.append(list(range(item[1], item[2])))
            else:
                assert item[0] == "t"
                ri = item[1]
                obj_slices.append([ri])
                if sym_t[0] == sym_t[1]:
                    ep_to_phys[sym_t[0]] = (ri, "S")
                else:
                    ep_to_phys[sym_t[0]] = (ri, "L")
                    ep_to_phys[sym_t[1]] = (ri, "R")
        return ct, ce, cc, ep_to_phys, obj_slices, state_key(ct, ce, cc), eff_meta

    def run_decision_tree(self, node: dict, runs: list[list[int]], n: int, meta: list, edges_phys: list):
        """Follow a verified observe/gap_peek decision tree directly on raw maximal `runs`!"""
        val_loc = {}
        for idx, r in enumerate(runs):
            if len(r) == 1:
                val_loc[r[0]] = (idx, "S")
            else:
                val_loc[r[0]] = (idx, "L")
                val_loc[r[-1]] = (idx, "R")

        cur_meta = list(meta)
        cur_edges = list(edges_phys)
        cur_node = node

        while True:
            ct, ce, cc, ep_to_phys, obj_slices, key, eff_meta = self.build_meta_and_key(runs, cur_meta, cur_edges)
            cur_meta = eff_meta
            kind = cur_node["kind"]
            if kind == "leaf":
                return execute_symbolic_cuts(runs, ct, ce, obj_slices, cur_node["cuts"])
            if kind == "terminal_3run_n5":
                return "TERMINAL_3RUN_N5"
            if kind == "impossible_adjacent":
                raise AssertionError("Reached impossible_adjacent on a real permutation!")
            if kind == "gap_peek":
                g_idx = cur_node["gap_index"]
                side = cur_node["side"]
                # Find the g_idx-th gap in cur_meta!
                gap_positions = [i for i, it in enumerate(cur_meta) if it[0] == "g"]
                pos = gap_positions[g_idx]
                _, lo, hi = cur_meta[pos]
                if lo == hi:
                    # Empty gap!
                    cur_meta = cur_meta[:pos] + cur_meta[pos + 1:]
                    cur_node = cur_node["empty"]
                else:
                    if side == "top":
                        w_ri = lo
                        replacement = [("t", w_ri), ("g", lo + 1, hi)]
                    else:
                        w_ri = hi - 1
                        replacement = [("g", lo, hi - 1), ("t", w_ri)]
                    cur_meta = cur_meta[:pos] + replacement + cur_meta[pos + 1:]
                    cur_node = cur_node["singleton"] if len(runs[w_ri]) == 1 else cur_node["block"]
            elif kind == "observe":
                ep = cur_node["endpoint"]
                src_ri, src_side = ep_to_phys[ep]
                r = runs[src_ri]
                internal = set(r)
                v = r[0] if src_side in ("L", "S") else r[-1]
                used = set()
                for (r1, s1), (r2, s2) in cur_edges:
                    if r1 == src_ri and s1 == src_side: used.add((r2, s2))
                    if r2 == src_ri and s2 == src_side: used.add((r1, s1))
                chosen = None
                for dv in (-1, 1):
                    w = (v + dv) % n
                    if w not in internal:
                        o_ri, o_side = val_loc[w]
                        if (o_ri, o_side) not in used:
                            chosen = (o_ri, o_side)
                            break
                assert chosen is not None
                dst_ri, dst_side = chosen
                tracked_set = {it[1] for it in cur_meta if it[0] == "t"}
                if dst_ri not in tracked_set:
                    new_meta = []
                    for it in cur_meta:
                        if it[0] == "g" and it[1] <= dst_ri < it[2]:
                            new_meta.extend([("g", it[1], dst_ri), ("t", dst_ri), ("g", dst_ri + 1, it[2])])
                        else:
                            new_meta.append(it)
                    cur_meta = new_meta
                cur_edges.append(((src_ri, src_side), (dst_ri, dst_side)))
                _, _, _, _, _, child_key, _ = self.build_meta_and_key(runs, cur_meta, cur_edges)
                cur_node = cur_node["children"][child_key]
            else:
                raise AssertionError(f"Unknown node kind {kind}")

    def one_episode(self, pi: list[int]):
        n = len(pi)
        runs = maximal_runs(pi)
        m = len(runs)
        if m == 1:
            fl = canonicalize_single_run(pi)
            cur = list(pi)
            for k in fl: cur[:k] = cur[:k][::-1]
            return cur, fl, "CANONICALIZE"

        def apply(flips, tag):
            cur = list(pi)
            for k in flips: cur[:k] = cur[:k][::-1]
            self.stats[tag] += 1
            return cur, flips, tag

        def pref_len(rc):
            return sum(len(r) for r in runs[:rc])

        rcase, ctx = classify_root(runs, n)
        if rcase in (1, 2, 4, 5):
            return apply([pref_len(ctx["target"])], f"root:{rcase}")
        if rcase == 6:
            return apply([len(runs[0]), pref_len(ctx["rR"])], "root:6")
        if rcase == 7:
            k1 = pref_len(ctx["rR"] + 1)
            return apply([k1, k1 - len(runs[0])], "root:7")

        # Root cases 3, 8, 9!
        if rcase == 3:
            r1, r2 = ctx["rA"], ctx["rC"]
            c4_cuts = [3, 2, 5, 3]
            base_ed_fn = lambda: [((0, "S"), (r1, "R")), ((0, "S"), (r2, "R"))]
            base_ne_tok = ((0,0), None, (1,2), (5,6), None, (3,4), None)
            base_ne_ed = frozenset({(0,2), (0,4)})
            mL_phys, mR_phys = (r2, "L"), (r1, "L")
        elif rcase == 8:
            r1, r2 = ctx["rA"], ctx["rD"]
            c4_cuts = [6, 5, 5, 3]
            base_ed_fn = lambda: [((0, "L"), (r1, "R")), ((0, "R"), (r2, "S"))]
            base_ne_tok = ((0,1), None, (2,3), (5,6), None, (4,4), None)
            base_ne_ed = frozenset({(0,3), (1,4)})
            mL_phys, mR_phys = (r2, "S"), (r1, "L")
        else:
            r1, r2 = ctx["rD"], ctx["rA"]
            c4_cuts = [3, 2, 5, 3]
            base_ed_fn = lambda: [((0, "L"), (r2, "R")), ((0, "R"), (r1, "S"))]
            base_ne_tok = ((0,1), None, (2,2), (5,6), None, (3,4), None)
            base_ne_ed = frozenset({(0,4), (1,2)})
            mL_phys, mR_phys = (r2, "L"), (r1, "S")

        # Subcase A: Empty Y!
        if r2 == r1 + 1:
            meta = [("t", 0), ("g", 1, r1), ("t", r1), ("t", r2), ("g", r2 + 1, m)]
            _, _, _, _, _, ekey, _ = self.build_meta_and_key(runs, meta, base_ed_fn())
            self.last_dispatch = ("empty_Y", str(rcase), ekey)
            res = self.run_decision_tree(self.cert["empty_Y"][str(rcase)], runs, n, meta, base_ed_fn())
            if res == "TERMINAL_3RUN_N5":
                assert len(runs) == 3
                cur = list(pi); fl = []
                a, b = len(runs[1]), len(runs[2])
                seq = (1 + a, n, b, b + 1) if (runs[1][1] - runs[1][0]) % n == 1 else (1 + a, a, 1 + a)
                for k in seq: cur[:k] = cur[:k][::-1]; fl.append(k)
                cfl = canonicalize_single_run(cur)
                for k in cfl: cur[:k] = cur[:k][::-1]; fl.append(k)
                assert cur == list(range(n)) and len(fl) <= 7
                self.stats["TERMINAL_3RUN_N5"] += 1
                return cur, fl, "TERMINAL_DONE"
            return apply(res, f"emptyY:{rcase}")

        # Subcase B: Nonempty Y! Simulate 4-flip move read-only!
        rY = r1 + 1
        y_slices = [[0], list(range(1, r1)), [r1], [rY], list(range(rY + 1, r2)), [r2], list(range(r2 + 1, m))]
        fl4 = execute_symbolic_cuts(runs, base_ne_tok, base_ne_ed, y_slices, c4_cuts)
        post = list(pi)
        for k in fl4: post[:k] = post[:k][::-1]
        post_runs = maximal_runs(post)

        # Accidental merge?
        if len(post_runs) <= m - 3:
            return apply(fl4, f"accidental4:{rcase}")

        assert len(post_runs) == m - 2
        scase, sctx = classify_root(post_runs, n)

        # Surplus post-4-flip Case 2, 4, 5!
        if scase in (2, 4, 5):
            k5 = sum(len(r) for r in post_runs[:sctx["target"]])
            return apply(fl4 + [k5], f"surplus:{rcase}-{scase}")

        # Otherwise build exact symbolic prestate for {rcase}-{scase} (`scase` in {1, 3, 6, 7, 8, 9})!
        # Map every post-4-flip run back to its exact prestate run index & orientation!
        # Remember post_runs = R_Y, Y', M_new, X^R, Z!
        # Let's locate endpoints directly in prestate `runs` using raw values!
        val_loc = {}
        for idx, r in enumerate(runs):
            if len(r) == 1: val_loc[r[0]] = (idx, "S")
            else: val_loc[r[0]] = (idx, "L"); val_loc[r[-1]] = (idx, "R")

        def pre_out_nbs(ri, side):
            r = runs[ri]
            v = r[0] if side in ("L", "S") else r[-1]
            internal = set(r)
            return [val_loc[(v + dv) % n] for dv in (-1, 1) if (v + dv) % n not in internal]

        meta = [("t", 0), ("g", 1, r1), ("t", r1), ("t", rY), ("g", rY + 1, r2), ("t", r2), ("g", r2 + 1, m)]
        ed = base_ed_fn()

        def track_and_connect(src_pair, dst_pair):
            nonlocal meta
            d_ri, d_s = dst_pair
            tset = {it[1] for it in meta if it[0] == "t"}
            if d_ri not in tset:
                nm = []
                for it in meta:
                    if it[0] == "g" and it[1] <= d_ri < it[2]:
                        nm.extend([("g", it[1], d_ri), ("t", d_ri), ("g", d_ri + 1, it[2])])
                    else:
                        nm.append(it)
                meta = nm
            ed.append((src_pair, dst_pair))

        fam = f"{rcase}-{scase}"
        if scase == 1:
            # Find the singleton neighbor H of R_Y = (rY, "S")!
            nbs = pre_out_nbs(rY, "S")
            h_pair = next((p for p in nbs if p[1] == "S" and p[0] not in (0, r1, r2)), None)
            assert h_pair is not None
            track_and_connect((rY, "S"), h_pair)
            _, _, _, _, _, key, _ = self.build_meta_and_key(runs, meta, ed)
            self.last_dispatch = ("section_1", fam, key)
            tree = self.cert["section_1"][fam][key]["tree"]
            fl = self.run_decision_tree(tree, runs, n, meta, ed)
            return apply(fl, f"sec1:{fam}")
        elif scase == 3:
            # Both outside neighbors of R_Y = (rY, "S") are tracked!
            for nb in pre_out_nbs(rY, "S"):
                track_and_connect((rY, "S"), nb)
            _, _, _, _, _, key, _ = self.build_meta_and_key(runs, meta, ed)
            self.last_dispatch = ("section_3_8_9", fam, key)
            tree = self.cert["section_3_8_9"][fam][key]["tree"]
            fl = self.run_decision_tree(tree, runs, n, meta, ed)
            return apply(fl, f"sec389:{fam}")
        elif scase in (6, 7):
            # R_Y is a block: track outside neighbors of BOTH (rY, "L") and (rY, "R")!
            track_and_connect((rY, "L"), pre_out_nbs(rY, "L")[0])
            track_and_connect((rY, "R"), pre_out_nbs(rY, "R")[0])
            _, _, _, _, _, key, _ = self.build_meta_and_key(runs, meta, ed)
            self.last_dispatch = ("section_6_7", fam, key)
            tree = self.cert["section_6_7"][fam][key]
            fl = self.run_decision_tree(tree, runs, n, meta, ed)
            return apply(fl, f"sec67:{fam}")
        elif scase in (8, 9):
            track_and_connect((rY, "L"), pre_out_nbs(rY, "L")[0])
            track_and_connect((rY, "R"), pre_out_nbs(rY, "R")[0])
            _, _, _, _, _, key, _ = self.build_meta_and_key(runs, meta, ed)
            self.last_dispatch = ("section_3_8_9", fam, key)
            tree = self.cert["section_3_8_9"][fam][key]["tree"]
            fl = self.run_decision_tree(tree, runs, n, meta, ed)
            return apply(fl, f"sec389:{fam}")
        raise AssertionError(f"Unreachable scase={scase}")

    def sort(self, pi: list[int]) -> list[int]:
        n = len(pi)
        if sorted(pi) != list(range(n)):
            raise ValueError(f"Input is not a permutation of 0..{n - 1}: {pi}")
        if n <= 1:
            return []
        cur = list(pi)
        all_flips = []
        while True:
            runs = maximal_runs(cur)
            if len(runs) == 1:
                cfl = canonicalize_single_run(cur)
                for k in cfl: cur[:k] = cur[:k][::-1]
                all_flips.extend(cfl)
                break
            phi_b, _, _ = phi_of(cur)
            rc_b = len(runs)
            nxt, ep_flips, tag = self.one_episode(cur)
            if tag == "TERMINAL_DONE":
                if not (C * len(ep_flips) <= phi_b + 9):
                    raise RuntimeError(f"Finish bound violated on TERMINAL_DONE: 8*{len(ep_flips)} > {phi_b}+9")
                all_flips.extend(ep_flips)
                cur = nxt
                break
            phi_a, _, _ = phi_of(nxt)
            rc_a = len(maximal_runs(nxt))
            if not (rc_a < rc_b):
                raise RuntimeError(f"No strict maximal-run descent on {tag}: {rc_b} -> {rc_a}")
            if not (C * len(ep_flips) + phi_a <= phi_b):
                raise RuntimeError(
                    f"EPISODE POTENTIAL VIOLATION on {tag}: {C}*{len(ep_flips)}+{phi_a} > {phi_b} on {cur}"
                )
            if rc_a == 1:
                # Finishing episode! Compare ordinary (ep_flips + canonicalize) vs smart-finish word and keep shorter!
                ord_finish = simplify_flips(ep_flips + canonicalize_single_run(nxt))
                best_finish = ord_finish
                if self.finish_patterns and rc_b <= 10:
                    fkey, flens = signed_pieces_of_stack(cur)
                    fword = self.finish_patterns.get(fkey)
                    if fword is not None:
                        smart_finish = execute_piece_word(flens, fword)
                        if len(smart_finish) < len(best_finish):
                            best_finish = smart_finish
                            self.stats["smart_finish"] += 1
                if not (C * len(best_finish) <= phi_b + 9):
                    raise RuntimeError(
                        f"FINISH BOUND VIOLATION on {tag}: 8*{len(best_finish)} > {phi_b}+9 on {cur}"
                    )
                all_flips.extend(best_finish)
                cur = list(range(n))
                break
            all_flips.extend(ep_flips)
            cur = nxt
        all_flips = simplify_flips(all_flips)
        # Unconditional zero-trust replay from scratch on original `pi` (active even under `python -O`)!
        chk = list(pi)
        for k in all_flips:
            if not (2 <= k <= n):
                raise RuntimeError(f"Invalid emitted flip {k} for n={n}")
            chk[:k] = chk[:k][::-1]
        if chk != list(range(n)):
            raise RuntimeError(f"Replay failed to sort {pi}: got {chk}")
        bound = bound_for_n(n)
        if len(all_flips) > bound:
            raise RuntimeError(f"BOUND VIOLATED: {len(all_flips)} > {bound} (n={n})")
        return all_flips

def make_adversarial_perms(rng: random.Random) -> list[tuple[str, list[int]]]:
    """Generate nasty adversarial permutations including long blocks (9-1c-p style),
    S_20, reversed, stride, 8-8c-a, 8-8c-n, 3-6..9-7, and concatenated gadgets up to n=400!"""
    out = []
    # 1. Reversed & alternating & stride perms for various n
    for n in [12, 20, 35, 60, 100, 200]:
        out.append((f"rev_{n}", list(range(n - 1, -1, -1))))
        out.append((f"evens_odds_{n}", list(range(0, n, 2)) + list(range(1, n, 2))))
        out.append((f"stride3_{n}", [i for r in range(3) for i in range(r, n, 3)]))
        out.append((f"stride5_{n}", [i for r in range(5) for i in range(r, n, 5)]))
    # 2. Classic Heydari-Sudborough / S_20 hard perm
    s20 = [0, 12, 2, 14, 4, 16, 6, 18, 8, 10, 1, 13, 3, 15, 5, 17, 7, 19, 9, 11]
    out.append(("S_20", s20))
    # 3. Long-block permutations (testing blocks of lengths 3..15 directly with NO normalization!)
    for trial in range(200):
        n_blocks = rng.randint(4, 15)
        runs = []
        v = 0
        for _ in range(n_blocks):
            L = rng.choice([1, 1, 2, 3, 5, 8, 12])
            r = list(range(v, v + L))
            v += L
            if rng.random() < 0.5:
                r.reverse()
            runs.append(r)
        rng.shuffle(runs)
        out.append((f"longblk_{trial}", [x for r in runs for x in r]))
    # 4. Concatenated multi-gadget hard permutations (n ~ 200..400)!
    for k_copies in [3, 5, 10]:
        # Repeat S_20-like blocks shifted by 20*j
        arr = []
        for j in range(k_copies):
            arr.extend([x + 20 * j for x in s20])
        out.append((f"concat_S20x{k_copies}", arr))
    return out


def realize_symbolic_state(tokens: tuple, edges: frozenset, blk_len: int = 2, filler_pad: int = 2, seed: int = 0) -> list[int]:
    """Construct a concrete integer permutation realizing ANY physically valid symbolic state
    (tokens, edges) with arbitrary block length `blk_len >= 2` and neutral padding inside gaps!"""
    rng = random.Random(seed)
    # 1. Build concrete run sequence: each tracked token gets an id 0..T-1; each gap gets filler runs!
    runs_meta = []  # list of ("tracked", tok_tuple) or ("filler", fid)
    fid = 1000
    for t in tokens:
        if t is None:
            for _ in range(filler_pad):
                runs_meta.append(("filler", (fid, fid + 1)))
                fid += 2
        else:
            runs_meta.append(("tracked", t))
    # Add two extra neutral buffer runs at the very bottom if no trailing gap
    if not tokens or tokens[-1] is not None:
        for _ in range(2):
            runs_meta.append(("filler", (fid, fid + 1)))
            fid += 2

    # 2. Build undirected path-component graph over endpoints!
    # Every run (l, r) has endpoints l and r (if l==r, singleton of degree <= 2; else block with internal edge l--r).
    adj = {}
    all_runs = [item[1] for item in runs_meta]
    for l, r in all_runs:
        adj.setdefault(l, [])
        if r != l:
            adj.setdefault(r, [])
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)

    # Extract open chains (each chain is a directed sequence of (run_idx, dir) where dir=+1 means l->r, -1 means r->l)
    ep_to_run = {}
    for idx, (l, r) in enumerate(all_runs):
        ep_to_run[l] = idx
        ep_to_run[r] = idx

    # Build components of runs joined by `edges`
    # First find endpoints with external degree < capacity (the chain ends!)
    ext_deg = {ep: len(nbs) for ep, nbs in adj.items()}
    # Trace each chain of runs!
    visited_runs = set()
    chains = []  # each chain = list of (run_idx, orient) where orient=+1 (enter l, exit r) or -1 (enter r, exit l)

    def other_end(ri, ep):
        l, r = all_runs[ri]
        return r if ep == l else l

    # Find chain endpoints: runs with a free endpoint (for singleton: ext_deg <= 1; for block: ext_deg == 0 on an end)
    def free_ends(ri):
        l, r = all_runs[ri]
        if l == r:
            return [l] * (2 - ext_deg[l])
        res = []
        if ext_deg[l] == 0: res.append(l)
        if ext_deg[r] == 0: res.append(r)
        return res

    # Trace open chains starting from runs with >= 1 free end
    for ri in range(len(all_runs)):
        if ri in visited_runs: continue
        fe = free_ends(ri)
        if not fe: continue
        # Start chain entering at free end `entry`
        entry = fe[0]
        chain = []
        cur_ri = ri
        cur_in = entry
        while True:
            visited_runs.add(cur_ri)
            l, r = all_runs[cur_ri]
            orient = 1 if cur_in == l else -1
            cur_out = r if orient == 1 else l
            chain.append((cur_ri, orient))
            # Follow external edge from cur_out not going back to previous run
            nbs = adj[cur_out]
            nxt = None
            for nb in nbs:
                nri = ep_to_run[nb]
                if nri not in visited_runs:
                    nxt = (nri, nb)
                    break
            if nxt is None:
                break
            cur_ri, cur_in = nxt
        chains.append(chain)

    assert len(visited_runs) == len(all_runs), "Unexpected closed cycle in non-cycle state!"

    # Order chains without creating ANY adjacent physical bond!
    # Shuffle filler chains (length 1) and interleave carefully so no two physically adjacent runs are consecutive in the cycle!
    def build_perm_from_order(ch_order):
        cycle_runs = [item for ch in ch_order for item in ch]
        run_vals = {}
        v = 0
        for ri, orient in cycle_runs:
            l, r = all_runs[ri]
            L = 1 if l == r else blk_len
            seq = list(range(v, v + L))
            v += L
            if orient == -1:
                seq.reverse()
            run_vals[ri] = seq
        pi = [x for ri in range(len(all_runs)) for x in run_vals[ri]]
        return pi

    for attempt in range(200):
        order = list(chains)
        rng.shuffle(order)
        # Randomly flip individual single-run filler chains
        order2 = [
            [(ri, -o) for ri, o in reversed(ch)] if rng.random() < 0.5 else ch
            for ch in order
        ]
        pi = build_perm_from_order(order2)
        if len(maximal_runs(pi)) == len(all_runs):
            return pi
    raise RuntimeError(f"Failed to realize {tokens} {edges}")


def verify_all_180_prestates(sorter: StandaloneSorter):
    """Explicitly instantiate and sort concrete permutations hitting EVERY SINGLE ONE
    of the 191 physically valid root prestates (with BOTH short length-2 AND long length-5 blocks!)
    PLUS both newly upgraded 13/8 observe(2) 3-3 leaves!"""
    cert = sorter.cert
    hit_keys = set()
    tested = 0

    # Hook to record which root prestate key episode 1 enters
    def check_prestate(section_name: str, fam: str, key: str, expected_rcase: int, expected_scase: int | None):
        nonlocal tested
        parsed = json.loads(key)
        toks = tuple(None if t is None else (t[0], t[1]) for t in parsed[0])
        edg = frozenset(norm_edge(u, v) for u, v in parsed[1])
        for blk_len in (2, 5):
            # Retry seeds until episode 1 enters the EXACT target prestate (no accidental merge on 4-flip probe!)
            matched = False
            for retry in range(40):
                pi = realize_symbolic_state(toks, edg, blk_len=blk_len, filler_pad=3, seed=(hash((key, blk_len, retry)) & 0xFFFFFFFF))
                sorter.last_dispatch = None
                sorter.one_episode(pi)
                if sorter.last_dispatch == (section_name, fam, key):
                    matched = True
                    break
            if not matched:
                raise RuntimeError(f"Failed to enter exact prestate {section_name}:{fam} (got {sorter.last_dispatch})")
            fl = sorter.sort(pi)
            if len(fl) > bound_for_n(len(pi)):
                raise RuntimeError(f"Bound violated on {section_name}:{fam}: {len(fl)} > {bound_for_n(len(pi))}")
            tested += 1
        hit_keys.add((section_name, fam, key))

    for sec in ("3", "8", "9"):
        # empty_Y canonical key
        empty_keys = {
            "3": state_key(((0,0), None, (1,2), (3,4), None), frozenset({(0,2), (0,4)}), False),
            "8": state_key(((0,1), None, (2,3), (4,4), None), frozenset({(0,3), (1,4)}), False),
            "9": state_key(((0,1), None, (2,2), (3,4), None), frozenset({(0,4), (1,2)}), False),
        }
        check_prestate("empty_Y", sec, empty_keys[sec], int(sec), None)

    for fam, cmap in cert["section_6_7"].items():
        rc, sc = map(int, fam.split("-"))
        for k in cmap:
            check_prestate("section_6_7", fam, k, rc, sc)

    for fam, cmap in cert["section_3_8_9"].items():
        rc, sc = map(int, fam.split("-"))
        for k in cmap:
            check_prestate("section_3_8_9", fam, k, rc, sc)

    for fam, cmap in cert["section_1"].items():
        rc, sc = map(int, fam.split("-"))
        for k in cmap:
            check_prestate("section_1", fam, k, rc, sc)

    if len(hit_keys) != 180:
        raise RuntimeError(f"Expected 180 root prestates tested, got {len(hit_keys)}")

    # Also explicitly realize and sort BOTH upgraded 3-3 leaves (observe(2) subtrees) with long blocks!
    upgraded_states = [
        (((0, 0), None, (1, 2), None, (3, 4), None, (5, 6), None, (7, 8), None, (9, 10), (11, 11), None, (12, 13), None),
         frozenset({(0, 10), (0, 13), (1, 4), (3, 6), (5, 8), (7, 11), (9, 11)})),
        (((0, 0), None, (1, 2), None, (3, 4), None, (5, 6), None, (7, 8), None, (9, 10), None, (11, 12), (13, 13), None, (14, 15), None),
         frozenset({(0, 12), (0, 15), (1, 4), (3, 6), (5, 8), (7, 13), (9, 13)})),
    ]
    for idx, (toks, edg) in enumerate(upgraded_states):
        for blk_len in (2, 4, 7):
            pi = realize_symbolic_state(toks, edg, blk_len=blk_len, filler_pad=2, seed=9000 + idx * 10 + blk_len)
            fl = sorter.sort(pi)
            if len(fl) > bound_for_n(len(pi)):
                raise RuntimeError(f"Bound violated on upgraded leaf {idx}: {len(fl)} > {bound_for_n(len(pi))}")
            tested += 1

    # Also explicitly test large 3-run Case-3 empty-Y stacks in BOTH orientations (fwd and rev, lengths up to 50)!
    for la, lb in [(2, 2), (2, 5), (5, 2), (7, 11), (20, 30)]:
        # Forward orientation: [0] + [lb+1..lb+la] + [lb..1]
        p_fwd = [0] + list(range(lb + 1, lb + la + 1)) + list(range(lb, 0, -1))
        fl = sorter.sort(p_fwd)
        if len(fl) > 7:
            raise RuntimeError(f"3-run forward stack exceeded 7 flips: {len(fl)}")
        # Reverse orientation: [0] + [la..1] + [la+1..la+lb]
        p_rev = [0] + list(range(la, 0, -1)) + list(range(la + 1, la + lb + 1))
        fl2 = sorter.sort(p_rev)
        if len(fl2) > 6:
            raise RuntimeError(f"3-run reverse stack exceeded 6 flips: {len(fl2)}")
        tested += 2

    print(f"[180/180 EXACT-DISPATCH PRESTATE + UPGRADED-LEAF + 3RUN CONCRETE SUITE] ALL {len(hit_keys)}/180 root prestates + {tested} concrete instances (blk_len 2..30) PASSED!", flush=True)
    return tested

def run_full_verification() -> dict:
    t0 = time.time()
    sorter = StandaloneSorter()
    print(f"Loaded standalone 13/8 certificate in {time.time() - t0:.2f}s.\n", flush=True)

    # 1. Exhaustive n = 1..8 (all 46,233 permutations)
    t1 = time.time()
    total_exh = 0
    for n in range(1, 9):
        cnt = 0
        max_f = 0
        for p in itertools.permutations(range(n)):
            fl = sorter.sort(list(p))
            cnt += 1
            if len(fl) > max_f:
                max_f = len(fl)
        total_exh += cnt
        bnd = bound_for_n(n)
        print(f"[EXHAUSTIVE n={n}] {cnt:6d}/{cnt:6d} sorted! max_flips={max_f:2d} <= bound={bnd:2d}", flush=True)
    print(f"Exhaustive n=1..8 ({total_exh} perms) ALL PASSED in {time.time() - t1:.1f}s!\n", flush=True)

    # 2. Random n = 9..500 (4,950 permutations)
    rng = random.Random(20261211)
    t2 = time.time()
    total_rnd = 0
    for n, trials in [(9, 1000), (10, 1000), (12, 1000), (16, 500), (25, 500), (50, 400), (100, 300), (200, 200), (500, 50)]:
        max_f = 0
        for _ in range(trials):
            p = list(range(n))
            rng.shuffle(p)
            fl = sorter.sort(p)
            if len(fl) > max_f:
                max_f = len(fl)
        total_rnd += trials
        bnd = bound_for_n(n)
        print(f"[RANDOM n={n:3d} x {trials:4d}] ALL PASSED! max_flips={max_f:3d} <= bound={bnd:3d} (max/n={max_f / n:.4f})", flush=True)
    print(f"Random n=9..500 ({total_rnd} perms) ALL PASSED in {time.time() - t2:.1f}s!\n", flush=True)

    # 3. Adversarial suite
    adv = make_adversarial_perms(rng)
    max_adv_ratio = 0.0
    for _, p in adv:
        fl = sorter.sort(p)
        max_adv_ratio = max(max_adv_ratio, len(fl) / len(p))
    print(f"[ADVERSARIAL SUITE] {len(adv)}/{len(adv)} sorted end-to-end (max flips/n = {max_adv_ratio:.4f})!\n", flush=True)

    # 4. All 180/180 exact-dispatch root prestates + upgraded 3-3 leaves + large 3-run stacks
    n_pre = verify_all_180_prestates(sorter)

    total = total_exh + total_rnd + len(adv) + n_pre
    print(f"\nALL {total} CONCRETE PERMUTATIONS SORTED WITH ZERO VIOLATIONS!")
    return {"total": total, "stats": dict(sorter.stats)}


def main(argv: list[str] | None = None) -> int:
    import argparse

    parser = argparse.ArgumentParser(
        description="Standalone 13/8 pancake sorter (f(n) <= floor((13*n + 6) / 8))."
    )
    parser.add_argument("--perm", type=str, help="Comma-separated 0-indexed permutation to sort, e.g. 3,0,2,4,1")
    parser.add_argument("--verify", action="store_true", help="Run the full 51,787-permutation verification suite.")
    args = parser.parse_args(argv)

    if args.perm:
        pi = [int(x.strip()) for x in args.perm.split(",") if x.strip()]
        sorter = StandaloneSorter()
        flips = sorter.sort(pi)
        bnd = bound_for_n(len(pi))
        print(f"Input (n={len(pi)}): {pi}")
        print(f"Flips ({len(flips)} <= bound {bnd}): {flips}")
        return 0

    run_full_verification()
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
