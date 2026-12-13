#!/usr/bin/env python3
"""Independent zero-trust symbolic & Lean 4 auditor for the 13/8 pancake-sorting proof.

Imports ONLY the Python standard library and calls no searcher binary.

Independently verifies from scratch:
  1. Lean 4 compiles `proof/StandaloneRecordProof13_8.lean` with zero errors,
     zero warnings, zero `sorry`, and kernel-verified (`#print axioms`) zero
     custom axioms across all 21 theorems.
  2. Re-derives from first principles all 180 physically realizable root
     prestates of Sections 3, 8, and 9 (`3` empty-Y, `102` {3,8,9}x{6,7},
     `66` {3,8,9}x{3,8,9}, `9` {3,8,9}x{1}) and verifies all 24 excluded
     physically impossible configurations (`13` adjacent-edge, `9` proper
     subcycle, `2` spanning-cycle adjacent-edge).
  3. Recursively verifies EVERY SINGLE node in EVERY tree:
     - `leaf`: replays `cuts` directly on opaque gap intervals; verifies
       13*dS + 17*dB - 8*len(cuts) >= 0, dS + dB >= 1, gaps preserved,
       no no-op flips, every merge uses a declared target edge!
     - `impossible_adjacent`: verifies two consecutive non-gap tokens share
       a declared edge (impossible for maximal runs!).
     - `terminal_3run_n5`: verifies it is the unique 3-run Case-3 empty-Y
       spanning cycle `((0,0),(1,2),(3,4))` with edges `(0,2),(0,4),(1,3)`
       (covered by Lean theorems `case3_emptyY_3run_fwd_four_flips`,
       `case3_emptyY_3run_rev_three_flips`, and `terminal_3run_case3_bound`!).
     - `observe`: independently derives the COMPLETE exhaustive outcome set
       of `observe_endpoint(ep)` (all free tracked endpoints + all 3 shapes
       in every gap, excluding ONLY proper subcycles!) and verifies EVERY
       outcome is present and recursively valid.
     - `gap_peek`: independently derives `empty`, `block`, and `singleton`
       branches of `gap_peek(gap_index, side)` and verifies ALL THREE are
       present and recursively valid.
"""
from __future__ import annotations

import hashlib
import json
import subprocess
import sys
from collections import Counter
from pathlib import Path

A = 13
B = 17
C = 8

REPO_ROOT = Path(__file__).resolve().parent.parent
CERT_PATH = REPO_ROOT / "certificates" / "standalone_13_8_certificate.json"
LEAN_PATH = REPO_ROOT / "proof" / "StandaloneRecordProof13_8.lean"

def norm_edge(u: int, v: int) -> tuple[int, int]:
    return (u, v) if u < v else (v, u)

def canonicalize_state(tokens: tuple, edges: frozenset, cycle: bool) -> tuple[tuple, frozenset, bool]:
    mp: dict[int, int] = {}
    nxt = 0
    out_toks: list = []
    for t in tokens:
        if t is None:
            if cycle:
                continue
            if not out_toks or out_toks[-1] is None:
                continue
            out_toks.append(None)
            continue
        l, r = t
        if l not in mp:
            mp[l] = nxt; nxt += 1
        if r not in mp:
            mp[r] = nxt; nxt += 1
        out_toks.append((mp[l], mp[r]))
    assert out_toks, "Empty token sequence!"
    out_edg = frozenset(norm_edge(mp[u], mp[v]) for u, v in edges)
    return tuple(out_toks), out_edg, bool(cycle)

def state_key(tokens: tuple, edges: frozenset, cycle: bool) -> str:
    t, e, c = canonicalize_state(tokens, edges, cycle)
    return json.dumps([[None if x is None else list(x) for x in t], [list(p) for p in sorted(e)], c])

def has_adjacent_edge(tokens: tuple, edges: frozenset) -> bool:
    for i in range(len(tokens) - 1):
        t1, t2 = tokens[i], tokens[i + 1]
        if t1 is not None and t2 is not None:
            if norm_edge(t1[1], t2[0]) in edges:
                return True
    return False

def capacities(tokens: tuple, edges: frozenset) -> dict[int, int]:
    cap: dict[int, int] = {}
    for t in tokens:
        if t is None: continue
        l, r = t
        if l == r:
            cap[l] = 2
        else:
            cap[l] = 1
            cap[r] = 1
    for u, v in edges:
        cap[u] -= 1
        cap[v] -= 1
        assert cap[u] >= 0 and cap[v] >= 0, f"Degree overflow in {tokens} {edges}"
    return cap

def graph_comps_and_cycles(tokens: tuple, edges: frozenset) -> tuple[int, int]:
    nodes = {v for t in tokens if t is not None for v in t}
    adj: dict[int, list[tuple[int, int]]] = {u: [] for u in nodes}
    all_e = list(edges) + [(t[0], t[1]) for t in tokens if t is not None and t[0] != t[1]]
    for ei, (u, v) in enumerate(all_e):
        adj[u].append((v, ei))
        adj[v].append((u, ei))
    seen: set[int] = set()
    comps = 0
    cycs = 0
    for start in sorted(nodes):
        if start in seen: continue
        comps += 1
        stk = [start]
        v_cnt = 0
        e_ids: set[int] = set()
        while stk:
            u = stk.pop()
            if u in seen: continue
            seen.add(u)
            v_cnt += 1
            for w, ei in adj[u]:
                e_ids.add(ei)
                if w not in seen:
                    stk.append(w)
        cycs += len(e_ids) - v_cnt + 1
    return comps, cycs

def independent_expand_endpoint(tokens: tuple, edges: frozenset, cycle: bool, ep: int) -> dict[str, tuple[tuple, frozenset, bool]]:
    """Independently compute the COMPLETE exhaustive disjunction of outcomes of observing `ep`."""
    assert not cycle, "Cannot observe inside a closed spanning cycle"
    cap = capacities(tokens, edges)
    assert cap.get(ep, 0) > 0, f"Endpoint {ep} is not free (cap={cap})"
    own_tok = next(t for t in tokens if t is not None and ep in t)
    outcomes: dict[str, tuple[tuple, frozenset, bool]] = {}

    # 1. Reconnections to any other free tracked endpoint
    for other in sorted(cap):
        if other == ep or cap[other] <= 0:
            continue
        if other in own_tok:
            # Closing own block into a 1-run cycle is only possible if there is 1 run total!
            n_runs = sum(t is not None for t in tokens)
            if n_runs > 1:
                continue
        e = norm_edge(ep, other)
        if e in edges:
            continue
        new_edg = edges | {e}
        comps, cycs = graph_comps_and_cycles(tokens, new_edg)
        if cycs > 0:
            if cycs != 1 or comps != 1:
                continue  # Proper subcycle impossible in a single target C_n!
            # Spanning cycle: all tracked runs form one simple cycle -> all gaps must be empty!
            no_gap_toks = tuple(t for t in tokens if t is not None)
            ct, ce, cc = canonicalize_state(no_gap_toks, new_edg, True)
        else:
            ct, ce, cc = canonicalize_state(tokens, new_edg, False)
        outcomes[state_key(ct, ce, cc)] = (ct, ce, cc)

    # 2. Fresh unvisited run in every gap (3 shapes: singleton, forward block, reverse block)
    max_id = max(v for t in tokens if t is not None for v in t)
    f, p = max_id + 1, max_id + 2
    for idx, t in enumerate(tokens):
        if t is not None:
            continue
        for shape in ((f, f), (f, p), (p, f)):
            ntoks = tokens[:idx] + (None, shape, None) + tokens[idx + 1:]
            ct, ce, cc = canonicalize_state(ntoks, edges | {norm_edge(ep, f)}, False)
            outcomes[state_key(ct, ce, cc)] = (ct, ce, cc)

    return outcomes

def independent_gap_peek(tokens: tuple, edges: frozenset, cycle: bool, gap_index: int, side: str):
    """Independently compute the 3 exhaustive outcomes (empty, block, singleton) of gap_peek."""
    assert not cycle and side in ("top", "bot")
    gap_positions = [i for i, t in enumerate(tokens) if t is None]
    assert 0 <= gap_index < len(gap_positions), f"gap_index {gap_index} out of range {len(gap_positions)}"
    pos = gap_positions[gap_index]

    # empty
    t_empty = tokens[:pos] + tokens[pos + 1:]
    c_empty = canonicalize_state(t_empty, edges, False)

    # nonempty: top or bottom maximal run w
    max_id = max(v for t in tokens if t is not None for v in t)
    f, p = max_id + 1, max_id + 2
    if side == "top":
        tb = tokens[:pos] + ((f, p), None) + tokens[pos + 1:]
        ts = tokens[:pos] + ((f, f), None) + tokens[pos + 1:]
    else:
        tb = tokens[:pos] + (None, (f, p)) + tokens[pos + 1:]
        ts = tokens[:pos] + (None, (f, f)) + tokens[pos + 1:]
    c_block = canonicalize_state(tb, edges, False)
    c_sing = canonicalize_state(ts, edges, False)
    return c_empty, c_block, c_sing

def independent_replay_cuts(tokens: tuple, edges: frozenset, cuts: list[int]) -> tuple[int, int]:
    """From-scratch gap-aware prefix reversal replay!
    Verifies EVERY cut, gap preservation, strict run-count descent, and slack >= 0!"""
    assert isinstance(cuts, list) and len(cuts) >= 1, "Empty cuts!"
    # Build live object list: ('g', gid, orient) or ('t', l, r)
    state = []
    gid = 0
    for t in tokens:
        if t is None:
            state.append(("g", gid, 0))
            gid += 1
        else:
            state.append(("t", t[0], t[1]))
    init_gaps = gid
    init_runs = sum(1 for o in state if o[0] == "t")
    init_phi = sum(A if o[1] == o[2] else B for o in state if o[0] == "t")

    for step, cut in enumerate(cuts, 1):
        assert isinstance(cut, int) and 1 <= cut <= len(state), f"Step {step}: cut {cut} out of range 1..{len(state)}"
        rev_pref = [
            ("g", o[1], 1 - o[2]) if o[0] == "g" else ("t", o[2], o[1])
            for o in reversed(state[:cut])
        ]
        seq = rev_pref + state[cut:]
        # Collapse ONLY adjacent tracked tokens joined by a declared target edge!
        collapsed = []
        for o in seq:
            if o[0] == "t" and collapsed and collapsed[-1][0] == "t":
                prev = collapsed[-1]
                if norm_edge(prev[2], o[1]) in edges:
                    collapsed[-1] = ("t", prev[1], o[2])
                    continue
            collapsed.append(o)
        assert collapsed != state, f"Step {step}: symbolic no-op!"
        state = collapsed

    final_gaps = sum(1 for o in state if o[0] == "g")
    assert final_gaps == init_gaps, f"Gap count altered: {init_gaps} -> {final_gaps}"
    final_gap_ids = sorted(o[1] for o in state if o[0] == "g")
    assert final_gap_ids == list(range(init_gaps)), "Opaque gap identities altered!"
    final_runs = sum(1 for o in state if o[0] == "t")
    final_phi = sum(A if o[1] == o[2] else B for o in state if o[0] == "t")

    contractions = init_runs - final_runs
    slack = init_phi - final_phi - C * len(cuts)
    assert contractions >= 1, f"No strict run descent: {init_runs} -> {final_runs}"
    assert slack >= 0, f"NEGATIVE SLACK {slack}!"
    return slack, contractions

def insert_gap_raw(toks: tuple, g_idx: int, new_t: tuple[int, int]) -> tuple:
    gaps = [i for i, t in enumerate(toks) if t is None]
    pos = gaps[g_idx]
    return toks[:pos] + (None, new_t, None) + toks[pos + 1:]

def rederive_all_root_prestates():
    """Independently re-derive ALL root prestates of Sections 3, 8, 9 from scratch!"""
    # 1. Empty Y (3 cases)
    empty_y = {
        "3": canonicalize_state(((0,0), None, (1,2), (3,4), None), frozenset({(0,2), (0,4)}), False),
        "8": canonicalize_state(((0,1), None, (2,3), (4,4), None), frozenset({(0,3), (1,4)}), False),
        "9": canonicalize_state(((0,1), None, (2,2), (3,4), None), frozenset({(0,4), (1,2)}), False),
    }

    # 2. Nonempty Y: {3, 8, 9} x {1, 3, 6, 7, 8, 9}
    sec_6_7 = {}
    sec_3_8_9 = {}
    sec_1 = {}
    impossible_adj_67 = 0
    impossible_subcycle_67 = 0
    impossible_spancyc_adj_67 = 0
    impossible_389 = 0

    for sec in ("3", "8", "9"):
        if sec == "3":
            base_b = ((0,0), None, (1,2), (5,6), None, (3,4), None)
            base_s = ((0,0), None, (1,2), (5,5), None, (3,4), None)
            bedg = frozenset({(0,2), (0,4)})
            mL, mR = 3, 1
        elif sec == "8":
            base_b = ((0,1), None, (2,3), (5,6), None, (4,4), None)
            base_s = ((0,1), None, (2,3), (5,5), None, (4,4), None)
            bedg = frozenset({(0,3), (1,4)})
            mL, mR = 4, 2
        else:
            base_b = ((0,1), None, (2,2), (5,6), None, (3,4), None)
            base_s = ((0,1), None, (2,2), (5,5), None, (3,4), None)
            bedg = frozenset({(0,4), (1,2)})
            mL, mR = 3, 2

        # succ_case in {6, 7}
        for sc in (6, 7):
            d = {}
            def add67(toks, edg):
                nonlocal impossible_adj_67, impossible_subcycle_67, impossible_spancyc_adj_67
                ct, ce, cc = canonicalize_state(toks, edg, False)
                if has_adjacent_edge(ct, ce):
                    impossible_adj_67 += 1
                    return
                comps, cycs = graph_comps_and_cycles(ct, ce)
                if cycs > 0:
                    if comps > 1:
                        impossible_subcycle_67 += 1
                        return
                    no_gap = tuple(t for t in ct if t is not None)
                    assert has_adjacent_edge(no_gap, ce), f"Unexpected realizable spanning cycle in sec_6_7: {ct} {ce}"
                    impossible_spancyc_adj_67 += 1
                    return
                d[state_key(ct, ce, cc)] = (ct, ce, cc)
            if sc == 6:
                add67(base_b, bedg | {norm_edge(5, mR), norm_edge(6, mL)})
                for g in (0, 1, 2):
                    add67(insert_gap_raw(base_b, g, (7, 9) if g == 0 else (9, 7)), bedg | {norm_edge(5, 7), norm_edge(6, 9)})
            h_opts = [("mR", None)] + [(f"g{g}", g) for g in (0, 1, 2)]
            k_opts = ([("mL", None)] if sc == 6 else [("mR", None)]) + [(f"g{g}", g) for g in (0, 1, 2)]
            for hl, hg in h_opts:
                for kl, kg in k_opts:
                    if hl == "mR" and kl == "mR": continue
                    if sc == 6 and hl == "mR" and kl == "mL": continue
                    kr = "L" if sc == 6 else "R"
                    if hg is None:
                        kb = ((10, 9) if kr == "L" else (9, 10)) if kg == 0 else ((9, 10) if kr == "L" else (10, 9))
                        add67(insert_gap_raw(base_b, kg, kb), bedg | {norm_edge(5, mR), norm_edge(6, 9)})
                    elif kg is None:
                        ke = mL if sc == 6 else mR
                        hb = (7, 8) if hg == 0 else (8, 7)
                        add67(insert_gap_raw(base_b, hg, hb), bedg | {norm_edge(5, 7), norm_edge(6, ke)})
                    else:
                        hb = (7, 8) if hg == 0 else (8, 7)
                        kb = ((10, 9) if kr == "L" else (9, 10)) if kg == 0 else ((9, 10) if kr == "L" else (10, 9))
                        if hg != kg:
                            t2 = insert_gap_raw(insert_gap_raw(base_b, max(hg, kg), hb if hg > kg else kb), min(hg, kg), kb if hg > kg else hb)
                            add67(t2, bedg | {norm_edge(5, 7), norm_edge(6, 9)})
                        else:
                            gaps = [i for i, t in enumerate(base_b) if t is None]
                            pos = gaps[hg]
                            for b1, b2 in ((hb, kb), (kb, hb)):
                                add67(base_b[:pos] + (None, b1, None, b2, None) + base_b[pos+1:], bedg | {norm_edge(5, 7), norm_edge(6, 9)})
            sec_6_7[f"{sec}-{sc}"] = d

        # succ_case == 1
        d1 = {}
        for g in (0, 1, 2):
            ct, ce, cc = canonicalize_state(insert_gap_raw(base_s, g, (7, 7)), bedg | {norm_edge(5, 7)}, False)
            assert not has_adjacent_edge(ct, ce)
            d1[state_key(ct, ce, cc)] = (ct, ce, cc)
        sec_1[f"{sec}-1"] = d1

        # succ_case in {3, 8, 9}
        for sc in (3, 8, 9):
            d = {}
            def add389(toks, edg):
                nonlocal impossible_389
                ct, ce, cc = canonicalize_state(toks, edg, False)
                if has_adjacent_edge(ct, ce):
                    impossible_389 += 1
                    return
                d[state_key(ct, ce, cc)] = (ct, ce, cc)
            if sc == 3:
                opts = [("mR", None)] + [(f"g{g}", g) for g in (0, 1, 2)]
                for i, (hl, hg) in enumerate(opts):
                    for j, (jl, jg) in enumerate(opts):
                        if i > j or (hl == "mR" and jl == "mR"): continue
                        if hg is None:
                            jb = (9, 10) if jg == 0 else (10, 9)
                            add389(insert_gap_raw(base_s, jg, jb), bedg | {norm_edge(5, mR), norm_edge(5, 9)})
                        elif hg != jg:
                            hb = (7, 8) if hg == 0 else (8, 7)
                            jb = (9, 10) if jg == 0 else (10, 9)
                            t2 = insert_gap_raw(insert_gap_raw(base_s, max(hg, jg), hb if hg > jg else jb), min(hg, jg), jb if hg > jg else hb)
                            add389(t2, bedg | {norm_edge(5, 7), norm_edge(5, 9)})
                        else:
                            hb = (7, 8) if hg == 0 else (8, 7)
                            jb = (9, 10) if jg == 0 else (10, 9)
                            gaps = [idx for idx, t in enumerate(base_s) if t is None]
                            pos = gaps[hg]
                            add389(base_s[:pos] + (None, hb, None, jb, None) + base_s[pos+1:], bedg | {norm_edge(5, 7), norm_edge(5, 9)})
            else:
                h_opts = [("mR", None)] + [(f"g{g}", g) for g in (0, 1, 2)]
                k_opts = [(f"g{g}", g) for g in (0, 1, 2)]
                reg_rank = {1: 0, None: 1, 0: 2, 2: 3}
                for hl, hg in h_opts:
                    for kl, kg in k_opts:
                        if hg != kg:
                            h_before_k = reg_rank[hg] < reg_rank[kg]
                            if (sc == 8 and not h_before_k) or (sc == 9 and h_before_k): continue
                            if hg is None:
                                add389(insert_gap_raw(base_b, kg, (9, 9)), bedg | {norm_edge(5, mR), norm_edge(6, 9)})
                            else:
                                hb = (7, 8) if hg == 0 else (8, 7)
                                t2 = insert_gap_raw(insert_gap_raw(base_b, max(hg, kg), hb if hg > kg else (9, 9)), min(hg, kg), (9, 9) if hg > kg else hb)
                                add389(t2, bedg | {norm_edge(5, 7), norm_edge(6, 9)})
                        else:
                            hb = (7, 8) if hg == 0 else (8, 7)
                            h_above_k = (sc == 8) if hg in (1, 2) else (sc == 9)
                            gaps = [idx for idx, t in enumerate(base_b) if t is None]
                            pos = gaps[hg]
                            b1, b2 = (hb, (9, 9)) if h_above_k else ((9, 9), hb)
                            add389(base_b[:pos] + (None, b1, None, b2, None) + base_b[pos+1:], bedg | {norm_edge(5, 7), norm_edge(6, 9)})
            sec_3_8_9[f"{sec}-{sc}"] = d
    assert impossible_adj_67 == 7, f"Expected 7 impossible adj 9-{{6,7}}:H=mR prestates, got {impossible_adj_67}"
    assert impossible_subcycle_67 == 9, f"Expected 9 impossible subcycle {{3,8,9}}-6:sameBlk prestates, got {impossible_subcycle_67}"
    assert impossible_spancyc_adj_67 == 2, f"Expected 2 impossible spanning-cycle-adj {{3,8}}-6:H=mR,K=mL prestates, got {impossible_spancyc_adj_67}"
    assert impossible_389 == 6, f"Expected 6 impossible adj 9-{{3,8,9}}:H=mR prestates, got {impossible_389}"
    return empty_y, sec_6_7, sec_3_8_9, sec_1

def verify_lean():
    print("=== [1/3] Checking Lean 4 formal proof (StandaloneRecordProof13_8.lean) ===", flush=True)
    text = LEAN_PATH.read_text()
    # Strip block comments /- ... -/ and line comments -- ... before keyword scan
    import re
    code_only = re.sub(r"/-.*?-/", "", text, flags=re.S)
    code_only = re.sub(r"--[^\n]*", "", code_only)
    assert re.search(r"\bsorry\b", code_only) is None, "Found `sorry` in Lean code!"
    assert re.search(r"\baxiom\b", code_only) is None, "Found custom `axiom` in Lean code!"
    res = subprocess.run(["lean", str(LEAN_PATH)], cwd=REPO_ROOT, capture_output=True, text=True, check=False)
    if res.returncode != 0 or res.stdout.strip() or res.stderr.strip():
        raise AssertionError(f"Lean check failed or warned!\nSTDOUT:\n{res.stdout}\nSTDERR:\n{res.stderr}")
    # Kernel-level #print axioms check on every theorem in the file
    theorems = re.findall(r"\btheorem\s+([A-Za-z0-9_']+)", code_only)
    assert "global_13_8_bound" in theorems
    axiom_check_src = text + "\n" + "\n".join(f"#print axioms Pancake.Standalone13_8.{t}" for t in theorems) + "\n"
    ax_res = subprocess.run(
        ["lean", "--stdin"], input=axiom_check_src, cwd=REPO_ROOT, capture_output=True, text=True, check=False
    )
    if ax_res.returncode != 0 or ax_res.stderr.strip():
        raise AssertionError(f"Lean axiom check failed!\nSTDOUT:\n{ax_res.stdout}\nSTDERR:\n{ax_res.stderr}")
    allowed_axioms = {"propext", "Classical.choice", "Quot.sound"}
    for line in ax_res.stdout.splitlines():
        if "depends on axioms:" in line:
            rhs = line.split("depends on axioms:", 1)[1].strip().strip("[]")
            used = {a.strip() for a in rhs.split(",") if a.strip()}
            unexpected = used - allowed_axioms
            if unexpected:
                raise AssertionError(f"Unexpected Lean axioms in '{line}': {unexpected}")
        elif "does not depend on any axioms" in line:
            continue
        elif line.strip():
            raise AssertionError(f"Unexpected Lean output during axiom check: {line}")
    ver = subprocess.run(["lean", "--version"], cwd=REPO_ROOT, capture_output=True, text=True, check=True).stdout.strip()
    sha = hashlib.sha256(LEAN_PATH.read_bytes()).hexdigest()
    print(f"  [PASS] {ver}")
    print(f"  [PASS] All {len(theorems)} theorems typechecked with ZERO errors, ZERO warnings, ZERO sorryAx, ZERO custom axioms (sha256={sha[:16]}...)")

def audit_certificate():
    print("\n=== [2/3] Independently auditing EVERY node & leaf of standalone_13_8_certificate.json ===", flush=True)
    cert = json.loads(CERT_PATH.read_text())
    assert cert["weights"] == {"A": A, "B": B, "C": C}
    empty_y_exp, sec67_exp, sec389_exp, sec1_exp = rederive_all_root_prestates()

    stats = Counter()
    min_slack = 10**9
    max_depth = 0
    min_contr = 10**9
    max_tree_depth = 0

    def check_node(state: tuple[tuple, frozenset, bool], node: dict, tree_depth: int, ctx: str):
        nonlocal min_slack, max_depth, min_contr, max_tree_depth
        max_tree_depth = max(max_tree_depth, tree_depth)
        toks, edg, cyc = state
        kind = node["kind"]
        stats[f"node:{kind}"] += 1

        if kind == "impossible_adjacent":
            assert has_adjacent_edge(toks, edg), f"{ctx}: claimed impossible_adjacent but NO adjacent edge! {state}"
            return

        if kind == "terminal_3run_n5":
            assert cyc is True, f"{ctx}: terminal_3run_n5 must be a spanning cycle!"
            assert toks == ((0, 0), (1, 2), (3, 4)) and edg == frozenset({(0, 2), (0, 4), (1, 3)}), (
                f"{ctx}: unexpected terminal_3run_n5 state {state}"
            )
            return

        if kind == "leaf":
            # Verify state matches leaf's recorded canonical state!
            rec_toks = tuple(None if t is None else tuple(t) for t in node["tokens"])
            rec_edg = frozenset(norm_edge(u, v) for u, v in node["edges"])
            rec_cyc = bool(node["cycle"])
            assert (rec_toks, rec_edg, rec_cyc) == (toks, edg, cyc), f"{ctx}: leaf state mismatch!"
            slack, contr = independent_replay_cuts(toks, edg, node["cuts"])
            assert slack == node["slack"] and contr == node["contractions"], f"{ctx}: slack/contr mismatch!"
            min_slack = min(min_slack, slack)
            max_depth = max(max_depth, len(node["cuts"]))
            min_contr = min(min_contr, contr)
            return

        if kind == "observe":
            ep = int(node["endpoint"])
            expected_children = independent_expand_endpoint(toks, edg, cyc, ep)
            actual_keys = set(node["children"].keys())
            expected_keys = set(expected_children.keys())
            missing = expected_keys - actual_keys
            assert not missing, f"{ctx}: observe({ep}) MISSING {len(missing)} outcomes!"
            for k, child_state in expected_children.items():
                check_node(child_state, node["children"][k], tree_depth + 1, f"{ctx}@{ep}")
            return

        if kind == "gap_peek":
            g_idx = int(node["gap_index"])
            side = node["side"]
            c_e, c_b, c_s = independent_gap_peek(toks, edg, cyc, g_idx, side)
            check_node(c_e, node["empty"], tree_depth + 1, f"{ctx}.pk({g_idx},{side}).E")
            check_node(c_b, node["block"], tree_depth + 1, f"{ctx}.pk({g_idx},{side}).B")
            check_node(c_s, node["singleton"], tree_depth + 1, f"{ctx}.pk({g_idx},{side}).S")
            return

        raise AssertionError(f"{ctx}: unknown node kind {kind!r}")

    # Audit empty_Y (3, 8, 9)
    assert set(cert["empty_Y"]) == {"3", "8", "9"}
    for sec, st in empty_y_exp.items():
        check_node(st, cert["empty_Y"][sec], 0, f"emptyY:{sec}")

    # Audit section_6_7 (120 cases)
    assert set(cert["section_6_7"]) == set(sec67_exp)
    tot67 = 0
    for fam, expected_map in sec67_exp.items():
        actual_map = cert["section_6_7"][fam]
        assert set(expected_map).issubset(set(actual_map)), f"Missing prestates in {fam}!"
        for k, st in expected_map.items():
            check_node(st, actual_map[k], 0, f"{fam}[{k[:20]}]")
            tot67 += 1
    assert tot67 == 102, f"Expected 102 physically realizable sec_6_7 prestates, got {tot67}"

    # Audit section_3_8_9 (66 valid prestates)
    assert set(cert["section_3_8_9"]) == set(sec389_exp)
    tot389 = 0
    for fam, expected_map in sec389_exp.items():
        actual_map = cert["section_3_8_9"][fam]
        assert set(expected_map).issubset(set(actual_map)), f"Missing prestates in {fam}!"
        for k, st in expected_map.items():
            check_node(st, actual_map[k]["tree"], 0, f"{fam}:{actual_map[k]['label']}")
            tot389 += 1
    assert tot389 == 66

    # Audit section_1 (9 prestates)
    assert set(cert["section_1"]) == set(sec1_exp)
    tot1 = 0
    for fam, expected_map in sec1_exp.items():
        actual_map = cert["section_1"][fam]
        assert set(expected_map).issubset(set(actual_map)), f"Missing prestates in {fam}!"
        for k, st in expected_map.items():
            check_node(st, actual_map[k]["tree"], 0, f"{fam}:{actual_map[k]['label']}")
            tot1 += 1
    assert tot1 == 9

    sha = hashlib.sha256(CERT_PATH.read_bytes()).hexdigest()
    print(f"  [PASS] Certificate sha256:    {sha[:16]}...")
    print(f"  [PASS] Prestates audited:     3 empty-Y + 102 sec67 + 66 sec389 + 9 sec1 = 180/180 realizable (+ 24 impossible verified: 13 adj + 9 subcycle + 2 spancyc-adj)")
    print(f"  [PASS] Node counts:           {dict(sorted(stats.items()))}")
    print(f"  [PASS] Minimum leaf slack:    +{min_slack} (ALL >= 0)")
    print(f"  [PASS] Maximum flip depth:    {max_depth}")
    print(f"  [PASS] Minimum contractions:  {min_contr} (ALL >= 1)")
    print(f"  [PASS] Max observation depth: {max_tree_depth}")
    print(f"\n=== [3/3] SYMBOLIC AUDIT VERDICT: 100% VERIFIED — ZERO GAPS, ZERO DEFICITS! ===")
    return {
        "sha256": sha,
        "prestates": 3 + tot67 + tot389 + tot1,
        "stats": dict(sorted(stats.items())),
        "min_slack": min_slack,
        "max_depth": max_depth,
        "min_contractions": min_contr,
        "max_tree_depth": max_tree_depth,
    }

def main(argv: list[str] | None = None) -> int:
    import argparse
    import shutil

    parser = argparse.ArgumentParser(
        description="Zero-trust symbolic & Lean 4 auditor for the standalone 13/8 pancake-sorting bound."
    )
    parser.add_argument("--skip-lean", action="store_true", help="Skip Lean 4 verification and audit the JSON certificate only.")
    parser.add_argument("--require-lean", action="store_true", help="Fail if `lean` is not found on PATH.")
    args = parser.parse_args(argv)

    if args.skip_lean:
        print("=== [1/3] Lean 4 check skipped (--skip-lean) ===", flush=True)
    elif shutil.which("lean") is None:
        if args.require_lean:
            raise RuntimeError("`lean` executable not found on PATH (--require-lean).")
        print("=== [1/3] Lean 4 not found on PATH; skipping Lean check (pass --require-lean to enforce) ===", flush=True)
    else:
        verify_lean()

    audit_certificate()
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
