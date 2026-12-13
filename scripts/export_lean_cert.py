#!/usr/bin/env python3
"""Export `certificates/standalone_13_8_certificate.json` into modular,
pure-kernel-checked Lean 4 files under `proof/PancakeProof/Cert/`.

IMPORTANT: This script is COMPLETELY OUTSIDE the trusted computing base (TCB).
Lean 4's kernel independently verifies every exported decision tree via pure
definitional reduction (`rfl`) + the formally proved compositional lemmas
`checkTree_observe_of` and `checkTree_gapPeek_of` (zero `sorry`, zero
`native_decide`, zero `maxHeartbeats` overrides, zero custom axioms).
"""
from __future__ import annotations

import json
import sys
from dataclasses import dataclass
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent
CERT_PATH = REPO_ROOT / "certificates" / "standalone_13_8_certificate.json"
FINISH_CERT_PATH = REPO_ROOT / "certificates" / "finish_13_8_certificate.json"
OUT_DIR = REPO_ROOT / "proof" / "PancakeProof" / "Cert"
CERT_INDEX_PATH = REPO_ROOT / "proof" / "PancakeProof" / "Cert.lean"

# Any subtree with more than MAX_RFL_LEAVES weight is decomposed at its root
# `.observe` / `.gapPeek` into independent sub-lemmas so every single `rfl`
# stays well below Lean's default `maxHeartbeats = 200000`.
MAX_RFL_LEAVES = 25
SMART_LEAF_WEIGHT = 20
A_WEIGHT, B_WEIGHT, C_WEIGHT = 13, 17, 8


# ---------------------------------------------------------------------------
# Exact Python mirror of Lean's `SymbolicCore` + `RootStates`
# ---------------------------------------------------------------------------

def norm_edge(u: int, v: int) -> tuple[int, int]:
    return (u, v) if u < v else (v, u)


@dataclass(frozen=True)
class SymState:
    tokens: tuple  # None for gap, (a, a) for sing a, (l, r) for blk l r
    edges: tuple[tuple[int, int], ...]
    cycle: bool
    next_id: int


def token_ids(tokens: tuple) -> list[int]:
    out = []
    for t in tokens:
        if t is None:
            continue
        if t[0] == t[1]:
            out.append(t[0])
        else:
            out.append(t[0])
            out.append(t[1])
    return out


def init_cap(tokens: tuple, ep: int) -> int:
    for t in tokens:
        if t is None:
            continue
        if t[0] == t[1]:
            if t[0] == ep:
                return 2
        else:
            if t[0] == ep or t[1] == ep:
                return 1
    return 0


def edge_deg(edges: tuple, ep: int) -> int:
    return sum((1 if u == ep else 0) + (1 if v == ep else 0) for u, v in edges)


def cap_of(st: SymState, ep: int) -> int:
    return init_cap(st.tokens, ep) - edge_deg(st.edges, ep)


def same_token(tokens: tuple, u: int, v: int) -> bool:
    for t in tokens:
        if t is None:
            continue
        if u in t and v in t:
            return True
    return False


def has_edge(edges: tuple, u: int, v: int) -> bool:
    return norm_edge(u, v) in edges


def has_adjacent_edge_aux(edges: tuple, tokens: tuple) -> bool:
    for i in range(len(tokens) - 1):
        t1, t2 = tokens[i], tokens[i + 1]
        if t1 is not None and t2 is not None:
            if has_edge(edges, t1[1], t2[0]):
                return True
    return False


def strip_gaps(tokens: tuple) -> tuple:
    return tuple(t for t in tokens if t is not None)


def reach_comp(tokens: tuple, edges: tuple, start: int) -> set[int]:
    comp = {start}
    changed = True
    while changed:
        changed = False
        for t in tokens:
            if t is not None and t[0] != t[1]:
                if t[0] in comp and t[1] not in comp:
                    comp.add(t[1]); changed = True
                elif t[1] in comp and t[0] not in comp:
                    comp.add(t[0]); changed = True
        for u, v in edges:
            if u in comp and v not in comp:
                comp.add(v); changed = True
            elif v in comp and u not in comp:
                comp.add(u); changed = True
    return comp


def comp_is_closed(tokens: tuple, edges: tuple, comp: set[int]) -> bool:
    return all(init_cap(tokens, ep) == edge_deg(edges, ep) for ep in comp)


def comp_covers_all(tokens: tuple, comp: set[int]) -> bool:
    return all(ep in comp for ep in token_ids(tokens))


def is_impossible_cycle(st: SymState) -> bool:
    for start in token_ids(st.tokens):
        comp = reach_comp(st.tokens, st.edges, start)
        if comp_is_closed(st.tokens, st.edges, comp):
            if (not comp_covers_all(st.tokens, comp)) or has_adjacent_edge_aux(st.edges, strip_gaps(st.tokens)):
                return True
    return False


def expand_endpoint(st: SymState, ep: int) -> list[SymState]:
    """Exact mirror of `SymbolicCore.expandEndpoint` (exact same list order & IDs!)."""
    out: list[SymState] = []
    ep_cap = cap_of(st, ep)
    # 1. Reconnections in `tokenIds` order
    for other in token_ids(st.tokens):
        o_cap = cap_of(st, other)
        if other == ep or o_cap == 0 or same_token(st.tokens, ep, other) or has_edge(st.edges, ep, other):
            continue
        new_edges = (norm_edge(ep, other),) + st.edges
        if ep_cap == 1 and o_cap == 1:
            comp = reach_comp(st.tokens, new_edges, ep)
            if comp_is_closed(st.tokens, new_edges, comp):
                if comp_covers_all(st.tokens, comp):
                    out.append(SymState(strip_gaps(st.tokens), new_edges, True, st.next_id))
                else:
                    continue  # proper subcycle excluded
            else:
                out.append(SymState(st.tokens, new_edges, False, st.next_id))
        else:
            out.append(SymState(st.tokens, new_edges, False, st.next_id))
    # 2. Fresh runs in gaps left-to-right (sing f, blk f p, blk p f)
    f, p = st.next_id, st.next_id + 1
    e = (norm_edge(ep, f),) + st.edges
    nid = st.next_id + 2
    for idx, t in enumerate(st.tokens):
        if t is None:
            pre = st.tokens[:idx]
            rest = st.tokens[idx + 1:]
            out.append(SymState(pre + (None, (f, f), None) + rest, e, False, nid))
            out.append(SymState(pre + (None, (f, p), None) + rest, e, False, nid))
            out.append(SymState(pre + (None, (p, f), None) + rest, e, False, nid))
    return out


def replace_nth_gap(rep: tuple, k: int, tokens: tuple) -> tuple:
    g = 0
    for i, t in enumerate(tokens):
        if t is None:
            if g == k:
                return tokens[:i] + rep + tokens[i + 1:]
            g += 1
    raise ValueError(f"Gap index {k} out of range in {tokens}")


def gap_peek(st: SymState, g_idx: int, side: str) -> tuple[SymState, SymState, SymState]:
    """Exact mirror of `SymbolicCore.gapPeek`."""
    assert not st.cycle
    f, p = st.next_id, st.next_id + 1
    rep_b = ((f, p), None) if side == "top" else (None, (f, p))
    rep_s = ((f, f), None) if side == "top" else (None, (f, f))
    st_e = SymState(replace_nth_gap((), g_idx, st.tokens), st.edges, st.cycle, st.next_id)
    st_b = SymState(replace_nth_gap(rep_b, g_idx, st.tokens), st.edges, st.cycle, st.next_id + 2)
    st_s = SymState(replace_nth_gap(rep_s, g_idx, st.tokens), st.edges, st.cycle, st.next_id + 2)
    return st_e, st_b, st_s


def canonicalize_with_map(st: SymState):
    mp: dict[int, int] = {}
    inv: dict[int, int] = {}
    nxt = 0
    out_toks = []
    for t in st.tokens:
        if t is None:
            if st.cycle:
                continue
            if not out_toks or out_toks[-1] is None:
                continue
            out_toks.append(None)
            continue
        l, r = t
        if l not in mp:
            mp[l] = nxt; inv[nxt] = l; nxt += 1
        if r not in mp:
            mp[r] = nxt; inv[nxt] = r; nxt += 1
        out_toks.append((mp[l], mp[r]))
    assert len(out_toks) == len(st.tokens), f"Gap normalization drift: {st.tokens} -> {out_toks}"
    out_edg = sorted({norm_edge(mp[u], mp[v]) for u, v in st.edges})
    key = json.dumps([[None if x is None else list(x) for x in out_toks], [list(p) for p in out_edg], st.cycle])
    return key, mp, inv


# ---------------------------------------------------------------------------
# Exact Python mirror of `RootStates.lean` (all 204 `RootId`s)
# ---------------------------------------------------------------------------

GAP_IDX = {"g0": 0, "g1": 1, "g2": 2}
GAP_RANK = {"g1": 0, "g0": 2, "g2": 3}

BASE_TOKS_B = {
    "s3": ((0, 0), None, (1, 2), (5, 6), None, (3, 4), None),
    "s8": ((0, 1), None, (2, 3), (5, 6), None, (4, 4), None),
    "s9": ((0, 1), None, (2, 2), (5, 6), None, (3, 4), None),
}
BASE_TOKS_S = {
    "s3": ((0, 0), None, (1, 2), (5, 5), None, (3, 4), None),
    "s8": ((0, 1), None, (2, 3), (5, 5), None, (4, 4), None),
    "s9": ((0, 1), None, (2, 2), (5, 5), None, (3, 4), None),
}
BASE_EDGES = {
    "s3": ((0, 2), (0, 4)),
    "s8": ((0, 3), (1, 4)),
    "s9": ((0, 4), (1, 2)),
}
ML_OF = {"s3": 3, "s8": 4, "s9": 3}
MR_OF = {"s3": 1, "s8": 2, "s9": 2}


def insert_one_in_gap(toks: tuple, g: str, t) -> tuple:
    return replace_nth_gap((None, t, None), GAP_IDX[g], toks)


def insert_two_in_gap(toks: tuple, g: str, t1, t2) -> tuple:
    return replace_nth_gap((None, t1, None, t2, None), GAP_IDX[g], toks)


def insert_two_diff_gaps(toks: tuple, ga: str, gb: str, ta, tb) -> tuple:
    if GAP_IDX[ga] < GAP_IDX[gb]:
        return insert_one_in_gap(insert_one_in_gap(toks, gb, tb), ga, ta)
    else:
        return insert_one_in_gap(insert_one_in_gap(toks, ga, ta), gb, tb)


@dataclass
class RootEntry:
    name: str          # Lean identifier suffix, e.g. `sec1_s3_g0`
    root_expr: str     # Lean `RootId` expression, e.g. `.sec1 .s3 .g0`
    state: SymState
    json_group: str    # "empty_Y" | "section_1" | "section_6_7" | "section_3_8_9"
    json_bucket: str   # e.g. "3", "3-1", "3-6", ...
    module: str        # Target Lean module under `Cert/`


def enumerate_all_204_roots() -> list[RootEntry]:
    sec_num = {"s3": "3", "s8": "8", "s9": "9"}
    entries: list[RootEntry] = []

    # 1. emptyY (3)
    for sec in ("s3", "s8", "s9"):
        sn = sec_num[sec]
        if sec == "s3":
            st = SymState(((0, 0), None, (1, 2), (3, 4), None), ((0, 2), (0, 4)), False, 5)
        elif sec == "s8":
            st = SymState(((0, 1), None, (2, 3), (4, 4), None), ((0, 3), (1, 4)), False, 5)
        else:
            st = SymState(((0, 1), None, (2, 2), (3, 4), None), ((0, 4), (1, 2)), False, 5)
        entries.append(RootEntry(f"emptyY_{sec}", f".emptyY .{sec}", st, "empty_Y", sn, "EmptyY"))

    # 2. sec1 (9)
    for sec in ("s3", "s8", "s9"):
        sn = sec_num[sec]
        for g in ("g0", "g1", "g2"):
            st = SymState(
                insert_one_in_gap(BASE_TOKS_S[sec], g, (7, 7)),
                (norm_edge(5, 7),) + BASE_EDGES[sec], False, 8
            )
            entries.append(RootEntry(f"sec1_{sec}_{g}", f".sec1 .{sec} .{g}", st, "section_1", f"{sn}-1", f"Sec1_{sn}{g}"))

    # 3. sec6 (66)
    for sec in ("s3", "s8", "s9"):
        sn = sec_num[sec]
        # sec6SameM
        st = SymState(BASE_TOKS_B[sec], (norm_edge(5, MR_OF[sec]), norm_edge(6, ML_OF[sec])) + BASE_EDGES[sec], False, 7)
        entries.append(RootEntry(f"sec6SameM_{sec}", f".sec6SameM .{sec}", st, "section_6_7", f"{sn}-6", "Sec67"))
        # sec6SameBlk
        for g in ("g0", "g1", "g2"):
            blk = (7, 9) if g == "g0" else (9, 7)
            st = SymState(insert_one_in_gap(BASE_TOKS_B[sec], g, blk), (norm_edge(5, 7), norm_edge(6, 9)) + BASE_EDGES[sec], False, 10)
            entries.append(RootEntry(f"sec6SameBlk_{sec}_{g}", f".sec6SameBlk .{sec} .{g}", st, "section_6_7", f"{sn}-6", "Sec67"))
        # sec6H_mR
        for kg in ("g0", "g1", "g2"):
            kb = (10, 9) if kg == "g0" else (9, 10)
            st = SymState(insert_one_in_gap(BASE_TOKS_B[sec], kg, kb), (norm_edge(5, MR_OF[sec]), norm_edge(6, 9)) + BASE_EDGES[sec], False, 11)
            entries.append(RootEntry(f"sec6H_mR_{sec}_{kg}", f".sec6H_mR .{sec} .{kg}", st, "section_6_7", f"{sn}-6", "Sec67"))
        # sec6K_mL
        for hg in ("g0", "g1", "g2"):
            hb = (7, 8) if hg == "g0" else (8, 7)
            st = SymState(insert_one_in_gap(BASE_TOKS_B[sec], hg, hb), (norm_edge(5, 7), norm_edge(6, ML_OF[sec])) + BASE_EDGES[sec], False, 9)
            entries.append(RootEntry(f"sec6K_mL_{sec}_{hg}", f".sec6K_mL .{sec} .{hg}", st, "section_6_7", f"{sn}-6", "Sec67"))
        # sec6DiffGap
        for hg in ("g0", "g1", "g2"):
            for kg in ("g0", "g1", "g2"):
                if hg == kg:
                    continue
                hb = (7, 8) if hg == "g0" else (8, 7)
                kb = (10, 9) if kg == "g0" else (9, 10)
                st = SymState(insert_two_diff_gaps(BASE_TOKS_B[sec], hg, kg, hb, kb), (norm_edge(5, 7), norm_edge(6, 9)) + BASE_EDGES[sec], False, 11)
                entries.append(RootEntry(f"sec6DiffGap_{sec}_{hg}_{kg}", f".sec6DiffGap .{sec} .{hg} .{kg} (by decide)", st, "section_6_7", f"{sn}-6", "Sec67"))
        # sec6SameGapTwo
        for g in ("g0", "g1", "g2"):
            for ord_b in (True, False):
                hb = (7, 8) if g == "g0" else (8, 7)
                kb = (10, 9) if g == "g0" else (9, 10)
                b1, b2 = (hb, kb) if ord_b else (kb, hb)
                os = "true" if ord_b else "false"
                st = SymState(insert_two_in_gap(BASE_TOKS_B[sec], g, b1, b2), (norm_edge(5, 7), norm_edge(6, 9)) + BASE_EDGES[sec], False, 11)
                entries.append(RootEntry(f"sec6SameGapTwo_{sec}_{g}_{os}", f".sec6SameGapTwo .{sec} .{g} {os}", st, "section_6_7", f"{sn}-6", "Sec67"))

    # 4. sec7 (54)
    for sec in ("s3", "s8", "s9"):
        sn = sec_num[sec]
        for kg in ("g0", "g1", "g2"):
            kb = (9, 10) if kg == "g0" else (10, 9)
            st = SymState(insert_one_in_gap(BASE_TOKS_B[sec], kg, kb), (norm_edge(5, MR_OF[sec]), norm_edge(6, 9)) + BASE_EDGES[sec], False, 11)
            entries.append(RootEntry(f"sec7H_mR_{sec}_{kg}", f".sec7H_mR .{sec} .{kg}", st, "section_6_7", f"{sn}-7", "Sec67"))
        for hg in ("g0", "g1", "g2"):
            hb = (7, 8) if hg == "g0" else (8, 7)
            st = SymState(insert_one_in_gap(BASE_TOKS_B[sec], hg, hb), (norm_edge(5, 7), norm_edge(6, MR_OF[sec])) + BASE_EDGES[sec], False, 9)
            entries.append(RootEntry(f"sec7K_mR_{sec}_{hg}", f".sec7K_mR .{sec} .{hg}", st, "section_6_7", f"{sn}-7", "Sec67"))
        for hg in ("g0", "g1", "g2"):
            for kg in ("g0", "g1", "g2"):
                if hg == kg:
                    continue
                hb = (7, 8) if hg == "g0" else (8, 7)
                kb = (9, 10) if kg == "g0" else (10, 9)
                st = SymState(insert_two_diff_gaps(BASE_TOKS_B[sec], hg, kg, hb, kb), (norm_edge(5, 7), norm_edge(6, 9)) + BASE_EDGES[sec], False, 11)
                entries.append(RootEntry(f"sec7DiffGap_{sec}_{hg}_{kg}", f".sec7DiffGap .{sec} .{hg} .{kg} (by decide)", st, "section_6_7", f"{sn}-7", "Sec67"))
        for g in ("g0", "g1", "g2"):
            for ord_b in (True, False):
                hb = (7, 8) if g == "g0" else (8, 7)
                kb = (9, 10) if g == "g0" else (10, 9)
                b1, b2 = (hb, kb) if ord_b else (kb, hb)
                os = "true" if ord_b else "false"
                st = SymState(insert_two_in_gap(BASE_TOKS_B[sec], g, b1, b2), (norm_edge(5, 7), norm_edge(6, 9)) + BASE_EDGES[sec], False, 11)
                entries.append(RootEntry(f"sec7SameGapTwo_{sec}_{g}_{os}", f".sec7SameGapTwo .{sec} .{g} {os}", st, "section_6_7", f"{sn}-7", "Sec67"))

    # 5. sec3 (27)
    for sec in ("s3", "s8", "s9"):
        sn = sec_num[sec]
        mod = f"Sec389_{sn}"
        for jg in ("g0", "g1", "g2"):
            jb = (9, 10) if jg == "g0" else (10, 9)
            st = SymState(insert_one_in_gap(BASE_TOKS_S[sec], jg, jb), (norm_edge(5, MR_OF[sec]), norm_edge(5, 9)) + BASE_EDGES[sec], False, 11)
            entries.append(RootEntry(f"sec3One_mR_{sec}_{jg}", f".sec3One_mR .{sec} .{jg}", st, "section_3_8_9", f"{sn}-3", mod))
        for hg in ("g0", "g1", "g2"):
            for jg in ("g0", "g1", "g2"):
                if GAP_IDX[hg] >= GAP_IDX[jg]:
                    continue
                hb = (7, 8) if hg == "g0" else (8, 7)
                jb = (9, 10) if jg == "g0" else (10, 9)
                st = SymState(insert_two_diff_gaps(BASE_TOKS_S[sec], hg, jg, hb, jb), (norm_edge(5, 7), norm_edge(5, 9)) + BASE_EDGES[sec], False, 11)
                entries.append(RootEntry(f"sec3DiffGap_{sec}_{hg}_{jg}", f".sec3DiffGap .{sec} .{hg} .{jg} (by decide)", st, "section_3_8_9", f"{sn}-3", mod))
        for g in ("g0", "g1", "g2"):
            hb = (7, 8) if g == "g0" else (8, 7)
            jb = (9, 10) if g == "g0" else (10, 9)
            st = SymState(insert_two_in_gap(BASE_TOKS_S[sec], g, hb, jb), (norm_edge(5, 7), norm_edge(5, 9)) + BASE_EDGES[sec], False, 11)
            entries.append(RootEntry(f"sec3SameGapTwo_{sec}_{g}", f".sec3SameGapTwo .{sec} .{g}", st, "section_3_8_9", f"{sn}-3", mod))

    # 6. sec8 (24)
    for sec in ("s3", "s8", "s9"):
        sn = sec_num[sec]
        mod = f"Sec389_{sn}"
        for kg, pf in (("g0", "Or.inl rfl"), ("g2", "Or.inr rfl")):
            st = SymState(insert_one_in_gap(BASE_TOKS_B[sec], kg, (9, 9)), (norm_edge(5, MR_OF[sec]), norm_edge(6, 9)) + BASE_EDGES[sec], False, 10)
            entries.append(RootEntry(f"sec8H_mR_{sec}_{kg}", f".sec8H_mR .{sec} .{kg} ({pf})", st, "section_3_8_9", f"{sn}-8", mod))
        for hg in ("g0", "g1", "g2"):
            for kg in ("g0", "g1", "g2"):
                if GAP_RANK[hg] >= GAP_RANK[kg]:
                    continue
                hb = (7, 8) if hg == "g0" else (8, 7)
                st = SymState(insert_two_diff_gaps(BASE_TOKS_B[sec], hg, kg, hb, (9, 9)), (norm_edge(5, 7), norm_edge(6, 9)) + BASE_EDGES[sec], False, 10)
                entries.append(RootEntry(f"sec8DiffGap_{sec}_{hg}_{kg}", f".sec8DiffGap .{sec} .{hg} .{kg} (by decide)", st, "section_3_8_9", f"{sn}-8", mod))
        for g in ("g0", "g1", "g2"):
            if g == "g0":
                t1, t2 = (9, 9), (7, 8)
            else:
                t1, t2 = (8, 7), (9, 9)
            st = SymState(insert_two_in_gap(BASE_TOKS_B[sec], g, t1, t2), (norm_edge(5, 7), norm_edge(6, 9)) + BASE_EDGES[sec], False, 10)
            entries.append(RootEntry(f"sec8SameGap_{sec}_{g}", f".sec8SameGap .{sec} .{g}", st, "section_3_8_9", f"{sn}-8", mod))

    # 7. sec9 (21)
    for sec in ("s3", "s8", "s9"):
        sn = sec_num[sec]
        mod = f"Sec389_{sn}"
        st = SymState(insert_one_in_gap(BASE_TOKS_B[sec], "g1", (9, 9)), (norm_edge(5, MR_OF[sec]), norm_edge(6, 9)) + BASE_EDGES[sec], False, 10)
        entries.append(RootEntry(f"sec9H_mR_{sec}", f".sec9H_mR .{sec}", st, "section_3_8_9", f"{sn}-9", mod))
        for hg in ("g0", "g1", "g2"):
            for kg in ("g0", "g1", "g2"):
                if GAP_RANK[kg] >= GAP_RANK[hg]:
                    continue
                hb = (7, 8) if hg == "g0" else (8, 7)
                st = SymState(insert_two_diff_gaps(BASE_TOKS_B[sec], hg, kg, hb, (9, 9)), (norm_edge(5, 7), norm_edge(6, 9)) + BASE_EDGES[sec], False, 10)
                entries.append(RootEntry(f"sec9DiffGap_{sec}_{hg}_{kg}", f".sec9DiffGap .{sec} .{hg} .{kg} (by decide)", st, "section_3_8_9", f"{sn}-9", mod))
        for g in ("g0", "g1", "g2"):
            if g == "g0":
                t1, t2 = (7, 8), (9, 9)
            else:
                t1, t2 = (9, 9), (8, 7)
            st = SymState(insert_two_in_gap(BASE_TOKS_B[sec], g, t1, t2), (norm_edge(5, 7), norm_edge(6, 9)) + BASE_EDGES[sec], False, 10)
            entries.append(RootEntry(f"sec9SameGap_{sec}_{g}", f".sec9SameGap .{sec} .{g}", st, "section_3_8_9", f"{sn}-9", mod))

    assert len(entries) == 204, f"Expected 204 RootIds, got {len(entries)}"
    return entries


# ---------------------------------------------------------------------------
# AST for Lean `CertTree` + exact leaf counting + compositional codegen
# ---------------------------------------------------------------------------

def replay_leaf_chain(st: SymState, cuts: list[int]) -> tuple[int, int, int, list[int]]:
    """Exact mirror of `replayChain` / `livePhi` / `liveRuns` on `st`'s own IDs."""
    live = []
    gid = 0
    for t in st.tokens:
        if t is None:
            live.append(("gap", gid))
            gid += 1
        elif t[0] == t[1]:
            live.append(("run", t[0], t[0], [t[0]]))
        else:
            live.append(("run", t[0], t[1], [t[0], t[1]]))

    def phi_of(seq) -> int:
        return sum(A_WEIGHT if o[1] == o[2] else B_WEIGHT for o in seq if o[0] == "run")

    init_phi = phi_of(live)
    for cut in cuts:
        assert 1 <= cut <= len(live)
        pref = []
        for o in reversed(live[:cut]):
            if o[0] == "gap":
                pref.append(o)
            else:
                pref.append(("run", o[2], o[1], list(reversed(o[3]))))
        seq = pref + live[cut:]
        collapsed = []
        for o in seq:
            if collapsed and collapsed[-1][0] == "run" and o[0] == "run" and has_edge(st.edges, collapsed[-1][2], o[1]):
                prev = collapsed[-1]
                collapsed[-1] = ("run", prev[1], o[2], prev[3] + o[3])
            else:
                collapsed.append(o)
        live = collapsed

    runs = [o for o in live if o[0] == "run"]
    fin_phi = phi_of(live)
    slack = init_phi - (C_WEIGHT * len(cuts) + fin_phi)
    chain = runs[0][3] if runs else []
    return len(runs), slack, init_phi, chain


def signed_pieces_for_break(no_gap_toks: tuple, cyc_order: list[int], break_idx: int) -> tuple[tuple[int, int], ...]:
    L = len(cyc_order)
    lin = cyc_order[break_idx:] + cyc_order[:break_idx]
    pos_in_lin = {ep: i for i, ep in enumerate(lin)}
    raw_pieces = []
    for l, r in no_gap_toks:
        if l == r:
            raw_pieces.append((pos_in_lin[l], 0))
        else:
            pl, pr = pos_in_lin[l], pos_in_lin[r]
            if pr == pl + 1:
                raw_pieces.append((pl, 1))
            elif pl == pr + 1:
                raw_pieces.append((pr, -1))
            elif pl == L - 1 and pr == 0:
                raw_pieces.append((L - 1, 1))
                raw_pieces.append((0, 1))
            elif pl == 0 and pr == L - 1:
                raw_pieces.append((0, -1))
                raw_pieces.append((L - 1, -1))
            else:
                raise ValueError(f"Non-adjacent block endpoints {(l, r)} at {(pl, pr)} of {L}")
    keys_sorted = sorted(k for k, _ in raw_pieces)
    assert len(set(keys_sorted)) == len(keys_sorted)
    rk_map = {k: i for i, k in enumerate(keys_sorted)}
    return tuple((rk_map[k], s) for k, s in raw_pieces)


@dataclass
class LTree:
    kind: str  # "leaf" | "smartLeaf" | "impossibleAdjacent" | "impossibleCycle" | "terminal3Run" | "observe" | "gapPeek"
    state: SymState
    cuts: list[int] | None = None
    words: list[list[int]] | None = None
    ep: int | None = None
    children: list[LTree] | None = None
    g_idx: int | None = None
    side: str | None = None
    e_tree: LTree | None = None
    b_tree: LTree | None = None
    s_tree: LTree | None = None
    leaves: int = 1


def build_ltree(st: SymState, node: dict, finish_patterns: dict[str, list[int]], stats: dict[str, int]) -> LTree:
    kind = node["kind"]
    if kind == "leaf":
        cuts = list(node["cuts"])
        n_fin, slack, init_phi, chain = replay_leaf_chain(st, cuts)
        if n_fin == 1 and slack < 6:
            no_gap = strip_gaps(st.tokens)
            full_edges = (norm_edge(chain[0], chain[-1]),) + st.edges
            if not has_adjacent_edge_aux(full_edges, no_gap):
                words: list[list[int]] = []
                max_f = (init_phi + 9) // C_WEIGHT
                for cyc_ord in (chain, list(reversed(chain))):
                    for brk in range(len(cyc_ord)):
                        sp = signed_pieces_for_break(no_gap, cyc_ord, brk)
                        pkey = json.dumps([[r, s] for r, s in sp], separators=(",", ":"))
                        assert pkey in finish_patterns, f"Missing finish word for {pkey}"
                        w = list(finish_patterns[pkey])
                        assert len(w) <= max_f, f"Word too long for {pkey}: {len(w)} > {max_f}"
                        words.append(w)
                stats["smart_leaves"] += 1
                stats["smart_words"] += len(words)
                return LTree("smartLeaf", st, cuts=cuts, words=words, leaves=SMART_LEAF_WEIGHT)
        return LTree("leaf", st, cuts=cuts, leaves=1)
    if kind == "impossible_adjacent":
        assert has_adjacent_edge_aux(st.edges, st.tokens)
        return LTree("impossibleAdjacent", st, leaves=1)
    if kind == "terminal_3run_n5":
        return LTree("terminal3Run", st, leaves=1)
    if kind == "observe":
        _, _, inv = canonicalize_with_map(st)
        lean_ep = inv[node["endpoint"]]
        kids = expand_endpoint(st, lean_ep)
        outcomes = node["children"]
        child_trees = []
        tot_leaves = 0
        for cst in kids:
            ckey, _, _ = canonicalize_with_map(cst)
            assert ckey in outcomes, f"Missing outcome key {ckey} for ep={lean_ep} in {st}"
            ct = build_ltree(cst, outcomes[ckey], finish_patterns, stats)
            child_trees.append(ct)
            tot_leaves += ct.leaves
        return LTree("observe", st, ep=lean_ep, children=child_trees, leaves=tot_leaves)
    if kind == "gap_peek":
        g_idx = node["gap_index"]
        side = node["side"]
        st_e, st_b, st_s = gap_peek(st, g_idx, side)
        te = build_ltree(st_e, node["empty"], finish_patterns, stats)
        tb = build_ltree(st_b, node["block"], finish_patterns, stats)
        ts = build_ltree(st_s, node["singleton"], finish_patterns, stats)
        return LTree("gapPeek", st, g_idx=g_idx, side=side, e_tree=te, b_tree=tb, s_tree=ts,
                     leaves=te.leaves + tb.leaves + ts.leaves)
    raise ValueError(f"Unknown node kind: {kind}")


def fmt_tok(t) -> str:
    if t is None:
        return ".gap"
    if t[0] == t[1]:
        return f".sing {t[0]}"
    return f".blk {t[0]} {t[1]}"


def fmt_state(st: SymState) -> str:
    toks = ", ".join(fmt_tok(t) for t in st.tokens)
    edgs = ", ".join(f"({u}, {v})" for u, v in st.edges)
    cyc = "true" if st.cycle else "false"
    return f"⟨[{toks}], [{edgs}], {cyc}, {st.next_id}⟩"


def fmt_tree_inline(tr: LTree) -> str:
    if tr.kind == "leaf":
        cs = ", ".join(str(c) for c in tr.cuts)
        return f".leaf [{cs}]"
    if tr.kind == "smartLeaf":
        cs = ", ".join(str(c) for c in tr.cuts)
        ws = ", ".join("[" + ", ".join(str(k) for k in w) + "]" for w in tr.words)
        return f".smartLeaf [{cs}] [{ws}]"
    if tr.kind == "impossibleAdjacent":
        return ".impossibleAdjacent"
    if tr.kind == "impossibleCycle":
        return ".impossibleCycle"
    if tr.kind == "terminal3Run":
        return ".terminal3Run"
    if tr.kind == "observe":
        cs = ", ".join(fmt_tree_inline(c) for c in tr.children)
        return f".observe {tr.ep} [{cs}]"
    if tr.kind == "gapPeek":
        sd = ".top" if tr.side == "top" else ".bot"
        return f".gapPeek {tr.g_idx} {sd} ({fmt_tree_inline(tr.e_tree)}) ({fmt_tree_inline(tr.b_tree)}) ({fmt_tree_inline(tr.s_tree)})"
    raise ValueError(tr.kind)


class ModuleEmitter:
    def __init__(self, mod_name: str):
        self.mod_name = mod_name
        self.lines: list[str] = [
            "import PancakeProof.RootStates",
            "",
            f"/-! Auto-generated kernel-verified certificate module `PancakeProof.Cert.{mod_name}`.",
            "    Generated by `scripts/export_lean_cert.py` from `certificates/standalone_13_8_certificate.json`.",
            "    Every theorem is checked directly by Lean 4's kernel (`rfl` + compositional lemmas). -/",
            "",
            "namespace Pancake.Proof.Cert",
            "",
        ]
        self.counter = 0

    def _emit_sub(self, prefix: str, tr: LTree, state_expr: str | None = None,
                  public_names: tuple[str, str] | None = None) -> tuple[str, str]:
        """Emit `(def_name, thm_name)` proving `checkTree <state> <def_name> = true`."""
        if public_names is not None:
            tname, pname = public_names
            vis = ""
        else:
            self.counter += 1
            tname = f"{prefix}_t{self.counter}"
            pname = f"{prefix}_p{self.counter}"
            vis = "private "

        st_str = state_expr if state_expr is not None else fmt_state(tr.state)

        if tr.leaves <= MAX_RFL_LEAVES or tr.kind in ("leaf", "smartLeaf", "impossibleAdjacent", "impossibleCycle", "terminal3Run"):
            self.lines.append(f"{vis}def {tname} : CertTree :=")
            self.lines.append(f"  {fmt_tree_inline(tr)}")
            self.lines.append(f"{vis}theorem {pname} : checkTree ({st_str}) {tname} = true := rfl")
            self.lines.append("")
            return tname, pname

        if tr.kind == "observe":
            child_pairs = [self._emit_sub(prefix, ch) for ch in tr.children]
            t_list = ", ".join(tn for tn, _ in child_pairs)
            kids_list = ", ".join(fmt_state(ch.state) for ch in tr.children)
            proof_chain = "checkTreeList_nil"
            for _, pn in reversed(child_pairs):
                proof_chain = f"(checkTreeList_cons {pn} {proof_chain})"
            self.lines.append(f"{vis}def {tname} : CertTree := .observe {tr.ep} [{t_list}]")
            self.lines.append(f"{vis}theorem {pname} : checkTree ({st_str}) {tname} = true :=")
            self.lines.append(f"  checkTree_observe_of rfl rfl (kids := [{kids_list}]) rfl")
            self.lines.append(f"    {proof_chain}")
            self.lines.append("")
            return tname, pname

        if tr.kind == "gapPeek":
            te, pe = self._emit_sub(prefix, tr.e_tree)
            tb, pb = self._emit_sub(prefix, tr.b_tree)
            ts, ps = self._emit_sub(prefix, tr.s_tree)
            sd = ".top" if tr.side == "top" else ".bot"
            self.lines.append(f"{vis}def {tname} : CertTree := .gapPeek {tr.g_idx} {sd} {te} {tb} {ts}")
            self.lines.append(f"{vis}theorem {pname} : checkTree ({st_str}) {tname} = true :=")
            self.lines.append(
                f"  checkTree_gapPeek_of (stE := {fmt_state(tr.e_tree.state)}) "
                f"(stB := {fmt_state(tr.b_tree.state)}) "
                f"(stS := {fmt_state(tr.s_tree.state)}) rfl {pe} {pb} {ps}"
            )
            self.lines.append("")
            return tname, pname

        raise ValueError(tr.kind)

    def emit_root(self, entry: RootEntry, tr: LTree):
        self._emit_sub(
            entry.name,
            tr,
            state_expr=f"rootState ({entry.root_expr})",
            public_names=(f"tree_{entry.name}", f"checked_{entry.name}"),
        )

    def finish(self) -> str:
        self.lines.append("end Pancake.Proof.Cert")
        self.lines.append("")
        return "\n".join(self.lines)


def emit_split_huge_root(entry: RootEntry, tr: LTree, mod_a: str, mod_b: str) -> tuple[str, str, str]:
    """Split a very large root tree across two parallel child modules `mod_a` and `mod_b`
    plus a tiny parent module `entry.module`."""
    em_a = ModuleEmitter(mod_a)
    em_b = ModuleEmitter(mod_b)
    parent_lines = [
        f"import PancakeProof.Cert.{mod_a}",
        f"import PancakeProof.Cert.{mod_b}",
        "",
        f"/-! Auto-generated parent module `PancakeProof.Cert.{entry.module}` combining split subtrees. -/",
        "",
        "namespace Pancake.Proof.Cert",
        "",
    ]

    if tr.kind == "observe":
        assert tr.children
        half = tr.leaves // 2
        acc = 0
        split_idx = 0
        for i, ch in enumerate(tr.children):
            acc += ch.leaves
            split_idx = i + 1
            if acc >= half:
                break
        child_refs: list[tuple[str, str, SymState]] = []
        for i, ch in enumerate(tr.children):
            em = em_a if i < split_idx else em_b
            tn, pn = em._emit_sub(f"{entry.name}_c{i}", ch, public_names=(f"{entry.name}_ct{i}", f"{entry.name}_cp{i}"))
            child_refs.append((tn, pn, ch.state))
        t_list = ", ".join(tn for tn, _, _ in child_refs)
        kids_list = ", ".join(fmt_state(st) for _, _, st in child_refs)
        proof_chain = "checkTreeList_nil"
        for _, pn, _ in reversed(child_refs):
            proof_chain = f"(checkTreeList_cons {pn} {proof_chain})"
        parent_lines.append(f"def tree_{entry.name} : CertTree := .observe {tr.ep} [{t_list}]")
        parent_lines.append(f"theorem checked_{entry.name} : checkTree (rootState ({entry.root_expr})) tree_{entry.name} = true :=")
        parent_lines.append(f"  checkTree_observe_of rfl rfl (kids := [{kids_list}]) rfl")
        parent_lines.append(f"    {proof_chain}")
    elif tr.kind == "gapPeek":
        # Put `empty` + `singleton` in `mod_a`, `block` in `mod_b` (or balance greedily)
        branches = [("e", tr.e_tree), ("b", tr.b_tree), ("s", tr.s_tree)]
        a_leaves, b_leaves = 0, 0
        refs: dict[str, tuple[str, str]] = {}
        for tag, br in sorted(branches, key=lambda x: -x[1].leaves):
            if a_leaves <= b_leaves:
                tn, pn = em_a._emit_sub(f"{entry.name}_{tag}", br, public_names=(f"{entry.name}_t{tag}", f"{entry.name}_p{tag}"))
                a_leaves += br.leaves
            else:
                tn, pn = em_b._emit_sub(f"{entry.name}_{tag}", br, public_names=(f"{entry.name}_t{tag}", f"{entry.name}_p{tag}"))
                b_leaves += br.leaves
            refs[tag] = (tn, pn)
        te, pe = refs["e"]
        tb, pb = refs["b"]
        ts, ps = refs["s"]
        sd = ".top" if tr.side == "top" else ".bot"
        parent_lines.append(f"def tree_{entry.name} : CertTree := .gapPeek {tr.g_idx} {sd} {te} {tb} {ts}")
        parent_lines.append(f"theorem checked_{entry.name} : checkTree (rootState ({entry.root_expr})) tree_{entry.name} = true :=")
        parent_lines.append(
            f"  checkTree_gapPeek_of (stE := {fmt_state(tr.e_tree.state)}) "
            f"(stB := {fmt_state(tr.b_tree.state)}) "
            f"(stS := {fmt_state(tr.s_tree.state)}) rfl {pe} {pb} {ps}"
        )
    else:
        raise ValueError(f"Unexpected root kind for huge tree: {tr.kind}")

    parent_lines.append("")
    parent_lines.append("end Pancake.Proof.Cert")
    parent_lines.append("")
    return em_a.finish(), em_b.finish(), "\n".join(parent_lines)


def generate_cert_index(entries: list[RootEntry], modules: list[str]) -> str:
    lines = [f"import PancakeProof.Cert.{m}" for m in modules]
    lines += [
        "",
        "/-!",
        "Master certificate index binding all 204 `RootId` prestates to their",
        "kernel-verified decision trees (`rootTree_checked`).",
        "-/",
        "",
        "namespace Pancake.Proof",
        "",
        "open Pancake.Proof.Cert",
        "",
        "def rootTree : RootId → CertTree",
    ]

    # Map entries by pattern
    by_name = {e.name: e for e in entries}

    def add_arm(pat: str, name: str):
        lines.append(f"  | {pat} => tree_{name}")

    def add_pf_arm(pat: str, name: str):
        pf_lines.append(f"  | {pat} => checked_{name}")

    pf_lines = [
        "",
        "/-- Kernel-checked proof that ALL 204 root prestates pass `checkTree`! -/",
        "theorem rootTree_checked (id : RootId) : checkTree (rootState id) (rootTree id) = true := by",
        "  cases id with",
    ]

    # Helper to generate exhaustive match arms in the exact order of `RootId` constructors
    for sec in ("s3", "s8", "s9"):
        add_arm(f".emptyY .{sec}", f"emptyY_{sec}")
    for sec in ("s3", "s8", "s9"):
        for g in ("g0", "g1", "g2"):
            add_arm(f".sec1 .{sec} .{g}", f"sec1_{sec}_{g}")
    for sec in ("s3", "s8", "s9"):
        add_arm(f".sec6SameM .{sec}", f"sec6SameM_{sec}")
    for sec in ("s3", "s8", "s9"):
        for g in ("g0", "g1", "g2"):
            add_arm(f".sec6SameBlk .{sec} .{g}", f"sec6SameBlk_{sec}_{g}")
    for sec in ("s3", "s8", "s9"):
        for kg in ("g0", "g1", "g2"):
            add_arm(f".sec6H_mR .{sec} .{kg}", f"sec6H_mR_{sec}_{kg}")
    for sec in ("s3", "s8", "s9"):
        for hg in ("g0", "g1", "g2"):
            add_arm(f".sec6K_mL .{sec} .{hg}", f"sec6K_mL_{sec}_{hg}")
    for sec in ("s3", "s8", "s9"):
        for hg in ("g0", "g1", "g2"):
            for kg in ("g0", "g1", "g2"):
                if hg == kg:
                    lines.append(f"  | .sec6DiffGap .{sec} .{hg} .{kg} hne => False.elim (hne rfl)")
                else:
                    add_arm(f".sec6DiffGap .{sec} .{hg} .{kg} _", f"sec6DiffGap_{sec}_{hg}_{kg}")
    for sec in ("s3", "s8", "s9"):
        for g in ("g0", "g1", "g2"):
            for os in ("true", "false"):
                add_arm(f".sec6SameGapTwo .{sec} .{g} {os}", f"sec6SameGapTwo_{sec}_{g}_{os}")
    for sec in ("s3", "s8", "s9"):
        for kg in ("g0", "g1", "g2"):
            add_arm(f".sec7H_mR .{sec} .{kg}", f"sec7H_mR_{sec}_{kg}")
    for sec in ("s3", "s8", "s9"):
        for hg in ("g0", "g1", "g2"):
            add_arm(f".sec7K_mR .{sec} .{hg}", f"sec7K_mR_{sec}_{hg}")
    for sec in ("s3", "s8", "s9"):
        for hg in ("g0", "g1", "g2"):
            for kg in ("g0", "g1", "g2"):
                if hg == kg:
                    lines.append(f"  | .sec7DiffGap .{sec} .{hg} .{kg} hne => False.elim (hne rfl)")
                else:
                    add_arm(f".sec7DiffGap .{sec} .{hg} .{kg} _", f"sec7DiffGap_{sec}_{hg}_{kg}")
    for sec in ("s3", "s8", "s9"):
        for g in ("g0", "g1", "g2"):
            for os in ("true", "false"):
                add_arm(f".sec7SameGapTwo .{sec} .{g} {os}", f"sec7SameGapTwo_{sec}_{g}_{os}")
    for sec in ("s3", "s8", "s9"):
        for jg in ("g0", "g1", "g2"):
            add_arm(f".sec3One_mR .{sec} .{jg}", f"sec3One_mR_{sec}_{jg}")
    for sec in ("s3", "s8", "s9"):
        for hg in ("g0", "g1", "g2"):
            for jg in ("g0", "g1", "g2"):
                if GAP_IDX[hg] >= GAP_IDX[jg]:
                    lines.append(f"  | .sec3DiffGap .{sec} .{hg} .{jg} hlt => False.elim (by simp at hlt)")
                else:
                    add_arm(f".sec3DiffGap .{sec} .{hg} .{jg} _", f"sec3DiffGap_{sec}_{hg}_{jg}")
    for sec in ("s3", "s8", "s9"):
        for g in ("g0", "g1", "g2"):
            add_arm(f".sec3SameGapTwo .{sec} .{g}", f"sec3SameGapTwo_{sec}_{g}")
    for sec in ("s3", "s8", "s9"):
        add_arm(f".sec8H_mR .{sec} .g0 _", f"sec8H_mR_{sec}_g0")
        lines.append(f"  | .sec8H_mR .{sec} .g1 hk => False.elim (by rcases hk with h | h <;> cases h)")
        add_arm(f".sec8H_mR .{sec} .g2 _", f"sec8H_mR_{sec}_g2")
    for sec in ("s3", "s8", "s9"):
        for hg in ("g0", "g1", "g2"):
            for kg in ("g0", "g1", "g2"):
                if GAP_RANK[hg] >= GAP_RANK[kg]:
                    lines.append(f"  | .sec8DiffGap .{sec} .{hg} .{kg} hr => False.elim (by simp at hr)")
                else:
                    add_arm(f".sec8DiffGap .{sec} .{hg} .{kg} _", f"sec8DiffGap_{sec}_{hg}_{kg}")
    for sec in ("s3", "s8", "s9"):
        for g in ("g0", "g1", "g2"):
            add_arm(f".sec8SameGap .{sec} .{g}", f"sec8SameGap_{sec}_{g}")
    for sec in ("s3", "s8", "s9"):
        add_arm(f".sec9H_mR .{sec}", f"sec9H_mR_{sec}")
    for sec in ("s3", "s8", "s9"):
        for hg in ("g0", "g1", "g2"):
            for kg in ("g0", "g1", "g2"):
                if GAP_RANK[kg] >= GAP_RANK[hg]:
                    lines.append(f"  | .sec9DiffGap .{sec} .{hg} .{kg} hr => False.elim (by simp at hr)")
                else:
                    add_arm(f".sec9DiffGap .{sec} .{hg} .{kg} _", f"sec9DiffGap_{sec}_{hg}_{kg}")
    for sec in ("s3", "s8", "s9"):
        for g in ("g0", "g1", "g2"):
            add_arm(f".sec9SameGap .{sec} .{g}", f"sec9SameGap_{sec}_{g}")

    # Build proof via `cases` matching each constructor cleanly
    pf_lines = [
        "",
        "/-- Kernel-checked proof that ALL 204 root prestates pass `checkTree`! -/",
        "theorem rootTree_checked (id : RootId) : checkTree (rootState id) (rootTree id) = true := by",
        "  match id with",
    ]
    for sec in ("s3", "s8", "s9"):
        pf_lines.append(f"  | .emptyY .{sec} => exact checked_emptyY_{sec}")
    for sec in ("s3", "s8", "s9"):
        for g in ("g0", "g1", "g2"):
            pf_lines.append(f"  | .sec1 .{sec} .{g} => exact checked_sec1_{sec}_{g}")
    for sec in ("s3", "s8", "s9"):
        pf_lines.append(f"  | .sec6SameM .{sec} => exact checked_sec6SameM_{sec}")
    for sec in ("s3", "s8", "s9"):
        for g in ("g0", "g1", "g2"):
            pf_lines.append(f"  | .sec6SameBlk .{sec} .{g} => exact checked_sec6SameBlk_{sec}_{g}")
    for sec in ("s3", "s8", "s9"):
        for kg in ("g0", "g1", "g2"):
            pf_lines.append(f"  | .sec6H_mR .{sec} .{kg} => exact checked_sec6H_mR_{sec}_{kg}")
    for sec in ("s3", "s8", "s9"):
        for hg in ("g0", "g1", "g2"):
            pf_lines.append(f"  | .sec6K_mL .{sec} .{hg} => exact checked_sec6K_mL_{sec}_{hg}")
    for sec in ("s3", "s8", "s9"):
        for hg in ("g0", "g1", "g2"):
            for kg in ("g0", "g1", "g2"):
                if hg == kg:
                    pf_lines.append(f"  | .sec6DiffGap .{sec} .{hg} .{kg} hne => exact False.elim (hne rfl)")
                else:
                    pf_lines.append(f"  | .sec6DiffGap .{sec} .{hg} .{kg} _ => exact checked_sec6DiffGap_{sec}_{hg}_{kg}")
    for sec in ("s3", "s8", "s9"):
        for g in ("g0", "g1", "g2"):
            for os in ("true", "false"):
                pf_lines.append(f"  | .sec6SameGapTwo .{sec} .{g} {os} => exact checked_sec6SameGapTwo_{sec}_{g}_{os}")
    for sec in ("s3", "s8", "s9"):
        for kg in ("g0", "g1", "g2"):
            pf_lines.append(f"  | .sec7H_mR .{sec} .{kg} => exact checked_sec7H_mR_{sec}_{kg}")
    for sec in ("s3", "s8", "s9"):
        for hg in ("g0", "g1", "g2"):
            pf_lines.append(f"  | .sec7K_mR .{sec} .{hg} => exact checked_sec7K_mR_{sec}_{hg}")
    for sec in ("s3", "s8", "s9"):
        for hg in ("g0", "g1", "g2"):
            for kg in ("g0", "g1", "g2"):
                if hg == kg:
                    pf_lines.append(f"  | .sec7DiffGap .{sec} .{hg} .{kg} hne => exact False.elim (hne rfl)")
                else:
                    pf_lines.append(f"  | .sec7DiffGap .{sec} .{hg} .{kg} _ => exact checked_sec7DiffGap_{sec}_{hg}_{kg}")
    for sec in ("s3", "s8", "s9"):
        for g in ("g0", "g1", "g2"):
            for os in ("true", "false"):
                pf_lines.append(f"  | .sec7SameGapTwo .{sec} .{g} {os} => exact checked_sec7SameGapTwo_{sec}_{g}_{os}")
    for sec in ("s3", "s8", "s9"):
        for jg in ("g0", "g1", "g2"):
            pf_lines.append(f"  | .sec3One_mR .{sec} .{jg} => exact checked_sec3One_mR_{sec}_{jg}")
    for sec in ("s3", "s8", "s9"):
        for hg in ("g0", "g1", "g2"):
            for jg in ("g0", "g1", "g2"):
                if GAP_IDX[hg] >= GAP_IDX[jg]:
                    pf_lines.append(f"  | .sec3DiffGap .{sec} .{hg} .{jg} hlt => exact False.elim (by simp at hlt)")
                else:
                    pf_lines.append(f"  | .sec3DiffGap .{sec} .{hg} .{jg} _ => exact checked_sec3DiffGap_{sec}_{hg}_{jg}")
    for sec in ("s3", "s8", "s9"):
        for g in ("g0", "g1", "g2"):
            pf_lines.append(f"  | .sec3SameGapTwo .{sec} .{g} => exact checked_sec3SameGapTwo_{sec}_{g}")
    for sec in ("s3", "s8", "s9"):
        pf_lines.append(f"  | .sec8H_mR .{sec} .g0 _ => exact checked_sec8H_mR_{sec}_g0")
        pf_lines.append(f"  | .sec8H_mR .{sec} .g1 hk => exact False.elim (by rcases hk with h | h <;> cases h)")
        pf_lines.append(f"  | .sec8H_mR .{sec} .g2 _ => exact checked_sec8H_mR_{sec}_g2")
    for sec in ("s3", "s8", "s9"):
        for hg in ("g0", "g1", "g2"):
            for kg in ("g0", "g1", "g2"):
                if GAP_RANK[hg] >= GAP_RANK[kg]:
                    pf_lines.append(f"  | .sec8DiffGap .{sec} .{hg} .{kg} hr => exact False.elim (by simp at hr)")
                else:
                    pf_lines.append(f"  | .sec8DiffGap .{sec} .{hg} .{kg} _ => exact checked_sec8DiffGap_{sec}_{hg}_{kg}")
    for sec in ("s3", "s8", "s9"):
        for g in ("g0", "g1", "g2"):
            pf_lines.append(f"  | .sec8SameGap .{sec} .{g} => exact checked_sec8SameGap_{sec}_{g}")
    for sec in ("s3", "s8", "s9"):
        pf_lines.append(f"  | .sec9H_mR .{sec} => exact checked_sec9H_mR_{sec}")
    for sec in ("s3", "s8", "s9"):
        for hg in ("g0", "g1", "g2"):
            for kg in ("g0", "g1", "g2"):
                if GAP_RANK[kg] >= GAP_RANK[hg]:
                    pf_lines.append(f"  | .sec9DiffGap .{sec} .{hg} .{kg} hr => exact False.elim (by simp at hr)")
                else:
                    pf_lines.append(f"  | .sec9DiffGap .{sec} .{hg} .{kg} _ => exact checked_sec9DiffGap_{sec}_{hg}_{kg}")
    for sec in ("s3", "s8", "s9"):
        for g in ("g0", "g1", "g2"):
            pf_lines.append(f"  | .sec9SameGap .{sec} .{g} => exact checked_sec9SameGap_{sec}_{g}")

    lines += pf_lines + ["", "end Pancake.Proof", ""]
    return "\n".join(lines)


def main() -> int:
    cert = json.loads(CERT_PATH.read_text())
    finish_cert = json.loads(FINISH_CERT_PATH.read_text())
    finish_patterns: dict[str, list[int]] = finish_cert["patterns"]
    entries = enumerate_all_204_roots()
    OUT_DIR.mkdir(parents=True, exist_ok=True)

    # Clean stale .lean files in OUT_DIR
    for old in OUT_DIR.glob("*.lean"):
        old.unlink()

    emitters: dict[str, ModuleEmitter] = {}
    top_modules: list[str] = []

    realizable_cnt = 0
    imp_adj_cnt = 0
    imp_cyc_cnt = 0
    total_weight = 0
    stats = {"smart_leaves": 0, "smart_words": 0}

    for entry in entries:
        key, _, _ = canonicalize_with_map(entry.state)
        if entry.json_group == "empty_Y":
            node = cert["empty_Y"][entry.json_bucket]
            tr = build_ltree(entry.state, node, finish_patterns, stats)
            realizable_cnt += 1
        else:
            bucket = cert[entry.json_group][entry.json_bucket]
            if key in bucket:
                raw = bucket[key]
                node = raw["tree"] if "tree" in raw else raw
                tr = build_ltree(entry.state, node, finish_patterns, stats)
                realizable_cnt += 1
            elif has_adjacent_edge_aux(entry.state.edges, entry.state.tokens):
                tr = LTree("impossibleAdjacent", entry.state, leaves=1)
                imp_adj_cnt += 1
            elif is_impossible_cycle(entry.state):
                tr = LTree("impossibleCycle", entry.state, leaves=1)
                imp_cyc_cnt += 1
            else:
                raise RuntimeError(f"RootId {entry.name} key {key} missing from JSON and not impossible!")

        total_weight += tr.leaves

        if tr.leaves > 400 and entry.module.startswith("Sec1_"):
            mod_a = f"{entry.module}A"
            mod_b = f"{entry.module}B"
            src_a, src_b, src_p = emit_split_huge_root(entry, tr, mod_a, mod_b)
            (OUT_DIR / f"{mod_a}.lean").write_text(src_a)
            (OUT_DIR / f"{mod_b}.lean").write_text(src_b)
            (OUT_DIR / f"{entry.module}.lean").write_text(src_p)
            if entry.module not in top_modules:
                top_modules.append(entry.module)
        else:
            if entry.module not in emitters:
                emitters[entry.module] = ModuleEmitter(entry.module)
                top_modules.append(entry.module)
            emitters[entry.module].emit_root(entry, tr)

    assert stats["smart_leaves"] == 26, f"Expected 26 smartLeaf occurrences, got {stats['smart_leaves']}"
    assert stats["smart_words"] == 494, f"Expected 494 smart-finish word instances, got {stats['smart_words']}"

    for mod, em in emitters.items():
        (OUT_DIR / f"{mod}.lean").write_text(em.finish())

    CERT_INDEX_PATH.write_text(generate_cert_index(entries, top_modules))

    print(
        f"Exported {len(entries)} RootIds ({realizable_cnt} realizable, "
        f"{imp_adj_cnt} impossibleAdjacent, {imp_cyc_cnt} impossibleCycle), "
        f"{stats['smart_leaves']} smartLeaves ({stats['smart_words']} words), "
        f"total weight {total_weight} across {len(list(OUT_DIR.glob('*.lean')))} modules."
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
