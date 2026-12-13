#!/usr/bin/env python3
"""Replay one adversary cycle, check non-edge consistency, and emit the combined
structures at the final (deficit) embedding in the exact searcher's format."""
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
import rmsg as m

bundle, start, cycle = sys.argv[1], sys.argv[2], sys.argv[3].split(",")
leaves = m.load_leaves(bundle); m.selftest_quiet(leaves)
by = {l.name: l for l in leaves}
units, edges, nid = m.initial_state_for(by[start])
key0 = m.state_key(units, edges)

def nonedges_of(units, cuts, edges):
    """Pairs of tracked ends that met at a non-merging junction."""
    out = set()
    for cut in cuts:
        pre = list(units[:cut]); rest = list(units[cut:])
        if pre and rest and pre[0][0] == "t" and rest[0][0] == "t":
            a, c = pre[0][1], rest[0][1]          # original top end meets next top end
            if m.edge(a, c) not in edges:
                out.add(m.edge(a, c))
        units, edges, _ = m.apply_cut(units, cut, edges)
    return out

# states: (units, edges, nid, accumulated nonedges)
states = [(units, edges, nid, frozenset())]
for step, name in enumerate(cycle):
    leaf = by[name]; nxt = []
    for su, se, snid, ne in states:
        emb = m.Embedder(leaf, su, se, snid); res = emb.run()
        for (final, fedges, lid, n2), (cu, ce, cuts) in zip(res, getattr(emb, "combined", [])):
            declared = {m.edge(lid[x], lid[y]) for x, y in leaf.pairs}
            if declared & ne:
                continue                          # adversary would contradict a known non-adjacency
            ne2 = (ne | nonedges_of(cu, cuts, ce))
            live = {x for u in final if u[0] == "t" for x in (u[1], u[2])}
            ne2 = frozenset(p for p in ne2 if p[0] in live and p[1] in live)
            if step == len(cycle) - 1:
                if m.state_key(final, fedges) == key0:
                    toks = ";".join("g" if u[0] == "g" else f"{u[1]},{u[2]}" for u in cu)
                    eds = ",".join(f"{a}-{b}" for a, b in sorted(ce))
                    print("CYCLE_CLOSES\t" + toks + "\t" + eds + "\tnonedges=" + str(sorted(ne2)))
            else:
                nxt.append((final, fedges, n2, ne2))
    # dedupe by canonical key (keep nonedge sets separately)
    dd = {}
    for su, se, snid, ne in nxt:
        dd.setdefault((m.state_key(su, se), ne), (su, se, snid, ne))
    states = list(dd.values())
    print(f"after {name}: {len(states)} states", file=sys.stderr)
