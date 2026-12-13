#!/usr/bin/env python3
"""Depth-1 census: for every deficit leaf's final state, which zero/negative-slack
leaves embed without fresh blocks?  Also records which positive leaves embed.
"""
from collections import Counter
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import rmsg as m

leaves = m.load_leaves(sys.argv[1])
assert m.selftest(leaves)
deficits = [l for l in leaves if l.slack < 0]
p1 = [l for l in leaves if l.slack == 0]
positives = [l for l in leaves if l.slack > 0]


def nblocks(units):
    return sum(1 for u in units if u[0] == "t" and u[1] != u[2])


rows = []
summary = Counter()
for d in deficits:
    units, edges, nid = m.initial_state_for(d)
    sb = nblocks(units)
    emb_p1 = []
    emb_neg = []
    emb_pos = 0
    for l in p1:
        if nblocks(l.units) > sb:
            continue
        if m.Embedder(l, units, edges, nid).run(limit=1):
            emb_p1.append(l.name)
    for l in deficits:
        if nblocks(l.units) > sb:
            continue
        if m.Embedder(l, units, edges, nid).run(limit=1):
            emb_neg.append(l.name)
    for l in positives:
        if nblocks(l.units) > sb:
            continue
        if m.Embedder(l, units, edges, nid).run(limit=1):
            emb_pos += 1
    kind = "stuck" if not emb_p1 and not emb_neg else ("neg-direct" if emb_neg else "p1-only")
    summary[kind] += 1
    rows.append((d.name, d.vector, sb, len(emb_p1), len(emb_neg), emb_pos, kind, m.block_profile(units, edges)))
    print(f"{d.name}\t{d.vector}\tblocks={sb}\tP1={len(emb_p1)}\tNEG={len(emb_neg)}\tPOS={emb_pos}\t{kind}\t{rows[-1][-1]}", flush=True)

print("SUMMARY", dict(summary))
