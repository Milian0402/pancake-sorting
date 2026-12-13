#!/usr/bin/env python3
"""Per-parent closure accounting for one expansion round.

Usage: python3 src/closure_accounting.py children.tsv results.tsv parents.tsv
A parent is closed when every one of its children passed. Parents whose only
failing child is their close-child (identical tokens and edges) are counted
separately; the searchers cannot distinguish that child from the parent.
"""
import sys
from collections import defaultdict

children_file, results_file = sys.argv[1], sys.argv[2]

label = {}
for line in open(children_file):
    cols = line.rstrip("\n").split("\t")
    label[cols[0]] = cols[1]  # parent id

status = {}
for line in open(results_file):
    cols = line.rstrip("\n").split("\t")
    if cols[0] == "id" or len(cols) < 2:
        continue
    status[cols[0]] = cols[1]

kids = defaultdict(list)
for cid, pid in label.items():
    kids[pid].append(cid)

# a close-child is the one whose tokens and edges equal the parent's; by
# construction it is the child labelled "<pid>c0" only when a closure child
# was emitted first. Detect it structurally instead: same tokens+edges.
case_sig = {}
for path in (children_file,):
    for line in open(path):
        cols = line.rstrip("\n").split("\t")
        case_sig[cols[0]] = (cols[2], cols[3])

parent_sig = {}
for line in open(sys.argv[3]):
    cols = line.rstrip("\n").split("\t")
    parent_sig[cols[0]] = (cols[2], cols[3] if len(cols) > 3 else "")

closed = blocked_only_by_close = 0
open_children = 0
pass_children = 0
for pid, cs in kids.items():
    fails = [c for c in cs if status.get(c) != "pass"]
    pass_children += len(cs) - len(fails)
    open_children += len(fails)
    if not fails:
        closed += 1
    else:
        non_close_fails = [c for c in fails
                           if case_sig[c] != parent_sig.get(pid)]
        if not non_close_fails:
            blocked_only_by_close += 1

n = len(kids)
print(f"parents: {n}")
print(f"children: {len(label)}, pass: {pass_children} "
      f"({100*pass_children/len(label):.1f}%), open: {open_children}")
print(f"parents fully closed: {closed}")
print(f"parents blocked only by their close-child: {blocked_only_by_close}")
print(f"round-2 frontier (failing children): {open_children}")
print(f"growth vs this round's parents: {open_children/n:.1f}x")
