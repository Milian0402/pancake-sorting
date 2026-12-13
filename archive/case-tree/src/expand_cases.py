#!/usr/bin/env python3
"""Expand unresolved symbolic cases by revealing one adjacency.

Concrete semantics (the formalization this repo commits to; see RESEARCH.md):
a case matches a stack when its tokens map, in order, to disjoint maximal
value-runs of the stack, with the first token at the top of the stack. A
block token (a,b) maps to a run of length at least two whose top-side
endpoint value is nu(a) and bottom-side endpoint value is nu(b); a singleton
(a,a) maps to a true singleton. Tokens with no gap between them map to
positionally adjacent runs. A gap is an arbitrary, possibly empty, segment.
nu is injective. A declared edge u-v asserts |nu(u) - nu(v)| = 1; undeclared
pairs are unknown, not known-absent. A closed endpoint (column 5) asserts
its outward value-neighbor does not exist, that is nu(u) is 1 or n.

Expansion picks the first endpoint u, in token order, that still has a free
outward slot (a singleton has two slots, a block endpoint one; declared
edges and closures use slots), and branches exhaustively on where the
element w with the missing neighboring value of nu(u) sits:

  1. w does not exist: nu(u) is a boundary value. Child adds u to the
     closed list. Skipped when two endpoints are already closed, or u is,
     since only two boundary values exist.
  2. w is the value of a tracked endpoint v with a free slot: child adds
     edge u-v. Skipped when it would close a cycle in the graph whose
     vertices are node ids and whose edges are declared edges plus each
     block's internal endpoint pair, because values along such a cycle
     cannot stay distinct.
  3. w is untracked. Its maximal run R cannot contain tracked elements and
     cannot span a tracked run, so R lies inside one gap, and w is an
     endpoint of R because w's other value-neighbor inside R would
     otherwise be nu(u), which is tracked. Children: for every gap and for
     each of the three shapes (w,w), (w,x), (x,w) with fresh ids w and x,
     insert the shape into the gap between two new possibly-empty gaps and
     add edge u-w.

The union of these children covers every stack the parent matches (the
argument is spelled out in RESEARCH.md); overlaps between children are
allowed and harmless. Certificates found for a child are certificates for
every stack the child matches, so a parent is discharged exactly when all
of its children are.

Output columns: child id, parent id, tokens, edges, closed ids. The C++
searchers read columns 1, 3 and 4 (id, tokens, edges) and ignore the rest.

Usage: python3 src/expand_cases.py parents.tsv children.tsv [--max-children N]
"""

import argparse
import sys

MAX_NODE = 32
MAX_TOKENS = 32


def parse_rows(path):
    rows = []
    for lineno, line in enumerate(open(path), 1):
        if line.startswith("id\t") or not line.strip():
            continue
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
        rows.append((cols[0], tokens, edges, closed))
    return rows


def analyze(tokens, edges, closed):
    """Return (token_of, capacity, used) maps over node ids; sanity-check."""
    token_of, capacity = {}, {}
    for idx, tok in enumerate(tokens):
        if tok is None:
            continue
        a, b = tok
        if a == b:
            if a in token_of:
                raise ValueError(f"id {a} appears in two tokens")
            token_of[a] = idx
            capacity[a] = 2
        else:
            for e in (a, b):
                if e in token_of:
                    raise ValueError(f"id {e} appears in two tokens")
                token_of[e] = idx
                capacity[e] = 1
    used = {i: 0 for i in token_of}
    for a, b in edges:
        used[a] += 1
        used[b] += 1
    for c in closed:
        used[c] += 1
    for i in token_of:
        if used[i] > capacity[i]:
            raise ValueError(f"id {i} oversubscribed")
    return token_of, capacity, used


def acyclic_with(tokens, edges, extra):
    """Union-find over ids; block internals count as edges. False on cycle."""
    parent = {}

    def find(x):
        parent.setdefault(x, x)
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    def union(a, b):
        ra, rb = find(a), find(b)
        if ra == rb:
            return False
        parent[rb] = ra
        return True

    for tok in tokens:
        if tok is not None and tok[0] != tok[1]:
            if not union(tok[0], tok[1]):
                return False
    for a, b in sorted(edges | {extra} if extra else edges):
        if not union(a, b):
            return False
    return True


def pick_endpoint(tokens, capacity, used):
    for tok in tokens:
        if tok is None:
            continue
        ids = (tok[0],) if tok[0] == tok[1] else tok
        for i in ids:
            if used[i] < capacity[i]:
                return i
    return None


def expand(tokens, edges, closed):
    """Return list of (tokens, edges, closed, label) children, or None if
    the case has no free endpoint left."""
    token_of, capacity, used = analyze(tokens, edges, closed)
    u = pick_endpoint(tokens, capacity, used)
    if u is None:
        return None
    children = []

    if u not in closed and len(closed) < 2:
        children.append((list(tokens), set(edges), closed | {u}, f"close{u}"))

    for v in sorted(token_of):
        if v == u or token_of[v] == token_of[u]:
            continue
        if used[v] >= capacity[v]:
            continue
        e = (min(u, v), max(u, v))
        if e in edges:
            continue
        if not acyclic_with(tokens, edges, e):
            continue
        children.append((list(tokens), edges | {e}, set(closed), f"edge{u}-{v}"))

    max_id = max(token_of)
    w, x = max_id + 1, max_id + 2
    shapes = [((w, w), w), ((w, x), x), ((x, w), x)]
    gap_positions = [i for i, t in enumerate(tokens) if t is None]
    for gpos in gap_positions:
        for shape, top_id in shapes:
            if top_id >= MAX_NODE or len(tokens) + 2 > MAX_TOKENS:
                raise ValueError("id or token limit exceeded; cannot expand")
            child_tokens = tokens[:gpos] + [None, shape, None] + tokens[gpos + 1:]
            e = (min(u, w), max(u, w))
            children.append((child_tokens, edges | {e}, set(closed),
                             f"gap{gpos}-{shape[0]},{shape[1]}"))
    return children


def fmt(tokens, edges, closed):
    ts = ";".join("g" if t is None else f"{t[0]},{t[1]}" for t in tokens)
    es = ",".join(f"{a}-{b}" for a, b in sorted(edges))
    cs = ",".join(str(c) for c in sorted(closed))
    return ts, es, cs


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("parents")
    ap.add_argument("children_out")
    ap.add_argument("--max-children", type=int, default=200000,
                    help="abort if total children would exceed this")
    args = ap.parse_args()

    rows = parse_rows(args.parents)
    total = 0
    saturated = []
    out_rows = []
    for pid, tokens, edges, closed in rows:
        kids = expand(tokens, edges, closed)
        if kids is None:
            saturated.append(pid)
            continue
        for i, (kt, ke, kc, label) in enumerate(kids):
            ts, es, cs = fmt(kt, ke, kc)
            out_rows.append(f"{pid}c{i}\t{pid}\t{ts}\t{es}\t{cs}\n")
        total += len(kids)
        if total > args.max_children:
            print(f"aborting: more than {args.max_children} children",
                  file=sys.stderr)
            return 1

    with open(args.children_out, "w") as out:
        out.writelines(out_rows)
    print(f"parents: {len(rows)}, expanded: {len(rows) - len(saturated)}, "
          f"saturated (no free endpoint): {len(saturated)}, "
          f"children: {total}, "
          f"mean fan-out: {total / max(1, len(rows) - len(saturated)):.1f}")
    if saturated:
        print("saturated ids:", ",".join(saturated[:20]),
              "..." if len(saturated) > 20 else "")
    return 0


if __name__ == "__main__":
    sys.exit(main())
