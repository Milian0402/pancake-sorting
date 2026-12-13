"""Explain leaf paths excluded by the executable's choice of v-1 before v+1.

In a section_1 root, H was selected from among the singleton neighbors
of Y outside the three original merged runs. When both qualify, H must
be Y-1 (mod n). Every first observation of a completely free singleton
also chooses its predecessor. Two distinct vertices cannot have the same
successor or predecessor. Test those constraints under every possible
history of renumberings, retaining alternatives with the same JSON key.
"""

import json
from collections import defaultdict, Counter
import check_pancake as chk


def conflict(st, orig, arrows):
    parts, edges = chk.unpack(st)
    # The initial H--Y edge is the one disjoint from the other two
    # edges. Its Y end follows a tracked run with no intervening gap.
    y, h, base = orig
    singles = {t[0] for t in parts if t and len(t) == 1}
    ys = {v for v in singles - base - {y} if chk.bond(y, v) in edges}
    assert h in ys
    if len(ys) == 2:
        arrows = arrows | {(h, y)}
    # Propagate directions through each degree-two vertex. A block
    # interior is suppressed without changing cyclic direction.
    all_edges = edges | {chk.bond(*t) for t in parts if t and len(t) == 2}
    adj = defaultdict(set)
    for a, b in all_edges:
        adj[a].add(b)
        adj[b].add(a)
    direction = set()
    todo = list(arrows)
    while todo:
        a, b = todo.pop()
        assert b in adj[a]
        if (b, a) in direction:
            return True
        if (a, b) not in direction:
            direction.add((a, b))
            todo.extend((c, a) for c in adj[a] - {b})
            todo.extend((b, c) for c in adj[b] - {a})
    return False


def excluded(cert):
    alternatives = defaultdict(list)

    def walk(node, st, orig, arrows):
        ps, E = chk.unpack(st)
        typ = node["kind"]
        if typ == "leaf":
            alternatives[id(node)].append(conflict(st, orig, arrows))
            return
        if typ == "impossible_adjacent":
            return
        assert typ in ("observe", "gap_peek")
        y, h, base = orig

        def descend(child, state, parts, add=frozenset()):
            idx = {x: i for i, x in enumerate(v for t in parts if t for v in t)}
            o = (idx[y], idx[h], {idx[x] for x in base})
            ar = {(idx[x], idx[z]) for x, z in arrows | add}
            walk(child, state, o, ar)

        if typ == "gap_peek":
            gaps = [i for i, t in enumerate(ps) if t is None]
            i = gaps[node["gap_index"]]
            for branch, child in chk.peek(st, node["gap_index"], node["side"]):
                q = (
                    []
                    if branch == "empty"
                    else [(91,) if branch == "singleton" else (91, 92)]
                )
                descend(node[branch], child, ps[:i] + q + ps[i + 1 :])
            return
        x = node["endpoint"]
        force = (x,) in ps and not any(x in e for e in E)
        children = node["children"]
        reached = set()

        def add(parts, z, closed):
            new = chk.canonical(parts, E | {chk.bond(x, z)}, closed)
            k = chk.key(new)
            if k in children:
                reached.add(k)
                descend(children[k], new, parts, {(z, x)} if force else set())

        free, _ = chk.degree_info(ps, E)
        for z in free - {x}:
            e = chk.bond(x, z)
            if e in E or any(t and z in t and x in t for t in ps):
                continue
            _, status = chk.degree_info(ps, E | {e})
            if status != "proper":
                add(ps, z, status == "closed")
        for i, t in enumerate(ps):
            if t is None:
                for new in [(91,), (91, 92), (92, 91)]:
                    add(ps[:i] + [None, new, None] + ps[i + 1 :], 91, False)
        assert reached == children.keys()

    for fam, group in cert["section_1"].items():
        for key, node in group.items():
            tokens, edges, cyc = json.loads(key)
            st = (
                tuple(tuple(t) if t else None for t in tokens),
                tuple(map(tuple, edges)),
                cyc,
            )
            parts, E = chk.unpack(st)
            (Y,) = [t[0] for i, t in enumerate(parts) if i and t and parts[i - 1]]
            (H,) = [x for e in E if Y in e for x in e if x != Y]
            base = {v for t in parts if t for v in t} - {Y, H}
            walk(node["tree"], st, (Y, H, base), set())
    return {i for i, opts in alternatives.items() if all(opts)}
