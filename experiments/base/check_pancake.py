#!/usr/bin/env python3
"""Independent finite check of the 13/8 certificate, stdlib Python 3.11+.

Pass the path to standalone_13_8_certificate.json. No repository code is imported.
Runs are words of one or two distinct endpoint names. A pair of negative names marks an
indivisible gap, which can stand for zero or more complete unnamed runs. In
replay we keep *all* endpoints and recover the cut boundaries from the word.
This checks finite data, not a formalization of the reduction for all n.
"""

from collections import Counter
import hashlib
import json
from pathlib import Path
import sys

if not __debug__:
    sys.exit("Run this checker without Python optimization (-O or -OO).")


def bond(a, b):
    assert a != b
    return tuple(sorted((a, b)))


def canonical(parts, links, closed=False):
    """Renumber by order of appearance, with the PR's wire format for keys."""
    ids = {}
    out = []
    for t in parts:
        if t is None:
            if not closed:
                out.append(None)
            continue
        assert len(t) in (1, 2)
        for x in t:
            assert x not in ids
            ids[x] = len(ids)
        out.append((ids[t[0]], ids[t[-1]]))
    assert out[0] and all(a or b for a, b in zip(out, out[1:]))
    return tuple(out), tuple(sorted(bond(ids[a], ids[b]) for a, b in links)), closed


def key(st):
    return json.dumps(st)


def unpack(st):
    ts, edges, _ = st
    return [None if t is None else t[:1] if t[0] == t[1] else t for t in ts], set(edges)


def adjacent(parts, external):
    return any(
        a and b and bond(a[-1], b[0]) in external for a, b in zip(parts, parts[1:])
    )


def degree_info(parts, external):
    """A target is a single simple cycle. Free ends are path ends, including isolates."""
    nbr = {x: set() for t in parts if t for x in t}
    for x, y in list(external) + [t for t in parts if t and len(t) == 2]:
        assert y not in nbr[x]
        nbr[x].add(y)
        nbr[y].add(x)
    assert all(len(n) <= 2 for n in nbr.values())
    live = {x for x in nbr if len(nbr[x]) < 2}
    # Burn all paths from their ends. Vertices left over lie in cycles.
    todo = list(live)
    seen = set()
    while todo:
        v = todo.pop()
        if v not in seen:
            seen.add(v)
            todo.extend(nbr[v])
    if len(seen) == len(nbr):
        return live, "open"
    if live:
        return live, "proper"
    # All vertices are saturated. Check connectivity.
    todo = [next(iter(nbr))]
    while todo:
        v = todo.pop()
        if v not in seen:
            seen.add(v)
            todo.extend(nbr[v])
    return live, "closed" if len(seen) == len(nbr) else "proper"


def observe(st, x):
    parts, edges = unpack(st)
    live, shape = degree_info(parts, edges)
    assert x in live and shape == "open" and not st[2]
    choices = set()
    for y in live - {x}:
        e = bond(x, y)
        if e in edges or any(t and x in t and y in t for t in parts):
            continue
        updated = edges | {e}
        _, status = degree_info(parts, updated)
        if status != "proper":
            choices.add(canonical(parts, updated, status == "closed"))
    for i, t in enumerate(parts):
        if t is None:
            for new in [("a",), ("a", "b"), ("b", "a")]:
                sub = parts[:i] + [None, new, None] + parts[i + 1 :]
                choices.add(canonical(sub, list(edges) + [(x, "a")]))
    assert choices
    return choices


def peek(st, i, side):
    assert not st[2] and side in ("top", "bot")
    parts, edges = unpack(st)
    gaps = [k for k, t in enumerate(parts) if t is None]
    assert 0 <= i < len(gaps)
    pos = gaps[i]
    for label, t in [("empty", None), ("singleton", ("a",)), ("block", ("a", "b"))]:
        repl = [] if not t else ([t, None] if side == "top" else [None, t])
        yield label, canonical(parts[:pos] + repl + parts[pos + 1 :], edges)


def replay(parts, edges, cuts):
    """Turn each object cut into a literal prefix reversal. No pair contraction code."""
    initial = [t or (-2 * i - 1, -2 * i - 2) for i, t in enumerate(parts)]
    word = [x for t in initial for x in t]
    bonds = set(edges) | {bond(*t) for t in initial if len(t) == 2}

    def split():
        indices = (
            [0]
            + [
                i
                for i in range(1, len(word))
                if bond(word[i - 1], word[i]) not in bonds
            ]
            + [len(word)]
        )
        return [tuple(word[a:b]) for a, b in zip(indices, indices[1:])]

    # The first cut is in the input objects. If that partition already
    # contains a declared physical bond the branch is unreachable.
    groups = initial
    for k in cuts:
        assert type(k) == int and 1 <= k <= len(groups)
        pos = sum(map(len, groups[:k]))
        assert any(v >= 0 for v in word[:pos]), "Potential zero-length cut"
        word[:pos] = reversed(word[:pos])
        groups = split()
    assert sorted(word) == sorted(x for t in initial for x in t)
    return groups


def counts(groups):
    t = [g for g in groups if g and g[0] >= 0]
    s = sum(len(g) == 1 for g in t)
    return s, len(t) - s


stats, slack_counts, tight, outcomes = Counter(), Counter(), Counter(), Counter()
depths = []
paths = []


def visit(st, node, family, depth=0):
    parts, edges = unpack(st)
    assert degree_info(parts, edges)[1] == ("closed" if st[2] else "open")
    kind = node["kind"]
    stats[kind] += 1
    if kind == "observe":
        successors = {key(s): s for s in observe(st, node["endpoint"])}
        assert set(successors) == set(node["children"])
        for k, s in sorted(successors.items()):
            visit(s, node["children"][k], family, depth + 1)
    elif kind == "gap_peek":
        for name, s in peek(st, node["gap_index"], node["side"]):
            visit(s, node[name], family, depth + 1)
    elif kind == "impossible_adjacent":
        assert adjacent(parts, edges)
    elif kind == "terminal_3run_n5":
        assert st == (((0, 0), (1, 2), (3, 4)), ((0, 2), (0, 4), (1, 3)), True)
    else:
        assert kind == "leaf" and node["cuts"]
        assert json.loads(key(st)) == [node["tokens"], node["edges"], node["cycle"]]
        final = replay(parts, edges, node["cuts"])
        s, b = counts(parts)
        u, v = counts(final)
        ds, db, d = s - u, b - v, len(node["cuts"])
        slack = 13 * ds + 17 * db - 8 * d
        assert slack == node["slack"] and slack >= 0
        assert ds + db == node["contractions"] and ds + db > 0
        slack_counts[slack] += 1
        outcomes[ds, db, d] += 1
        depths.append((d, depth, ds + db))
        if slack == 0:
            tight[ds, db, d] += 1
        paths.append((family, st, node))


# Use fresh endpoint names for each of the three named runs in the preimage.
# In case 3 the first run is a singleton. In 8 and 9 its ends
# attach to the other two runs in opposite physical orders.
def hard(case):
    if case == 3:
        return (0,), (1, 2), (3, 4), {(0, 2), (0, 4)}, (3, 1)
    if case == 8:
        return (0, 1), (2, 3), (4,), {(0, 3), (1, 4)}, (4, 2)
    assert case == 9
    return (0, 1), (2,), (3, 4), {(0, 4), (1, 2)}, (3, 2)


def placements(regions, target, role, fresh):
    """Locate a target in the *post*-probe order. Explore both before
    and after an already placed run by splitting its containing region.
    'M' is the known merged block. All other regions have an implicit
    gap on each side and between consecutive runs.
    """
    for idx, reg in enumerate(regions):
        for run in reg:
            if role != "S" and len(run) > 1:
                yield regions, (target, run[0 if role == "L" else -1])
        if idx == 1:  # M has no gaps
            continue
        t = (fresh,) if role == "S" else (fresh, fresh + 1)
        for i in range(len(reg) + 1):
            updated = list(regions)
            updated[idx] = reg[:i] + [t] + reg[i:]
            yield updated, (target, t[-1 if role == "R" else 0])


def padded(reg):
    return [None] + [u for run in reg for u in (run, None)]


def roots(case):
    a, b, c, base, merged = hard(case)
    out = {}
    rejected = {}
    for y in [(5,), (5, 6)]:
        # X, Y', Z have unique tags -2, -5, -7, respectively.
        post = replay(
            [a, None, b, y, None, c, None],
            base,
            [6, 5, 5, 3] if case == 8 else [3, 2, 5, 3],
        )
        assert (
            len(post) == 5
            and post[:2] == [y, (-9, -10)]
            and post[3:] == [(-4, -3), (-13, -14)]
        )
        assert (post[2][0], post[2][-1]) == merged and len(post[2]) == 5
        assert (counts([a, b, c]), counts([post[2]])) == ((1, 2), (0, 1))
        # A top singleton needs an S witness (case 1) or two R witnesses
        # (case 3). L pays immediately. For a block, only top R remains.
        initial = [[], [merged], [], []]  # Y', M, reversed X, Z

        def emit(succ, regs, added):
            yp, _, xr, z = regs
            x = [t[::-1] for t in reversed(xr)]
            pre = [a] + padded(x) + [b, y] + padded(yp) + [c] + padded(z)
            links = set(base)
            for p, q in added:
                e = bond(p, q)
                if e in links or any(q in link for link in (links - base)):
                    # All selected destinations are block endpoints or fresh singletons.
                    return
                links.add(e)
            fam = f"{case}-{succ}"
            st = canonical(pre, links)
            _, status = degree_info(pre, links)
            if adjacent(pre, links):
                rejected[fam, st] = "adjacent"
            elif status == "proper":
                rejected[fam, st] = "proper cycle"
            elif status == "closed":
                assert adjacent([t for t in pre if t], links)
                rejected[fam, st] = "cycle forces adjacency"
            else:
                out.setdefault(fam, set()).add(st)

        if len(y) == 1:
            for regs, e in placements(initial, 5, "S", 7):
                emit(1, regs, [e])
        for r1, e1 in placements(initial, 5, "R", 7):
            for role in ["R"] if len(y) == 1 else ["L", "R", "S"]:
                for r2, e2 in placements(r1, y[-1], role, 9):
                    if len(y) == 1:
                        succ = 3
                    elif role == "S":
                        order = [v for reg in r2 for t in reg for v in t]
                        succ = 8 if order.index(e1[1]) < order.index(e2[1]) else 9
                    else:
                        succ = 6 if role == "L" else 7
                    emit(succ, r2, [e1, e2])
    return canonical([a, None, b, c, None], base), out, Counter(rejected.values())


def check_direct():
    # Keep one gap between A and its target. The last two cases
    # refer to the outside neighbor of A's *bottom* endpoint.
    for case, top, other, link, cuts, drop in [
        (1, (0,), (2,), (0, 2), [2], 9),
        (2, (0,), (2, 3), (0, 2), [2], 13),
        (4, (0, 1), (2,), (0, 2), [2], 13),
        (5, (0, 1), (2, 3), (0, 2), [2], 17),
        (6, (0, 1), (2, 3), (1, 2), [1, 2], 17),
        (7, (0, 1), (2, 3), (1, 3), [3, 2], 17),
    ]:
        parts = [top, None, other, None]
        post = replay(parts, {link}, cuts)
        assert counts(post) == (0, 1), case
        s, b = counts(parts)
        assert 13 * s + 17 * b - 17 == drop and drop >= 8 * len(cuts)
    # Basic inequalities for the probe, initial partition and terminals.
    assert 13 + 17 + min(9, 13, 17) >= 8 * 4 and 13 + 17 + min(13, 17) >= 8 * 5
    assert 2 * 13 >= 17 and 7 * 8 + 17 <= 13 + 2 * 17 + 4 * 8 and 4 * 8 - 17 == 15


def check(cert):
    check_direct()
    assert cert["weights"] == dict(A=13, B=17, C=8)
    assert set(cert["empty_Y"]) == {"3", "8", "9"}
    expected = {}
    rejected = Counter()
    for case in [3, 8, 9]:
        empty, groups, bad = roots(case)
        visit(empty, cert["empty_Y"][str(case)], str(case))
        expected.update(groups)
        rejected.update(bad)
    families = {
        k: v
        for sec in ["section_1", "section_3_8_9", "section_6_7"]
        for k, v in cert[sec].items()
    }
    assert set(families) == set(expected)
    for fam, states in sorted(expected.items()):
        group = {
            "1": "section_1",
            "3": "section_3_8_9",
            "8": "section_3_8_9",
            "9": "section_3_8_9",
            "6": "section_6_7",
            "7": "section_6_7",
        }[fam[-1]]
        entries = cert[group][fam]
        assert set(entries) == set(map(key, states)), (fam, len(states), len(entries))
        for st in sorted(states, key=key):
            item = entries[key(st)]
            visit(st, item.get("tree", item), fam)
    print(
        "Nonempty middle gap by case", {f: len(v) for f, v in sorted(expected.items())}
    )
    print(
        "Total roots including three empty cases", 3 + sum(map(len, expected.values()))
    )
    print("Excluded", dict(rejected))
    print("Nodes", dict(stats))
    print(
        "Minimum slack, minimum contractions",
        min(slack_counts),
        min(c for d, h, c in depths),
    )
    print(
        "Maximum cuts, maximum observations",
        max(d for d, h, c in depths),
        max(h for d, h, c in depths),
    )
    print("Tight leaves by (singletons lost, blocks lost, cuts)", dict(tight))
    assert (
        sum(map(len, expected.values())),
        sum(rejected.values()),
        stats["leaf"],
    ) == (177, 24, 3453)


if __name__ == "__main__":
    data = Path(
        sys.argv[1]
        if len(sys.argv) > 1
        else "certificates/standalone_13_8_certificate.json"
    ).read_bytes()
    print("Certificate SHA-256", hashlib.sha256(data).hexdigest())
    check(json.loads(data))
