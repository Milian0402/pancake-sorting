"""Verify the stored plans in Python, using a second inverse enumeration.
Does not compile or call the plan searcher.
"""

from collections import Counter
import gzip, json
from itertools import chain, combinations_with_replacement
from math import factorial
from finish import HOME, sorter, key_and_lengths, lift, apply, tiny, bound, maximal_runs
import check_pancake as chk
from landings import gen, pp, ordinary, fifth, exceptions


def load(name):
    with gzip.open(HOME / (name + ".json.gz"), "rt") as f:
        return json.load(f)


def stretch(r):
    # Independently enlarge both retained ends of every block.
    labels = sum(map(len, r))
    singles = {a[0] for a in r if len(a) == 1}
    intervals = []
    offset = 0
    for v in range(labels):
        length = 1 if v in singles else 2 + (v * 7 + labels) % 9
        intervals.append(list(range(offset, offset + length)))
        offset += length
    p = []
    for row in r:
        sign = 1 if len(row) == 1 or (row[1] - row[0]) % labels == 1 else -1
        for v in row:
            p.extend(intervals[v][::sign])
    return p


def replay(r, plans, rechecked):
    k, sz = key_and_lengths(r)
    moves = plans[k]
    if k not in rechecked:
        t, free = json.loads(k)
        assert sorted(map(abs, t)) == list(range(1, len(t) + 1))
        assert len(free) == sum(len(u) == 1 for u in r)
        for j in moves:
            assert type(j) is int and 1 <= j <= len(t)
            t[:j] = [x if x in free else -x for x in t[:j][::-1]]
        assert t == list(range(1, len(t) + 1))
        assert apply(sum(r, []), lift(moves, sz)) == list(range(sum(map(len, r))))
        if len(rechecked) % 31 == 0:
            expanded = stretch(r)
            key, sz = key_and_lengths(maximal_runs(expanded))
            assert key == k
            assert apply(expanded, lift(moves, sz)) == list(range(len(expanded)))
        rechecked.add(k)
    return 8 * len(moves) - pp(r)


def small_check(plans):
    seen = set()
    for m in range(2, 7):
        worst = -1000
        count = 0
        for r in gen(m):
            count += 1
            worst = max(worst, replay(r, plans, seen))
        print("Runs", m, "types", count, "max excess", worst, flush=True)
        assert count == [8, 118, 1288, 19816, 356848][m - 2]
        assert worst <= [6, 9, 4, 3, -2][m - 2]
    assert seen == plans.keys()
    for m in range(2, 6):
        # Rotating the target by every possible cut counts sum of widths.
        assert sum(1 for _ in gen(m, False)) == factorial(m - 1) * m * 5 * 3 ** (
            m - 1
        ) - (2 if m == 2 else 0)


def precursors(parts, e, post, r):
    # Independent of the generator's gap recursion. Choose a weak
    # composition of all omitted runs among gaps, in physical input order.
    missing = len(r) - sum(t[0] >= 0 for t in post)
    gaps = [j for j, t in enumerate(parts) if t is None]
    for placement in combinations_with_replacement(gaps, missing):
        blocks = {j: [p] for j, p in enumerate(parts) if p}
        expanded = []
        for t in post:
            if t[0] >= 0:
                expanded.append(t)
                continue
            j = (-max(t) - 1) // 2
            g = []
            for h in range(placement.count(j)):
                a = len(expanded)
                # Omitted runs have retained one or two symbols each.
                g.append(tuple((j, h, l) for l in range(len(r[a]))))
                expanded.append(g[-1])
            blocks[j] = g if t[0] > t[1] else [w[::-1] for w in reversed(g)]
        assert len(expanded) == len(r)
        if any((len(w) > 1) != (len(v) > 1) for w, v in zip(expanded, r)):
            continue
        incoming = [w for j in range(len(parts)) for w in blocks[j]]
        if len(r) == 1:
            raw = expanded[0]
            choices = [(z, range(len(z))) for z in [raw, raw[::-1]]]
        else:
            labels = sum(map(len, r))
            ascending = []
            sh = [0]
            for v, w in sorted(zip(r, expanded), key=lambda p: min(p[0])):
                if len(v) == 2:
                    if (v[1] - v[0]) % labels != 1:
                        w = w[::-1]
                    if abs(v[1] - v[0]) != 1:
                        assert not ascending
                        sh = range(1, len(w))
                ascending.extend(w)
            choices = [(ascending, sh)]
        for order, shifts in choices:
            n = len(order)
            rank = {v: i for i, v in enumerate(order)}
            assert len(rank) == n == sum(map(len, incoming))

            def joined(x, y):
                return abs(rank[x] - rank[y]) in (1, n - 1)

            if not all(joined(x, y) for x, y in e):
                continue
            if any(joined(a[-1], b[0]) for a, b in zip(incoming, incoming[1:])):
                continue
            assert all(len(t) == 1 or joined(*t) for t in incoming)
            for shift in shifts:
                yield [[(rank[x] - shift) % n for x in w] for w in incoming]


def large_check(small, plans):
    bad = list(exceptions(small))
    print("Exceptional shapes", Counter(len(r) for r, d in bad), flush=True)
    assert len(bad) == 82
    seen = set()
    templates = list(fifth())
    assert len(templates) == 21
    hits = Counter()
    sources = Counter()
    for i, parts, e, post, slack in chain(ordinary(chk.paths), templates):
        k = sum(t[0] >= 0 for t in post)
        assert k >= 1
        m = sum(bool(t) for t in parts)
        for r, debt in [([[0, 1]], 15)] + bad:
            if len(r) < k or m + len(r) - k < 7 or debt - slack <= -2:
                continue
            for runs in precursors(parts, e, post, r):
                assert 7 <= len(runs) <= 14
                assert replay(runs, plans, seen) <= -2
                hits[len(r)] += 1
                sources["probe" if i < 0 else "leaf"] += 1
    print(
        "Covered preimages by landing size",
        dict(hits),
        dict(sources),
        "unique",
        len(seen),
        flush=True,
    )
    assert seen == plans.keys(), (
        len(seen),
        len(plans),
        next(iter(plans.keys() - seen), None),
    )


def check_tiny():
    for n in range(1, 9):
        look = tiny(n)
        assert len(look) == factorial(n)
        for t in look:
            u = t
            for _ in range(bound(n)):
                k = look[u]
                if not k:
                    break
                assert 2 <= k <= n
                u = u[:k][::-1] + u[k:]
            assert u == tuple(range(n))
    print("Small inputs passed")


if __name__ == "__main__":
    check_tiny()
    chk.check(sorter.cert)
    small = load("small")
    small_check(small)
    large_check(small, load("exact"))
    print("Signed certificates passed")
