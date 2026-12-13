"""Independent proof checks for the handoff. No imports from the release.
Compose cyclic target intervals first, then permute them into physical order.
Keep each intact component of an episode as a string, retaining gap direction.
"""

from itertools import permutations, product, chain
from collections import Counter
import gzip, json
from alternative import (
    home,
    pr,
    root,
    step,
    probe,
    rev,
    targets,
    trees,
    decode,
    weight,
    contact,
)


def read(name):
    with gzip.open(home / (name + ".json.gz"), "rt") as f:
        return json.load(f)


def coeff(q):
    return 13 * len(q) + 4 * sum(len(t) > 1 for t in q)


def parts(p):
    n = len(p)
    j = 0
    cuts = []
    for i in range(1, n):
        if abs(p[i] - p[i - 1]) not in (1, n - 1):
            cuts.append(p[j:i])
            j = i
    return cuts + [p[j:]]


def encode(r):
    # Chop at every ordinary break. Track the cyclic direction of each
    # original block even when a wrap creates a length-one end fragment.
    n = sum(map(len, r))
    start = {}
    pieces = []
    for a in r:
        sign = 0 if len(a) == 1 else 1 if (a[1] - a[0]) % n == 1 else -1
        cut = 0
        for i in range(1, len(a) + 1):
            if i == len(a) or a[i] - a[i - 1] != sign:
                start[min(a[cut:i])] = len(pieces)
                pieces.append((sign, i - cut))
                cut = i
    free = []
    t = [0] * len(pieces)
    for j, x in enumerate(sorted(start), 1):
        pos = start[x]
        s = pieces[pos][0]
        if not s:
            free.append(j)
        t[pos] = -j if s < 0 else j
    return json.dumps((t, free))


def shapes(m):
    # Choose the target order starting at the interval that contains 0.
    # Run types are singleton, increasing block, decreasing block.
    orders = list(permutations(range(m)))
    for types in product((0, 1, -1), repeat=m):
        n = m + sum(t != 0 for t in types)
        if n < 3:
            continue
        for wrap in range(1 + bool(types[0])):
            a = -wrap
            seq = []
            for typ in types:
                t = (a % n,) if not typ else (a % n, (a + 1) % n)[::typ]
                seq.append(t)
                a += len(t)
            for perm in orders:
                yield tuple(seq[j] for j in perm)


def replay(table):
    # Replace each signed rank by a distinct ordinary interval, including
    # signed pieces of width >1 even if the minimal concrete width is one.
    for k, w in table.items():
        t, f = json.loads(k)
        assert sorted(map(abs, t)) == list(range(1, len(t) + 1))
        assert not set(f) - set(t) and len(f) == len(set(f))
        bands = {}
        i = 0
        for j in range(1, len(t) + 1):
            size = 1 if j in f else 2 + (j * 3) % 7
            bands[j] = list(range(i, i + size))
            i += size
        p = []
        lens = []
        for x in t:
            row = bands[abs(x)]
            p += row if x > 0 else row[::-1]
            lens.append(len(row))
        for d in w:
            assert type(d) == int and 1 <= d <= len(t)
            c = sum(lens[:d])
            p[:c] = p[c - 1 :: -1]
            lens[:d] = reversed(lens[:d])
        assert p == list(range(i))


def small_cases(small):
    hits = set()
    rare = []
    for m in range(2, 7):
        count = total = 0
        worst = -999
        for r in shapes(m):
            total += 1
            q = parts(sum(r, ()))
            if len(q) != m and m == 6:
                continue
            if len(q) > 1:
                k = encode(q)
                cost = len(small[k])
            else:
                cost = 4
            debt = 8 * cost - coeff(r)
            if len(q) == m:
                assert k not in hits
                hits.add(k)
                count += 1
                worst = max(worst, debt)
            if m < 6 and debt > -2:
                rare.append((r, debt))
        print("Units, total, maximal, worst excess", m, total, count, worst, flush=True)
        assert worst <= [6, 9, 4, 3, -2][m - 2]
    assert hits == small.keys()
    print("Exceptional shapes", len(rare), flush=True)
    return rare


def leaves(node, S):
    k = node["kind"]
    if k == "leaf":
        t = [z or (-2 * j - 1, -2 * j - 2) for j, z in enumerate(S.t)]
        w = node["cuts"]
        for d in w:
            t = step(t, S.e, d)
        slack = (
            coeff([z for z in S.t if z])
            - coeff([z for z in t if z[0] >= 0])
            - 8 * len(w)
        )
        assert slack == node["slack"] and slack >= 0
        if slack <= 16:
            yield S, t, slack
    elif k == "gap_peek":
        i = [j for j, z in enumerate(S.t) if not z][node["gap_index"]]
        for name, U in S.peek(i, node["side"]):
            yield from leaves(node[name], U)
    elif k == "observe":
        for name, ch in node["children"].items():
            yield from leaves(ch, decode(name))


def ordinary():
    for case in (3, 8, 9):
        yield from leaves(pr["empty_Y"][str(case)], root(case, 0))
    for group in trees.values():
        for k, v in group.items():
            yield from leaves(v.get("tree", v), decode(k))


def fifths():
    for case in (3, 8, 9):
        for size in (1, 2):
            B = root(case, size)
            for x, S in B.extend(5):
                if contact(S.t, S.e):
                    continue
                role, j = targets(case, S)(x)
                if (size, role) not in [(1, "L"), (2, "S")]:
                    continue
                post = step(probe(case, S), S.e, j)
                # With no undeclared merge, the fifth joins Y to just one run.
                if len(post) != len(S.t) - 3:
                    continue
                assert weight(S.t, 13, 17) - weight(post, 13, 17) == 43
                yield S, post, 3


def pack(out, r, idx=0, source=0, groups=(), back=None):
    # Bind consecutive output units to chain positions, then reconstruct
    # the input order using the reversed gap markers in the final word.
    if back is None:
        back = {}
    if idx == len(out):
        if source == len(r):
            yield groups, back
        return
    u = out[idx]
    if u[0] >= 0:
        if source < len(r) and (len(u) == 1) == (len(r[source]) == 1):
            yield from pack(out, r, idx + 1, source + 1, groups + (u,), back)
        return
    loc = (-max(u) - 1) // 2
    for end in range(source, len(r) + 1):
        more = tuple(
            tuple(-1000 - 2 * j - h for h in range(len(r[j])))
            for j in range(source, end)
        )
        yield from pack(
            out,
            r,
            idx + 1,
            end,
            groups + more,
            back | {loc: more if u[0] > u[1] else rev(more)},
        )


def cycles(groups, r):
    # Compress a family of numerical starts to one cyclic order.
    # Test every possible numerical start on this order later.
    if len(r) == 1:
        yield groups[0]
        yield groups[0][::-1]
        return
    n = sum(map(len, r))
    nxt = {}
    for t, g in zip(r, groups):
        if len(t) == 1 or (t[1] - t[0]) % n == 1:
            nxt[t[0]] = g
        else:
            nxt[t[-1]] = g[::-1]
    yield tuple(v for a in sorted(nxt) for v in nxt[a])


def inverse(rare, small, large):
    # Different from the delivered enumeration: deduplicate exceptional
    # cyclic orders, then scan ALL numerical rotations and evaluate the
    # actual small finish before requiring a backup plan on the input.
    seen = set()
    stats = Counter()
    for S, post, slack in chain(ordinary(), fifths()):
        needed = sum(z[0] >= 0 for z in post)
        named = sum(bool(z) for z in S.t)
        tested = set()
        for r, debt in [(((0, 1),), 15)] + rare:
            if len(r) < needed or named + len(r) - needed < 7 or debt - slack <= -2:
                continue
            for groups, b in pack(post, r):
                pre = [z for j, u in enumerate(S.t) for z in ([u] if u else b[j])]
                pen = coeff(groups)
                for target in cycles(groups, r):
                    h = target.index(0)
                    target = target[h:] + target[:h]
                    tie = (target, groups, tuple(pre))
                    if tie in tested:
                        continue
                    tested.add(tie)
                    n = len(target)
                    rank = {x: j for j, x in enumerate(target)}
                    assert len(rank) == n == sum(map(len, pre))

                    def bond(x, y):
                        return abs(rank[x] - rank[y]) in (1, n - 1)

                    if any(not bond(x, y) for x, y in S.e):
                        continue
                    if any(bond(a[-1], c[0]) for a, c in zip(pre, pre[1:])):
                        continue
                    assert all(len(t) == 1 or bond(*t) for t in pre)
                    for off in range(n):
                        stats["rotations"] += 1
                        q = parts([(rank[x] + off) % n for z in groups for x in z])
                        cost = 4 if len(q) == 1 else len(small[encode(q)])
                        if 8 * cost - pen - slack <= -2:
                            continue
                        back = [[(rank[x] + off) % n for x in t] for t in pre]
                        assert 7 <= len(back) <= 14
                        k = encode(back)
                        assert 8 * len(large[k]) - coeff(back) <= -2
                        seen.add(k)
                        stats["requires alternative"] += 1
    print(
        "Rotation scan",
        dict(stats),
        "unique inputs",
        len(seen),
        "other entries",
        len(large.keys() - seen),
        flush=True,
    )
    assert seen == large.keys()


if __name__ == "__main__":
    small, large = read("small"), read("exact")
    assert small.keys().isdisjoint(large.keys())
    replay(small)
    replay(large)
    print("Signed words instantiated", len(small) + len(large), flush=True)
    rare = small_cases(small)
    print(
        "Probe templates after impossible inputs removed",
        len(list(fifths())),
        flush=True,
    )
    inverse(rare, small, large)
    print("All checks passed")
