"""Cross-check every overlap by assigning the second view to slots of the first."""

from collections import Counter
import check_pancake as chk
import verify21 as main
from finish import sorter
from sort21 import leaves
from verify21 import formal, flat


def place(one, two, shared, chosen):
    p, E = one
    r, F = two
    delta = max(flat(p) + flat(r)) + 1
    # Discrete slots, one for each named run and one for each gap.
    slots = []
    for j, t in enumerate(r):
        if not t:
            continue
        pos = [
            i
            for i, u in enumerate(p)
            if (
                u == t
                if min(t) < shared
                else not u or (min(u) >= shared and len(u) == len(t))
            )
        ]
        slots.append((t, pos, j == 0 or bool(r[j - 1])))

    def finish(loc):
        seq = []
        mp = {}
        anchored = set()
        tagged = {}
        for (t, _, _), i in zip(slots, loc):
            u = p[i] or tuple(x + delta for x in t)
            if p[i]:
                anchored.add(i)
            tagged.setdefault(i, []).append(u)
            mp.update(zip(t, u))
        if chosen == mp[chosen]:
            return
        for i, u in enumerate(p):
            if u and i not in anchored:
                seq.append(u)
            else:
                seq.extend(tagged.get(i, []))
        if chosen in (6, 70) and seq.index((chosen,)) > seq.index((mp[chosen],)):
            return
        # A compulsory immediate successor in either view forbids a gap.
        compulsory = set()
        for v, conv in ((p, {x: x for x in flat(p)}), (r, mp)):
            for j, t in enumerate(v):
                if t and (j + 1 == len(v) or v[j + 1]):
                    compulsory.add(conv[t[0]])
        out = []
        for t in seq:
            out.append(t)
            if t[0] not in compulsory:
                out.append(None)
        edges = E | {tuple(sorted([mp[x], mp[y]])) for x, y in F}
        graph = {x: [] for x in flat(seq)}
        for x, y in list(edges) + [t for t in seq if len(t) == 2]:
            graph[x].append(y)
            graph[y].append(x)
        if any(len(v) > 2 for v in graph.values()):
            return
        # A component with every degree two must span the target.
        left = set(graph)
        while left:
            todo = [left.pop()]
            allfull = True
            size = 0
            while todo:
                x = todo.pop()
                size += 1
                allfull &= len(graph[x]) == 2
                for y in graph[x]:
                    if y in left:
                        left.remove(y)
                        todo.append(y)
            if allfull:
                if size != len(graph):
                    return
                out = seq
        if not chk.adjacent(out, edges):
            yield out, edges

    def locate(used, low):
        if len(used) == len(slots):
            if not r[-1] or not any(p[low:]):
                yield from finish(used)
            return
        t, options, touch = slots[len(used)]
        for i in options:
            if i < low:
                continue
            if touch and any(p[low:i]):
                break
            yield from locate(used + [i], i + int(bool(p[i])))

    yield from locate([], 0)


def run():
    chk.check(sorter.cert)
    first, second, third = main.load()

    def has_holes(v):
        return v is None or isinstance(v, dict) and any(map(has_holes, v.values()))

    partial = {
        id(n): first[str(i)]
        for i, n in enumerate(leaves(sorter.cert))
        if str(i) in first and has_holes(first[str(i)])
    }
    old = main.overlap
    calls = Counter()

    def checked(a, b, shared, choice):
        def signature(item):
            p, e = item
            return formal(p, e), tuple(x if x < shared else -1 for x in flat(p))

        original = list(old(a, b, shared, choice))
        x = set(map(signature, original))
        y = set(map(signature, place(a, b, shared, choice)))
        assert x == y, (shared, len(x), len(y), next(iter(x ^ y)))
        calls[choice] += 1
        return original

    main.overlap = checked
    try:
        from collections import defaultdict

        holes = defaultdict(list)
        for case, z in main.level_one(sorter.cert, partial):
            if second[chk.key(formal(*z))] is None:
                holes[case].append(z)
        assert {chk.key(s) for _, s in main.last_level(holes)} == third.keys()
        print("Matched all overlaps using slot assignments", dict(calls))
    finally:
        main.overlap = old


if __name__ == "__main__":
    run()
