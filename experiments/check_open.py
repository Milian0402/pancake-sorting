"""Cross-check the five-point opening from the position after the lower target."""

from collections import Counter


def bond(x, y):
    return min(x, y), max(x, y)


def valid(p, e):
    return all(not (a and b and bond(a[-1], b[0]) in e) for a, b in zip(p, p[1:]))


def add(e, x, y):
    a = bond(x, y)
    if a in e:
        return e
    if sum(y in t for t in e) >= 2:
        return
    return e | {a}


def flip(p):
    return tuple(t[::-1] if t else t for t in reversed(p))


C = Counter()


def blocked(k, p, e, n):
    C[k] += 1
    x = p[0][0]
    # Block top has just one external neighbor. If it is not blocked we win.
    # After k-1 direct joins both block and singleton tops need every
    # external neighbor at the bottom of a different block.
    if len(p[0]) == 2 or k == 1:
        need = 2 - sum(x in a for a in e)
        if need == 0:
            dest = [a + b - x for a, b in e if x in (a, b)]
            if all(
                y == p[0][-1] and len(p[0]) == 2 or (y,) in bottoms(p) for y in dest
            ):
                yield p, e, n
            return
        from itertools import combinations

        b = {t[-1] for t in p[1:] if t and len(t) == 2}
        if len(p[0]) == 2:
            b.add(p[0][1])
        used = {a + b1 - x for a, b1 in e if x in (a, b1)}
        if not used <= b:
            return
        for ys in combinations(b - used, need):
            g = e
            for y in ys:
                g = add(g, x, y)
                if g is None:
                    break
            if g is not None and valid(p, g):
                yield p, g, n
        return
    yield from choose(k, p, e, n, x, None)


def bottoms(p):
    return {(t[-1],) for t in p[1:] if t and len(t) == 2}


def choose(k, p, e, n, x, first):
    dest = [a + b - x for a, b in e if x in (a, b) and a + b - x != first]
    if dest:
        dest = dest[:1]
    # Unordered choice. Always expose existing edges first.
    for j in range(1, len(p)):
        t = p[j]
        if dest and (not t or t[-1] != dest[0]):
            continue
        if t:
            y = t[-1]
            if y == first:
                continue
            u = p
            m = n
        else:
            y = n
            u = p[:j] + (None, (n,), None) + p[j + 1 :]
            m = n + 1
        g = add(e, x, y)
        if g is None or not valid(u, g):
            continue
        if t and len(t) == 2:
            if first is None:
                yield from choose(k, u, g, m, x, y)
            else:
                yield u, g, m
            continue
        idx = j if t else j + 1
        if u[idx - 1]:
            opts = [(u, idx, m)]
        else:
            opts = [
                (u[: idx - 1] + u[idx:], idx - 1, m),
                (u[:idx] + ((m,),) + u[idx:], idx + 1, m + 1),
            ]
        for v, l, r in opts:
            if l <= 1 or not valid(v, g):
                continue
            nxt = flip(v[1:l]) + ((x, y),) + v[l + 1 :]
            for z, h, d in blocked(k - 1, nxt, g, r):
                a = z.index((x, y))
                w = ((x,),) + flip(z[:a]) + ((y,),) + z[a + 1 :]
                if not valid(w, h):
                    continue
                if first is None:
                    yield from choose(k, w, h, d, x, y)
                else:
                    yield w, h, d


def good(links, atleast):
    # any small component with all its vertices having two neighbors is impossible
    unseen = set(x for a in links for x in a)
    while unseen:
        bag = {next(iter(unseen))}
        while True:
            nxt = bag | {x for a in links if bag.intersection(a) for x in a}
            if nxt == bag:
                break
            bag = nxt
        if len(bag) < atleast and sum(a in bag for a, b in links) == len(bag):
            return False
        unseen -= bag
    return True


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions.")
    for p in [((1,), None, (0, 2), None), ((3,), None, (1,), None, (0, 2), None)]:
        total = bad = 0
        C.clear()
        for a, e, v in blocked(4, p, {(0, 1), (0, 2)}, len(p) // 2 + 1):
            # The predecessor of 2 touched 2 on the original input.
            if bond(p[0][0], 2) in e:
                continue
            total += 1
            if good(e, 11):
                bad += 1
        print(
            "Post-first view",
            p,
            "partial failures",
            total,
            "without a small cycle",
            bad,
            dict(C),
            flush=True,
        )
        assert bad == 0
