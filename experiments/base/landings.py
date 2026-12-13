"""Finite reduction from large run counts to the signed exceptions."""

from itertools import permutations, product, chain
import json
import check_pancake as chk
from finish import key_and_lengths, maximal_runs


def gen(m, maximal=True):
    # Cyclic order by physical position, optionally allowing unit boundaries that join.
    for parts in product((1, 2), repeat=m):
        n = sum(parts)
        for perm in permutations(range(1, m)):
            seq = [0, *perm]
            for signs in product(*[([1] if k == 1 else [1, -1]) for k in parts]):
                r = [None] * m
                off = 0
                for j in seq:
                    r[j] = list(range(off, off + parts[j]))[:: signs[j]]
                    off += parts[j]
                if n <= 2:
                    continue
                if maximal and any(
                    (u[-1] - v[0]) % n in [1, n - 1] for u, v in zip(r, r[1:])
                ):
                    continue
                for i in range(n):
                    yield [[(a + i) % n for a in b] for b in r]


def state(rs):
    t, free = json.loads(key_and_lengths(rs)[0])
    return tuple(t), frozenset(free)


def pp(r):
    return sum(13 if len(p) == 1 else 17 for p in r)


def overlays(parts, out, r):
    # Assign the untracked landing units to the oriented gaps.
    ns = len(r) - sum(t[0] >= 0 for t in out)

    def distribute(i, k, words, lens):
        if i == len(out):
            if k == len(r):
                yield words, lens
            return
        t = out[i]
        if t[0] >= 0:
            if k < len(r) and (len(t) == 1) == (len(r[k]) == 1):
                yield from distribute(i + 1, k + 1, words + [t], lens)
            return
        pos = (-max(t) - 1) // 2
        for j in range(k, len(r) + 1):
            flags = [tuple((pos, a, b) for b in range(len(r[a]))) for a in range(k, j)]
            flat = tuple(chain(*flags))
            yield from distribute(
                i + 1,
                j,
                words + flags,
                {**lens, pos: flat if t[0] > t[1] else flat[::-1]},
            )

    if ns >= 0:
        yield from distribute(0, 0, [], {})


def inflate(parts, edges, out, r):
    # replace endpoint pairs in a compact landing with longer specified chains
    for words, lens in overlays(parts, out, r):
        physical = [t if t else lens[j] for j, t in enumerate(parts)]
        target = [None] * sum(map(len, r))
        for w, vals in zip(words, r):
            if len(vals) == 1:
                target[vals[0]] = w
                continue
            u, v = vals
            if (v - u) % len(target) == 1:
                target[u] = (w[0],)
                target[v] = w[1:]
            else:
                target[v] = (w[-1],)
                target[u] = w[-2::-1]
        ids = list(chain(*target))
        n = len(ids)
        split = next(
            (k for k, t in enumerate(r) if len(t) == 2 and abs(t[0] - t[1]) > 1), None
        )
        if split != None:
            length = len(words[split])
            num = length - 1
        else:
            num = 1
        for shift in range(num):
            values = {x: (j - shift) % n for j, x in enumerate(ids)}
            if any((values[x] - values[y]) % n not in [1, n - 1] for x, y in edges):
                break
            perm = [values[x] for t in physical for x in t]
            runs = maximal_runs(perm)
            if len(runs) != len(parts) - len(lens) + (
                len(r) - sum(t[0] >= 0 for t in out)
            ):
                break
            yield runs


GOAL = -2


def exceptions(small):
    # Include effective landings with additional real (unmodeled) joins.
    for m in range(2, 6):
        for r in gen(m, False):
            actual = maximal_runs(sum(r, []))
            cost = 4 if len(actual) == 1 else len(small[key_and_lengths(actual)[0]])
            debt = 8 * cost - pp(r)
            if debt > GOAL:
                yield r, debt


def ordinary(states):
    for i, (_, s, node) in enumerate(states):
        slack = node["slack"]
        if slack >= 15 - GOAL:
            continue
        parts, e = chk.unpack(s)
        post = chk.replay(parts, e, node["cuts"])
        yield i, parts, e, post, slack


def fifth():
    # Probe plus singleton/block join. Generate the single target's position
    # in the three free regions or at the left of the merged block.
    for case in (3, 8, 9):
        a, b, c, base, merged = chk.hard(case)
        for y, role in [((5,), "L"), ((5, 6), "S")]:
            for regs, edge in chk.placements([[], [merged], [], []], 5, role, 7):
                yp, _, xr, z = regs
                x = [u[::-1] for u in reversed(xr)]
                parts = (
                    [a] + chk.padded(x) + [b, y] + chk.padded(yp) + [c] + chk.padded(z)
                )
                # Reconstruct the four-flip probe with the marked regions.
                i = parts.index(b)
                j = parts.index(c)
                post = chk.replay(
                    parts,
                    base,
                    [j + 1, j, j, j - i] if case == 8 else [i + 1, i, j, j - i],
                )
                if post[0] != y or not any((t[0], t[-1]) == merged for t in post):
                    raise AssertionError((case, parts, post))
                k = next(h for h, t in enumerate(post) if t[0] == edge[1])
                assert k > 0
                after = [t[::-1] for t in post[:k][::-1]]
                after[-1] += post[k]
                after.extend(post[k + 1 :])
                assert sum(chk.counts(parts)) - sum(chk.counts(after)) == 3
                assert (
                    pp([p for p in parts if p]) - pp([t for t in after if t[0] >= 0])
                    == 43
                )
                yield -case, parts, base | {chk.bond(*edge)}, after, 3


def risk(states, bad, minimum=7):
    for i, parts, e, post, slack in chain(ordinary(states), fifth()):
        k = sum(t[0] >= 0 for t in post)
        m = sum(bool(t) for t in parts)
        if k == 1 and m >= minimum:
            # All gaps empty. Enumerate orientations and rotation of the only chain.
            t = next(t for t in post if t[0] >= 0)
            for chain1 in (t, t[::-1]):
                for shift in range(len(t)):
                    values = {x: (j + shift) % len(t) for j, x in enumerate(chain1)}
                    if any(
                        (values[x] - values[y]) % len(t) not in [1, len(t) - 1]
                        for x, y in e
                    ):
                        break
                    runs = maximal_runs([values[x] for u in parts if u for x in u])
                    if len(runs) == m:
                        yield i, runs, 1
        for r, debt in bad:
            if k <= len(r) and debt - slack > GOAL and m + len(r) - k >= minimum:
                for runs in inflate(parts, e, post, r):
                    yield i, runs, len(r)
