"""Regenerate the short finish plans from the original PR certificate."""

import sys
from pathlib import Path

sys.path.append(str(Path(__file__).resolve().parents[1] / "base"))

from shorter import sorter, plans
import check_pancake as chk
import json

chk.check(sorter.cert)
paths = chk.paths


def terminal():
    for i, (fam, st, node) in enumerate(paths):
        if node["slack"] >= 6:
            continue
        final = [t for t in chk.replay(*chk.unpack(st), node["cuts"]) if t[0] >= 0]
        if len(final) != 1:
            continue
        parts, e = chk.unpack(st)
        parts = [p for p in parts if p]
        out = final[0]
        if chk.adjacent(parts, e | {chk.bond(out[0], out[-1])}):
            continue
        yield i, parts, out


def shapes(parts, out):
    for signed in (out, out[::-1]):
        order = []
        for t in signed:
            k = next(i for i, p in enumerate(parts) if t in p)
            if not order or abs(order[-1]) != k + 1:
                order.append((k + 1) * (1 if parts[k][0] == t else -1))
        assert len(order) == len(parts)
        for i, k in enumerate(order):
            yield order[i:] + order[:i], None
            if len(parts[abs(k) - 1]) == 2:
                yield (
                    [len(parts) + 1 if k > 0 else k]
                    + order[i + 1 :]
                    + order[:i]
                    + [k if k > 0 else -len(parts) - 1],
                    abs(k),
                )


def instances():
    for idx, parts, out in terminal():
        s, b = chk.counts(parts)
        phi = 13 * s + 17 * b
        for order, split in shapes(parts, out):
            perm = []
            free = set()
            for j, p in enumerate(parts, 1):
                for v in [j, len(parts) + 1] if split == j else [j]:
                    k = order.index(v) + 1 if v in order else -(order.index(-v) + 1)
                    perm.append(k)
                    if len(p) == 1:
                        free.add(k)
            yield idx, phi, tuple(perm), frozenset(free)


def rev(t, k, free):
    return tuple(i if i in free else -i for i in t[:k][::-1]) + t[k:]


def dfs(t, free, limit):
    n = len(t)
    goal = tuple(range(1, n + 1))
    seen = {}

    def rec(t, budget, prev=0):
        if t == goal:
            return []
        if budget == 0 or seen.get(t, -1) >= budget:
            return None
        seen[t] = budget

        def ok(a, b):
            return (
                a + 1 == b
                or (a in free and -a + 1 == b)
                or (b in free and a + 1 == -b)
                or (a in free and b in free and a - 1 == b)
            )

        ext = t + (n + 1,)
        actions = [k for k in range(1, n + 1) if not ok(t[k - 1], ext[k])]
        if len(actions) > budget:
            return None
        for k in sorted(actions, key=lambda k: not ok(-t[0], ext[k])):
            if k == prev or (k == 1 and t[0] in free):
                continue
            u = rev(t, k, free)
            if budget == len(actions) and not ok(u[k - 1], ext[k]):
                continue
            path = rec(u, budget - 1, k)
            if path != None:
                return [k] + path
        return None

    return rec(t, limit)


newplans = {}
for idx, phi, t, free in instances():
    word = dfs(t, free, (phi + 6) // 8)
    assert word is not None
    k = json.dumps([list(t), sorted(free)])
    newplans[k] = word
assert newplans == plans
print("Regenerated", len(newplans), "finish plans identical to finish.json")
