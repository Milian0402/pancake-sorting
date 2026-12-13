"""Supplemental physical replay of episode plans, independent of the sorter's dispatch."""

from collections import Counter
import check_pancake as chk
from verify21 import state, load
from finish import apply, sorter, maximal_runs
from sort21 import numbers
from pinned.pancake_13_8_sorter import execute_symbolic_cuts
from test21 import stack


def listed(s, v):
    if not v or v == "impossible":
        return
    if isinstance(v, list):
        yield s, v
    elif "gap" in v:
        for k, q in chk.peek(s, v["gap"], v["side"]):
            yield from listed(q, v[k])
    else:
        for k, w in v["children"].items():
            yield from listed(state(k), w)


def records():
    chk.check(sorter.cert)
    first, second, third = load()
    for i, (_, s, node) in enumerate(chk.paths):
        yield from listed(s, first.get(str(i), node["cuts"]))
    for table in (second, third):
        for k, v in sorted(table.items()):
            yield from listed(state(k), v)


def check():
    stats = Counter()
    for s, cuts in records():
        stats["occurrences"] += 1
        if chk.adjacent(*chk.unpack(s)):
            stats["forced adjacency"] += 1
            continue
        p = stack(chk.key(s), tries=240)
        assert p is not None, s
        ts, es, closed = s
        runs = maximal_runs(p)
        assert len(runs) == len(ts) + 2 * ts.count(None)
        slices = []
        i = 0
        for t in ts:
            slices.append([i] if t else [i, i + 1, i + 2])
            i += len(slices[-1])
        values = [x for t, z in zip(ts, slices) if t for x in runs[z[0]]]
        assert all((values[x] - values[y]) % len(p) in (1, len(p) - 1) for x, y in es)
        moves = execute_symbolic_cuts(runs, ts, set(es), slices, cuts)
        assert len(moves) == len(cuts) and all(1 <= x <= len(p) for x in moves)
        q = apply(p, moves)
        assert len(maximal_runs(q)) < len(runs)
        assert numbers(p)[2] - numbers(q)[2] >= 13 * len(cuts)
        stats["physical replays"] += 1
        if stats["physical replays"] % 20000 == 0:
            print(dict(stats), flush=True)
    print("Physical replay complete", dict(stats))


if __name__ == "__main__":
    check()
