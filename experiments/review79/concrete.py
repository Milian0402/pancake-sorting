"""Generate concrete stacks from the finite leaves, then call #79's sorter.
Use the historical sorter in ../base/pinned/. Record entry by identity of the
list of cuts used by the sorter, not just by comparing flip counts.
"""

import json
import random
import sys
from pathlib import Path
from collections import Counter

if not __debug__:
    sys.exit("Python assertions must be enabled.")
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "base"))
import check_pancake as chk
from ties import excluded
from pinned import pancake_13_8_sorter as p

rng = random.Random(790813)
s = p.StandaloneSorter()
chk.check(s.cert)
original = p.execute_symbolic_cuts


def monitored(runs, t, e, slices, cuts):
    global last
    last = id(cuts)
    return original(runs, t, e, slices, cuts)


p.execute_symbolic_cuts = monitored


def generate(st, attempt):
    parts, E = chk.unpack(st)
    physical = []
    adj = {}
    singletons = 0
    v = 100

    def connect(a, b):
        adj[a].append(b)
        adj[b].append(a)

    for t in parts:
        if t:
            sub = [t]
        else:
            sub = []
            size = 2 if attempt < 5 else rng.choice([0, 0, 1, 1, 2, 3])
            for _ in range(size):
                sub.append((v, v + 1) if attempt < 4 or rng.random() < 0.6 else (v,))
                v += 2
        for atom in sub:
            if len(atom) == 1:
                singletons += 1
                row = list(atom)
            else:
                extra = 0 if attempt % 2 == 0 else rng.randint(1, 7)
                row = [atom[0], *range(v, v + extra), atom[1]]
                v += extra
            for a in row:
                adj[a] = []
            for a, b in zip(row, row[1:]):
                connect(a, b)
            physical.append(row)
    for a, b in E:
        connect(a, b)
    paths = []
    used = set()
    for x in adj:
        if x in used or (len(adj[x]) == 2 and not st[2]):
            continue
        row = []
        while x is not None:
            row.append(x)
            used.add(x)
            x = next((v for v in adj[x] if v not in used), None)
        if rng.randrange(2):
            row.reverse()
        paths.append(row)
    assert len(used) == len(adj)
    rng.shuffle(paths)
    offset = rng.randrange(len(adj))
    labels = {
        x: (i + offset) % len(adj)
        for i, x in enumerate(v for row in paths for v in row)
    }
    perm = [labels[v] for row in physical for v in row]
    if tally(perm) != (singletons, len(physical) - singletons):
        return None
    return perm


def tally(perm):
    n = len(perm)
    breaks = (
        [0]
        + [k for k in range(1, n) if abs(perm[k] - perm[k - 1]) not in (1, n - 1)]
        + [n]
    )
    singles = sum(y - x == 1 for x, y in zip(breaks, breaks[1:]))
    return singles, len(breaks) - 1 - singles


def apply(perm, flips):
    q = list(perm)
    for k in flips:
        assert 1 <= k <= len(perm)
        q[:k] = reversed(q[:k])
    return q


ruled_out = excluded(s.cert)
saved = (
    None
    if "--generate" in sys.argv
    else json.loads(Path(__file__).with_name("witnesses.json").read_text())
)
examples = {}
hit = Counter()
tight = Counter()
witness = {}
miss = []
tiny = Counter()
for i, (fam, st, node) in enumerate(chk.paths):
    if chk.adjacent(*chk.unpack(st)):
        miss.append((i, fam, "adjacent"))
        continue
    if id(node) in ruled_out:
        miss.append((i, fam, "orientation"))
        continue
    rng.seed(790813 + i)
    for attempt in range(1 if saved is not None else 500):
        pi = saved[str(i)] if saved is not None else generate(st, attempt)
        if not pi:
            continue
        last = None
        after, flips, tag = s.one_episode(pi)
        if last != id(node["cuts"]):
            continue
        assert apply(pi, flips) == after
        ns, nb = tally(pi)
        us, ub = tally(after)
        cost = 13 * (ns - us) + 17 * (nb - ub) - 8 * len(flips)
        assert us + ub < ns + nb and cost >= node["slack"]
        assert len(flips) == len(node["cuts"])
        if cost == 0:
            claim = (ns - us, nb - ub, len(flips))
            tight[claim] += 1
            if claim not in witness or len(pi) < len(witness[claim][0]):
                witness[claim] = (pi, flips, tag)
        examples[i] = pi
        hit["total"] += 1
        if not node["slack"]:
            hit["symbolically tight"] += 1
        if len(flips) == 16:
            hit["depth 16"] += 1
        tiny.update(k for k in flips if k < 2)
        full = s.sort(pi)
        assert (
            apply(pi, full) == list(range(len(pi)))
            and 8 * len(full) <= 13 * len(pi) + 15
        )
        break
    else:
        miss.append((i, fam, "no match"))
print("Hit", hit, "concretely tight", tight, "trivial flips", tiny)
print("Unreached", len(miss), Counter((f, why) for _, f, why in miss))
print("Unexplained", [i for i, f, r in miss if r == "no match"])
assert Counter(r for i, f, r in miss) == {"adjacent": 7, "orientation": 67}
assert hit["total"] == 3379 and hit["depth 16"] == 2
assert set(tight) == {(1, 3, 8), (3, 1, 7), (5, -1, 6), (2, 6, 16)}
if saved is not None:
    assert set(map(str, examples)) == set(saved)
else:
    print("Generated a fresh witness for each reachable leaf.")
for k, w in witness.items():
    print("Witness", k, w)
