"""Sort by prefix reversals using a signed finish table and the PR #79 certificate."""

import sys
from functools import lru_cache
import gzip
import json
from pathlib import Path
from pinned.pancake_13_8_sorter import (
    StandaloneSorter,
    maximal_runs,
    canonicalize_single_run,
)

if not __debug__:
    sys.exit("Run without -O or -OO so all checks remain active.")

HOME = Path(__file__).resolve().parent

sorter = StandaloneSorter()


def key_and_lengths(runs):
    # Split the unique possible wrap at the ordinary numerical boundary.
    pieces = []
    for run in runs:
        k = next((k for k in range(1, len(run)) if abs(run[k] - run[k - 1]) != 1), None)
        if k is None:
            pieces.append((run, len(run) == 1, run[0] <= run[-1]))
        else:
            increasing = run[k] == 0
            pieces.extend([(run[:k], False, increasing), (run[k:], False, increasing)])
    rank = {
        v: i + 1 for i, v in enumerate(sorted(min(piece) for piece, _, _ in pieces))
    }
    signs = [
        rank[min(piece)] * (1 if positive else -1) for piece, _, positive in pieces
    ]
    free = sorted(x for x, (_, sing, _) in zip(signs, pieces) if sing)
    return json.dumps([signs, free]), [len(piece) for piece, _, _ in pieces]


def apply(perm, flips):
    q = list(perm)
    for k in flips:
        assert 1 <= k <= len(q)
        q[:k] = reversed(q[:k])
    return q


def shorten(seq):
    out = []
    for k in seq:
        if k <= 1:
            continue
        if out and k == out[-1]:
            out.pop()
        else:
            out.append(k)
    return out


@lru_cache(maxsize=1)
def tables():
    plans = {}
    for name in ["small", "exact"]:
        with gzip.open(HOME / (name + ".json.gz"), "rt") as f:
            plans.update(json.load(f))
    return plans


def lift(moves, sizes):
    out = []
    for k in moves:
        assert 1 <= k <= len(sizes)
        out.append(sum(sizes[:k]))
        sizes[:k] = reversed(sizes[:k])
    return out


def bound(n):
    return 0 if n < 2 else (13 * n - 5) // 8


@lru_cache(maxsize=9)
def tiny(n):
    from collections import deque

    goal = tuple(range(n))
    toward = {goal: 0}
    queue = deque([goal])
    while queue:
        t = queue.popleft()
        for k in range(2, n + 1):
            u = t[:k][::-1] + t[k:]
            if u not in toward:
                toward[u] = k
                queue.append(u)
    return toward


def certified(perm):
    p = list(perm)
    n = len(p)
    if sorted(p) != list(range(n)):
        raise ValueError("Expected 0 through n-1 once each")
    if n <= 8:
        t = tuple(p)
        out = []
        toward = tiny(n)
        while toward[t]:
            k = toward[t]
            out.append(k)
            t = t[:k][::-1] + t[k:]
        return out
    seq = []
    runs = maximal_runs(p)
    if n >= 9 and len(runs) == n:
        for _ in range(3):
            p, flips, tag = sorter.one_episode(p)
            assert len(flips) == 1 and tag in ("root:1", "root:2", "root:4", "root:5")
            seq.extend(flips)
        runs = maximal_runs(p)
        assert len(runs) == n - 3
    while len(runs) > 1:
        if len(runs) <= 14:
            key, sizes = key_and_lengths(runs)
            moves = tables().get(key)
            if moves is not None:
                seq.extend(lift(moves, sizes))
                break
        assert len(runs) >= 7
        p, flips, tag = sorter.one_episode(p)
        assert tag != "TERMINAL_DONE"
        seq.extend(flips)
        after = maximal_runs(p)
        assert len(after) < len(runs)
        runs = after
    else:
        seq.extend(canonicalize_single_run(p))
    return shorten(seq)


def sort(perm):
    pi = list(perm)
    seq = certified(pi)
    assert len(seq) <= bound(len(pi))
    assert apply(pi, seq) == list(range(len(pi)))
    original = shorten(sorter.sort(pi))
    seq = min(seq, original, key=len)
    assert len(seq) <= bound(len(pi))
    assert apply(pi, seq) == list(range(len(pi)))
    return seq


if __name__ == "__main__":
    pi = [int(v) for v in sys.argv[1:]]
    print("PR #79", sorter.sort(pi))
    print("Signed finish", sort(pi))
