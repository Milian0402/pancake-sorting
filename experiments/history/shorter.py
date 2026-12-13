"""Prefix-only sorter based on #79, with a tighter proposed additive term.

Usage: python3 shorter.py 0 3 7 5 2 6 8 4 1
"""

import sys
from pathlib import Path

sys.path.append(str(Path(__file__).resolve().parents[1] / "base"))

import json
from pinned.pancake_13_8_sorter import (
    StandaloneSorter,
    maximal_runs,
    canonicalize_single_run,
)

if not __debug__:
    sys.exit("Run without -O or -OO so all checks remain active.")

HOME = Path(__file__).resolve().parent
plans = json.loads((HOME / "finish.json").read_text())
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


def finish(runs, baseline):
    key, sizes = key_and_lengths(runs)
    if key not in plans:
        return baseline
    candidate = []
    for k in plans[key]:
        assert 1 <= k <= len(sizes)
        candidate.append(sum(sizes[:k]))
        sizes[:k] = reversed(sizes[:k])
    return min(baseline, candidate, key=len)


def sort(perm):
    p = list(perm)
    n = len(p)
    if sorted(p) != list(range(n)):
        raise ValueError("Expected a permutation of 0 through n-1")
    if n <= 1:
        return []
    seq = []
    runs = maximal_runs(p)
    if len(runs) == 1:
        seq = canonicalize_single_run(p)
    while len(runs) > 1:
        nxt, flips, tag = sorter.one_episode(p)
        if tag == "TERMINAL_DONE":
            seq.extend(flips)
            break
        after = maximal_runs(nxt)
        assert len(after) < len(runs)
        if len(after) == 1:
            seq.extend(finish(runs, flips + canonicalize_single_run(nxt)))
            break
        seq.extend(flips)
        p, runs = nxt, after
    seq = shorten(seq)
    assert 8 * len(seq) <= 13 * n + 6
    assert apply(perm, seq) == list(range(n))
    return seq


if __name__ == "__main__":
    pi = [int(v) for v in sys.argv[1:]]
    print("PR #79", sorter.sort(pi))
    print("Shorter", sort(pi))
