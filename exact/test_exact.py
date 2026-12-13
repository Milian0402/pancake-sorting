"""Independent distance, replay, error path and certificate checks."""

import argparse
from collections import deque
from concurrent.futures import ThreadPoolExecutor
from itertools import islice
import json
from math import factorial
import os
from pathlib import Path
import subprocess
import sys
import tempfile
from unittest import TestCase

from . import sort, verify
from .runner import BUILD, LEAN, proposal

ROOT = Path(__file__).resolve().parents[1]
SAMPLE = [5, 9, 8, 2, 11, 3, 12, 4, 10, 1, 0, 7, 6]
SHORT = [7, 13, 5, 7, 2, 11, 12, 10, 5, 11, 9, 11]
raises = TestCase().assertRaises


def distances(n):
    """Breadth-first search from the identity. Each legal flip is its own inverse."""
    start = tuple(range(n))
    distance = {start: 0}
    queue = deque([start])
    while queue:
        p = queue.popleft()
        for k in range(2, n + 1):
            q = p[k - 1 :: -1] + p[k:]
            if q not in distance:
                queue.append(q)
                distance[q] = 1 + distance[p]
    assert len(distance) == factorial(n)
    return distance


def check(p, cuts, d):
    assert isinstance(cuts, list) and len(cuts) == d, (p, cuts, d)
    q = list(p)
    for k in cuts:
        assert type(k) is int and 2 <= k <= len(q), (p, cuts)
        q[:k] = reversed(q[:k])
    assert q == list(range(len(q))), (p, cuts)


def batch(option, rows):
    data = "".join(row + "\n" for row in rows)
    out = subprocess.run([LEAN, option], text=True, input=data, stdout=subprocess.PIPE, check=True)
    return [json.loads(row) for row in out.stdout.splitlines()]


def exhaustive(n):
    distance = distances(n)
    items = iter(distance.items())
    while block := list(islice(items, 50_000)):
        words = batch("--batch", (" ".join(map(str, p)) for p, _ in block))
        for (p, d), word in zip(block, words, strict=True):
            check(p, word, d)
            check(p, proposal(p), d)
            check(p, sort(p, mode="checked"), d)
            if n <= 7:
                assert verify(p, word, mode="checked")
                if n >= 2:
                    assert not verify(p, word + [2, 2], mode="checked")
    print(f"n={n}: {len(distance)} states, diameter {max(distance.values())}", flush=True)
    return len(distance)


def edge_cases():
    rows = ["0 0", "-1 0", "abc", "1", "2 1", "1 0", "", "  0   1  "]
    assert batch("--batch", rows) == [None] * 5 + [[2], [], []]
    rows = ["|", "1 0|2", "0 1|", "1 0|2 2 2", "1 0|1", "1 0", "||", "x|", "0 0|"]
    assert batch("--verify", rows) == [True] * 3 + [False] * 6
    for mode in ("lean", "checked"):
        assert sort([], mode=mode) == [] and verify([], [], mode=mode)
        assert sort([0], mode=mode) == [] and verify([0], [], mode=mode)
        for bad in ([1], [-1], [0, 0], [False], [0.0], [256], ["0"]):
            raises(ValueError, sort, bad, mode=mode)
            assert not verify(bad, [], mode=mode)
        for bad in ([], [1], [3], [2, 2, 2], [2.0], [True], [-1], [258]):
            assert not verify([1, 0], bad, mode=mode)
        stack = SAMPLE.copy()
        word = sort(stack, mode=mode)
        assert stack == SAMPLE
        check(stack, word, 11)
        check(stack, SHORT, 12)
        assert verify(stack, word, mode=mode)
        assert not verify(stack, SHORT, mode=mode)

    raises(ValueError, sort, [], mode="unknown")
    raises(ValueError, verify, [], [], mode="unknown")
    raises(ValueError, sort, [0], limit=3)
    raises(ValueError, sort, range(33), mode="checked")
    raises(ValueError, verify, range(33), [], mode="checked")
    assert sort(range(33)) == []
    for limit in (-1, 1 << 64, False, 0.5):
        raises(ValueError, sort, [0], mode="checked", limit=limit)
    raises(TimeoutError, sort, [2, 0, 1], mode="checked", limit=1)
    raises(TimeoutError, proposal, [2, 0, 1], limit=1)
    for n in range(2, 33):
        p = tuple(reversed(range(n)))
        assert sort(p, mode="checked", limit=1) == [n]
        assert verify(p, [n], mode="checked")
        assert not verify(p, [n, n, n], mode="checked")
    with ThreadPoolExecutor(max_workers=1) as pool:
        raises(RuntimeError, pool.submit(sort, [1, 0], mode="checked").result)
        raises(RuntimeError, pool.submit(verify, [1, 0], [2], mode="checked").result)
        assert pool.submit(proposal, [1, 0]).result() == [2]
    print("Both interfaces passed validation, verification, node budget and thread tests.", flush=True)


def certificate():
    with tempfile.TemporaryDirectory(dir=BUILD) as directory:
        path = Path(directory) / "Example.lean"
        cmd = [sys.executable, "-m", "exact", "--mode", "checked", "--proof", path]
        cmd.extend(map(str, SAMPLE))
        reply = subprocess.run(cmd, text=True, capture_output=True, cwd=ROOT, check=True)
        result = json.loads(reply.stdout)
        assert result["stack"] == SAMPLE and result["flips"] == 11
        check(SAMPLE, result["word"], 11)
        env = dict(os.environ, LEAN_PATH=str(BUILD))
        subprocess.run(["lean", path], env=env, cwd=ROOT, check=True)
        # A second invocation must never overwrite an existing file.
        path.write_text("protected")
        assert subprocess.run(cmd, cwd=ROOT, capture_output=True).returncode != 0
        assert path.read_text() == "protected"


def stress():
    # Build these two inputs independently of the Lean literal definitions.
    for blocks, d in ((2, 22), (3, 29)):
        p = [7 * i + j for i in range(blocks) for j in (0, 6, 4, 2, 5, 3, 1)]
        p.extend(7 * blocks + j for j in (0, 2, 4, 1, 3))
        word = sort(p, mode="checked", limit=15_000_000_000)
        check(p, word, d)
        assert verify(p, word)
        print(f"Both Lean verifiers accepted {len(p)} pancakes in {d} flips.", flush=True)


def main():
    if not __debug__:
        raise RuntimeError("Enable Python assertions for this test")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--through", type=int, choices=range(11), default=7)
    parser.add_argument("--stress", action="store_true")
    args = parser.parse_args()
    edge_cases()
    certificate()
    total = sum(exhaustive(n) for n in range(args.through + 1))
    print(f"All three solvers matched independent BFS on {total:,} permutations.", flush=True)
    if args.stress:
        stress()


if __name__ == "__main__":
    main()
