"""Cross-check every small distance independently of the table generator."""

import argparse
import collections
import itertools
import json
import math
import subprocess
from contextlib import nullcontext
from random import Random
from unittest.mock import patch

import pancakes as engine


def distance_map(n):
    p = tuple(range(n))
    distance = {p: 0}
    queue = collections.deque([p])
    while queue:
        p = queue.popleft()
        for k in range(2, n + 1):
            q = p[k - 1 :: -1] + p[k:]
            if q not in distance:
                queue.append(q)
                distance[q] = distance[p] + 1
    assert len(distance) == math.factorial(n)
    return distance


def check(p, cuts, exact=None):
    assert engine.replay(p, cuts), (p, cuts)
    assert len(cuts) <= engine.cap(len(p))
    if exact is not None:
        assert len(cuts) == exact, (p, cuts, exact)


def lean_batch(rows, proposals=None):
    data = [" ".join(map(str, row)) for row in rows]
    if proposals is not None:
        assert len(data) == len(proposals)
        for i, words in enumerate(proposals):
            for word in words:
                data[i] += "|" + " ".join(map(str, word))
    result = subprocess.run(
        [str(engine.lean_path()), "--batch"],
        text=True,
        capture_output=True,
        input="\n".join(data) + "\n",
        check=True,
    )
    words = [json.loads(s) for s in result.stdout.splitlines()]
    assert len(words) == len(rows)
    return words


def small(n, session):
    distance = distance_map(n)
    modes = (*engine.MODES, "quick") if n <= 9 else engine.MODES
    for p, d in distance.items():
        for mode in modes:
            stats = {}
            result = engine.sort(p, mode, stats=stats)
            check(p, result, d)
            assert not stats["lean"]
            if mode == "quick":
                assert engine.quick(p) == result
                if engine._direct is not None:
                    assert engine.sort(list(p), "quick") == result
    if session is not None:
        for p, d in distance.items():
            check(p, session(p), d)
    print(n, len(distance), max(distance.values()), sum(distance.values()), flush=True)
    return len(distance)


def require_native():
    if engine._load() is None:
        raise RuntimeError("Run sh build.sh first")


def regressions(session):
    bad = [[], [0], [1], [4, 4], [2**72], [False], [-1], [7, 9.5]]
    for m in (*engine.MODES, "quick"):
        for p in ([0, 0], [2], [-1, 0], [True, 0], [0.0], [2**32], [1, 0, 2**80 + 2]):
            try:
                engine.sort(p, m)
            except ValueError:
                continue
            raise RuntimeError(f"Bad input accepted {p}")
    special = [([0, 1, 3, 4, 2] + list(range(5, n)), 4) for n in (5, 6, 9, 10, 200, 256, 1000)]
    for n in itertools.chain(range(8, 201, 4), (256, 512, 800, 1000, 1024, 2000, 4096)):
        for step in (n // 2 - 1, n // 2 + 1):
            p = [i * step % n for i in range(n)]
            special.append((p, n + 1))
            special.append((p + list(range(n, n + 35)), n + 1))
    for p, d in special:
        for m in (*engine.MODES, "quick"):
            check(p, engine.sort(p, m, alternatives=bad), d)
    if session is not None:
        for n in (200, 201):
            p = [0, 1, 3, 4, 2] + list(range(5, n))
            single = engine.sort(p, certify=True, alternatives=bad)
            check(p, single, 4)
            stats = {}
            assert engine.sort(p, session=session, alternatives=bad, stats=stats) == single
            assert stats["lean"]
        examples = [(p, d) for p, d in special if len(p) <= 1035]
        rows = [p for p, _ in examples] + [[0, 0], [1], [2, 1], [], [1, 0]]
        replies = [session(p) for p in rows]
        assert replies == lean_batch(rows)
        assert replies[-5:] == [None, None, None, [], [2]]
        for (p, d), cs in zip(examples, replies[:-5], strict=True):
            check(p, cs, d)
    assert not engine.replay([1, 0], [1, 2])
    assert not engine.replay([1, 0], [])
    assert not engine.replay([1, 0], [True, 2])
    print("Special families", len(special), flush=True)


def session_replies():
    def mutate(p, words):
        p.sort()
        for w in words:
            w.clear()
        return []

    for n in (127, 128, 4096, 4097):
        row = [1, 0, *range(2, n)]
        for lib in (None, engine._load()):
            assert engine._check_reply(row, [2], lib)
            assert engine._check_reply(sorted(row), [], lib)
            assert not engine._check_reply([0, 0, *row[2:]], [2], lib)
            for bad in ([], (2,), [False], [True, 2], [1, 2], [2.0], [2**64 + 2],
                        [n + 1], [2] * (2 * n + 1)):
                assert not engine._check_reply(row, bad, lib)
            try:
                engine._lean(row, [[2]], mutate, lib)
            except RuntimeError:
                pass
            else:
                raise AssertionError("Session changed the input used for replay")
            assert row[:2] == [1, 0]


def quick_fallback():
    layout = engine._layout

    def force_miss(lib, n, scale):
        *args, call = layout(lib, n, scale)
        return (*args, (lambda *_: -1) if scale else call)

    for size in (32, engine.BEAM_LIMIT + 1):
        p = [3, 0, 2, 1, *range(4, size)]
        expected = engine.sort(p, "sprint")
        stats = {}
        with patch.object(engine, "_layout", side_effect=force_miss):
            cuts = engine.sort(p, "quick", stats=stats)
            assert engine.sort(iter(p), "quick") == expected
            assert engine._portable_quick(p) == expected
        assert cuts == expected and stats["quick_fallback"] and not stats["lean"]
        assert engine._fallback(p, True) == expected
        check(p, cuts)
        check(p, engine.sort(p, "quick", stats=stats))
        assert not stats["quick_fallback"]


def array_mode(session):
    for n in (256, 260, 1000, 4096, 4100):
        for d in (n // 2 + 1, n // 2 - 1):
            p = [i*d % n for i in range(n)]
            orig = engine.quick(p)
            stats = {}
            cuts = engine.sort(p, "array", stats=stats)
            check(p, cuts)
            if n == 256:
                assert cuts == orig
            else:
                assert stats["source"] == "quick-split"
                assert not stats["quick_fallback"]
                assert len(cuts) > len(orig) == n + 1
                assert sum(k//2 for k in cuts) < sum(k//2 for k in orig)
                assert engine.sort(p, "array", alternatives=[orig]) == orig
                if session is not None and n <= 1000:
                    assert engine.sort(p, "array", session=session) == orig
            p[0], p[3] = p[3], p[0]
            check(p, engine.sort(iter(p), "array"))
    for bad in ([2, 1, 1], [True, 0], [-1, 0]):
        try:
            engine.sort(bad, "array")
        except ValueError:
            continue
        raise AssertionError("Invalid input accepted in array mode")


def conversions():
    # Exercise both sides of the short-input packer, including noncontiguous
    # input, the optional bridge and the normal validation path on a miss.
    rng = Random(317539)
    for n in (0, 1, 2, 8, 24, 127, 128, 129, 255, 256, 257, 1023, 1024, 1025, 2304, 2305, 4097, 8192):
        p = rng.sample(range(n), n)
        baseline = engine.sort(iter(p), "quick")
        assert engine.sort(p, "quick") == baseline
        assert engine.sort(tuple(p), "quick") == baseline
        assert engine._portable_quick(p) == baseline
        report = {}
        alternative = engine.sort(iter(p), "array", stats=report)
        assert (report["source"] == "quick-near") == (n > 2304)
        if report["source"] == "quick-near":
            check(p, alternative)
        else:
            assert alternative == baseline
        assert engine.quick(p) == engine.quick(tuple(p)) == engine.quick(iter(p)) == baseline
        if engine._direct is not None:
            observe = engine._direct.bind(lambda data, missed: (list(data), missed))
            assert observe(iter(p)) == (p, False)
            assert observe(p) == baseline
        if n:
            for bad in (False, 1.0, 1 << 130, -1, n):
                damaged = [*p[:-1], bad]
                try:
                    engine.sort(damaged, "quick")
                except ValueError:
                    continue
                raise RuntimeError(f"Bad label accepted, n={n}")
    if engine._direct is not None:
        from concurrent.futures import ThreadPoolExecutor

        stacks = [rng.sample(range(n), n) for n in (128, 256, 511, 1024, 2304, 8192)]
        expected = [engine.sort(iter(p), "quick") for p in stacks]
        with ThreadPoolExecutor(max_workers=4) as pool:
            assert list(pool.map(engine.quick, stacks * 8)) == expected * 8
    print("Direct CPython bridge", engine._direct is not None, flush=True)


def guards(session):
    rng = Random(3782791)
    rows, proposal = [], []
    for n in (10, 15, 19, 30, 50, 100, 200, 255, 256, 257, 1000):
        for _ in range(12):
            p = rng.sample(range(n), n)
            unchanged = p[:]
            stats = {}
            words = [engine.sort(p, m, stats=stats) for m in engine.MODES]
            assert not stats["lean"] and p == unchanged
            assert len(words[2]) <= len(words[1]) <= len(words[0])
            for w in words:
                check(p, w)
            quick = engine.sort(p, "quick")
            check(p, quick)
            if session is not None:
                certified = engine.sort(p, "quick", session=session)
                check(p, certified)
                assert len(certified) <= len(quick)
            words += [quick, [], [0], [n + 1], [1], [2, 2, 2]]
            answer = engine.sort(p, "sprint", alternatives=words)
            check(p, answer)
            assert len(answer) <= len(words[2])
            rows.append(p)
            proposal.append(words)
    if session is not None:
        for p, words, answer in zip(rows, proposal, lean_batch(rows, proposal), strict=True):
            assert session(p, words) == answer
            check(p, answer)
            assert len(answer) <= len(words[2])
    print("Guard tests", len(rows), flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", action="store_true")
    parser.add_argument("--through", type=int, default=9, choices=range(11))
    args = parser.parse_args()
    require_native()
    quick_fallback()
    session_replies()
    conversions()
    with engine.lean_session() if args.lean else nullcontext() as session:
        array_mode(session)
        regressions(session)
        guards(session)
        print("Exhaustive count", sum(small(n, session) for n in range(args.through + 1)))
