"""Run comparisons on both sides of the old and new bounds."""

import argparse
import json
from contextlib import nullcontext
from itertools import permutations
from pathlib import Path
from random import Random

from compare79 import pancakes, sort
from solver.corpora import fresh


def check(p, *, session=None, mode="short"):
    saved = p.copy()
    stats = {}
    result = sort(p, mode=mode, session=session, stats=stats)
    assert p == saved and pancakes.replay(saved, result)
    assert len(result) <= min(stats["cap"], stats["candidate"], stats["previous"])
    return stats


def boundary_tests():
    for n in [*range(50000), 10**12, 10**25]:
        k = pancakes.cap(n)
        rounded = max(0, 17327 * n - 5775) // 10830
        assert k <= rounded
        if n:
            assert k < 13 * n // 8 <= (13 * n + 6) // 8
            assert k < (21 * n + 22) // 13
            assert 5 * k < 8 * n
        if n >= 2889:
            assert k < 8 * n // 5
    assert pancakes.cap(2888) == 8 * 2888 // 5
    assert [pancakes.cap(n) for n in range(13)] == [0, 0, 1, 3, 4, 5, 7, 8, 9, 10, 11, 13, 14]


def regressions(session):
    # The only loss of the standalone short mode to #79 in the recorded
    # run. Preserve this case even if a future search improves it.
    p = [(39 * i) % 236 for i in range(236)]
    p[0], p[25] = p[25], p[0]
    p[5], p[70] = p[70], p[5]
    stats = check(p, session=session)
    assert stats["previous"] == 241 and stats["chosen"] <= 241
    if session is not None:
        assert sort(p, session=session) == sort(p, certify=True)
    print("Perturbed stride", stats)
    # Force the traversal engine to produce a longer proposal.
    p = [5, 11, 8, 2, 6, 10, 3, 12, 7, 9, 1, 4, 0]
    stats = check(p, session=session, mode="book")
    assert stats["previous"] == 14 and stats["chosen"] <= 14
    print("Book regression", stats)
    # An extremal stack at size twelve, and a tie at the optimum.
    p = [0, 2, 11, 6, 9, 4, 7, 1, 8, 3, 10, 5]
    stats = check(p, session=session)
    assert stats["chosen"] == 14 < stats["previous"]
    assert check([2, 0, 1, 3], session=session)["chosen"] == 2
    for p in ([], [0], [1, 0], list(range(29))):
        assert check(p, session=session)["chosen"] == int(p == [1, 0])
    for p in ([1], [1, 1], [0, 2], [-1, 0], [False]):
        try:
            check(p, session=session)
        except ValueError:
            continue
        raise AssertionError(f"Accepted {p}")


def paired(session):
    """Regenerate every recorded stack and run the actual two-solver interface."""
    saved = Path(__file__).parent / "benchmarks" / "results.jsonl"
    counts = [0, 0, 0]
    total = 0
    for line, (name, ps) in zip(saved.read_text().splitlines(), fresh(0x374086BF), strict=True):
        report = json.loads(line)
        assert name == report["group"] and len(ps) == report["stacks"]
        old, new = report["lengths"]["79"], report["lengths"]["short"]
        for p, prev, candidate in zip(ps, old, new, strict=True):
            data = check(p, session=session)
            assert data["previous"] == prev and data["candidate"] == candidate
            chosen = data["chosen"]
            assert chosen <= min(prev, candidate)
            counts[0 if chosen < prev else 1 if chosen == prev else 2] += 1
            total += chosen
        print(name, "cumulative wins, ties, losses", counts, "flips", total, flush=True)
    assert sum(counts) == 3724 and counts[2] == 0 and total <= 555462


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with Python assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", action="store_true")
    parser.add_argument(
        "--paired", action="store_true", help="repeat all 3,724 comparisons with #79"
    )
    parser.add_argument("--through", type=int, default=7, choices=range(10))
    args = parser.parse_args()
    boundary_tests()
    with pancakes.lean_session() if args.lean else nullcontext() as session:
        regressions(session)
        if args.paired:
            paired(session)
    seen = 0
    for n in range(args.through + 1):
        for p in permutations(range(n)):
            check(list(p))
            seen += 1
    print(f"Checked both solvers on all {seen} permutations through {args.through}.")
    rng = Random(27182818)
    for n in [8, 10, 11, 12, 13, 22, 23, 24, 58, 59, 85, 86, 99, 100, 189, 190, 256]:
        for _ in range(5):
            check(rng.sample(range(n), n))
    print("Passed 85 further comparisons and the cap arithmetic checks.")
