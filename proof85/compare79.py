"""Keep the shorter valid word from the 13/8 sorter and the new solver.

For a Lean-checked comparison use --certify. On a tie either word is valid.
The second solver call costs time, so use solver/pancakes.py for the new
bound alone. The comparison is about prefix counts.
"""

import argparse
import json
import sys
from functools import lru_cache
from pathlib import Path

from solver import pancakes


@lru_cache(maxsize=1)
def baseline():
    sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
    from pancake_13_8_sorter import StandaloneSorter

    return StandaloneSorter()


def sort(stack, *, mode="short", certify=False, session=None, stats=None):
    """Run both solvers and replay the result on the original input."""
    p = list(stack)
    candidate = pancakes.sort(p, mode)
    previous = baseline().sort(p.copy())
    if not pancakes.replay(p, previous):
        raise RuntimeError("The 13/8 solver returned an invalid answer")
    if certify or session is not None:
        # Both proposals are optional. An over-budget proposal can safely
        # be skipped because the certified fallback is already shorter.
        result = pancakes.sort(p, mode="lean", alternatives=[previous, candidate], session=session)
    else:
        result = min((candidate, previous), key=len)
    if not pancakes.replay(p, result) or len(result) > min(
        len(previous), len(candidate), pancakes.cap(len(p))
    ):
        raise RuntimeError("Invalid comparison result")
    if stats is not None:
        stats.update(
            previous=len(previous),
            candidate=len(candidate),
            chosen=len(result),
            cap=pancakes.cap(len(p)),
        )
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--mode", choices=(*pancakes.MODES, "quick", "scale", "book", "lean"), default="short"
    )
    parser.add_argument("--certify", action="store_true", help="run both words through Lean")
    parser.add_argument("--stats", action="store_true")
    parser.add_argument("labels", nargs="*", type=int)
    args = parser.parse_args()
    stats = {}
    try:
        cuts = sort(args.labels, mode=args.mode, certify=args.certify, stats=stats)
    except (ValueError, FileNotFoundError) as err:
        parser.error(str(err))
    print(json.dumps(dict(cuts=cuts, **stats) if args.stats else cuts))


if __name__ == "__main__":
    main()
