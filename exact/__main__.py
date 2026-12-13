"""Find a shortest solution for an unsigned pancake stack, top first."""

import argparse
import json
from pathlib import Path

from .runner import proof, sort


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stack", nargs="*", type=int, help="Each label from 0 to n-1 once")
    parser.add_argument(
        "--mode", choices=("lean", "checked"), default="lean",
        help="Use Lean search or submit a native solution to the embedded Lean verifier",
    )
    parser.add_argument(
        "--limit", type=int, default=0,
        help="Native search node budget in checked mode, zero for unlimited",
    )
    parser.add_argument("--proof", type=Path, help="Write a new Lean file for separate checking")
    args = parser.parse_args()
    try:
        moves = sort(args.stack, mode=args.mode, limit=args.limit)
        if args.proof:
            with args.proof.open("x", encoding="utf-8") as file:
                file.write(proof(args.stack, moves))
    except (ValueError, RuntimeError, OSError) as exc:
        parser.error(str(exc))
    print(json.dumps(dict(stack=args.stack, flips=len(moves), word=moves)))


if __name__ == "__main__":
    main()
