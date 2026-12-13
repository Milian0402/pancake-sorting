"""Reproduce the observed limits of the two August P2 shortcuts."""

from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent / "src"))
from compile_compound_p2_factorization import compile_report as split
from compile_p2_family_coverage import compile_report as match


def main():
    ordinary = match(require_complete=False)
    compound = split(require_complete=False)
    results = (
        ordinary["status"], ordinary["p2_leaf_count"],
        ordinary["covered_leaf_count"], ordinary["unmatched_leaf_count"],
        compound["status"], compound["compound_leaf_count"],
        compound["factored_leaf_count"], compound["failure_count"],
    )
    if results != ("incomplete", 302, 9, 293, "incomplete", 6, 0, 6):
        raise SystemExit(f"The historical shortcut results changed. Observed {results!r}")
    print("Ordinary cases matched 9/302. Compound cases split 0/6. Both shortcuts failed.")


if __name__ == "__main__":
    main()
