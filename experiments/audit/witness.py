"""Smallest lexicographic nine-pancake instance in this scan where PR wins
and a missing-consecutive-pair count certifies the PR path is shortest."""

from compare import ff
from itertools import permutations


def gaps(p):
    # The virtual plate carries label n. A prefix reversal changes at
    # most one unordered adjacency including the one against this plate.
    return sum(abs(a - b) != 1 for a, b in zip(p, p[1:] + [len(p)]))


def find():
    for t in permutations(range(9)):
        p = list(t)
        ours, pr = ff(p)
        if len(ours) > len(pr) == gaps(p):
            print("Input", p)
            print("Our plan", ours)
            print("PR", pr)
            print("Lower bound", gaps(p))
            return
    raise AssertionError


if __name__ == "__main__":
    find()
