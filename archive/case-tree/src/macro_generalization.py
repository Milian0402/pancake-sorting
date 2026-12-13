"""Historical generalization probe with retired run-potential framing.

Concrete flip sequences and exact distances remain valid. Potential claims
import the ordinary-run proxy from ``reversed_pairs_optimum.py`` and do not use
Hunter's paired cyclic equivalence. See
``notebook/hunter-potential-correction.md``.

Does the palindrome macro generalize, or is it one family's trick?

src/reversed_pairs_macro.py verified an explicit uniform maneuver for
the all-reversed-pairs family: odd cuts up, the whole stack, odd cuts
down, length n-1 = nu-1, optimal at n = 4, 6, 8. The discharge lemma
needs maneuvers that COMPOSE on a general stack, so two questions:

  (i)  ROBUSTNESS: does it survive perturbation (some pairs correctly
       oriented, a spectator singleton inserted, pairs permuted)?
  (ii) RECURRENCE: do optimal sequences for OTHER hard instances (the
       worst-C witnesses of the bounded-depth planner) show the same
       odd-cut palindrome structure?

Exact distances come from meet-in-the-middle BFS, so every "optimal"
here is a true optimum, not a heuristic.

Run: PYTHONHASHSEED=0 python3 src/macro_generalization.py
"""

import sys
from collections import deque

sys.path.insert(0, "src")
from reversed_pairs_optimum import bidirectional, nu   # noqa: E402


def flip(state, k):
    return state[:k][::-1] + state[k:]


def macro(n):
    up = list(range(3, n, 2))
    return up + [n] + up[::-1]


def apply_seq(state, seq):
    for k in seq:
        state = flip(state, k)
    return state


def reversed_pairs(n):
    s = []
    for t in range(n // 2):
        s += [2 * t + 1, 2 * t]
    return tuple(s)


# ---- perturbation constructors ------------------------------------

def some_pairs_upright(n, upright_idx):
    s = []
    for t in range(n // 2):
        a, b = 2 * t, 2 * t + 1
        s += [a, b] if t in upright_idx else [b, a]
    return tuple(s)


def pairs_permuted(n, order):
    s = []
    for t in order:
        s += [2 * t + 1, 2 * t]
    return tuple(s)


def is_palindromic(seq):
    return seq == seq[::-1]


def odd_cut_shape(seq):
    """Describe how close a sequence is to the odd-cut palindrome."""
    odds = sum(1 for k in seq if k % 2 == 1)
    return f"len={len(seq)} palindrome={is_palindromic(seq)} odd-cuts={odds}/{len(seq)}"


def report(label, state):
    n = len(state)
    v = nu(state)
    try:
        seq = bidirectional(state, tuple(range(n)))
    except RuntimeError:
        print(f"  {label}: nu={v:.1f}  (no optimum found within cap)")
        return
    d = len(seq)
    plain = apply_seq(state, macro(n)) == tuple(range(n)) if n % 2 == 0 else False
    print(f"  {label}: nu={v:5.1f}  d={d:2d}  d-nu={d - v:+5.1f}  "
          f"plain-macro-sorts={plain}  {odd_cut_shape(seq)}")
    print(f"      optimal: {seq}")


def main():
    print("=== (i) robustness of the reversed-pairs family under perturbation ===")
    for n in (8, 10):
        print(f"-- n={n}")
        report("all reversed (baseline)", reversed_pairs(n))
        report("one pair upright", some_pairs_upright(n, {0}))
        report("two pairs upright", some_pairs_upright(n, {0, 2}))
        report("pairs permuted (reversed order)",
               pairs_permuted(n, list(range(n // 2))[::-1]))
        report("pairs permuted (swap two)",
               pairs_permuted(n, [1, 0] + list(range(2, n // 2))))
        print()

    print("=== (ii) do other hard instances show the same structure? ===")
    hard = [
        ("n=8 worst-C (greedy)", (0, 1, 4, 3, 6, 7, 2, 5)),
        ("n=8 worst-C (macro d5)", (1, 0, 3, 2, 5, 4, 7, 6)),
        ("n=9 worst-C (greedy)", (0, 4, 7, 6, 2, 1, 8, 3, 5)),
        ("n=8 worst-C (macro d3)", (0, 3, 2, 5, 4, 7, 1, 6)),
        ("n=10 worst-C (greedy)", (0, 5, 8, 7, 2, 1, 9, 4, 6, 3)),
    ]
    for label, st in hard:
        report(label, st)


if __name__ == "__main__":
    sys.exit(main())
