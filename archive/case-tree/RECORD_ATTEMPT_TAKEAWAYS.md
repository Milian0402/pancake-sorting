# Record attempt, 2026-09-02/03: what we learned, what worked, where it stands

Goal: a proven upper bound for prefix-only pancake sorting below the published `18n/11`.
Result so far: no new bound. The value of the two days is that the question has moved from
"why is the repo stuck at two leaves" to a precise mathematical target with a proof
architecture and two proved lemmas. Details and all tables are in
`notebook/retained-material-successor-game.md`; this file is the summary.

## 1. Settled: the 18/11 approach cannot be pushed further

The whole family of methods this repository used (a case tree over the top of the stack,
observation splits, replacement words, a potential in singletons and blocks, bounded
credits) is pinned at exactly `18/11`. This is now witnessed, not conjectured:

- The published controller has an exact recurring cycle with net deficit that needs only
  hidden singletons: state, P1 leaf, P1+P2 leaf, same state, 18 flips for 11 singletons.
- The 1799/1100 route's last hard leaf `8-8c-n` recurs exactly through two P1 leaves.
- Every remaining lever was tried against a concrete adversary and lost: repayment at the
  next leaf (the adversary banks spare blocks), observing more at the successor (the
  singleton comb reappears with the same failure profile at every level), forcing early
  commitment (the hostile edges are born and used in consecutive episodes), one interior
  cut (holds through its ceiling).
- The mechanism is one configuration: a block whose top end is target-adjacent to a lower
  block's bottom end costs three flips to merge, `-905` at the facet, and free block ends
  are the only way the adversary can create it. Everything else in the game is profitable.

Takeaway: no more search inside this family can produce a record. Its correct write-up is a
theorem that explains why the constant has not moved since 2009.

## 2. The live route: Hunter's pairing potential, prefix only

Hunter proved `3n/2 + O(1)` with prefix and suffix reversals using `nu = 3F + 2B` (`F` free
partner pairs, `B` covered runs). For prefix reversals alone the facts are:

- Every permutation through `n = 12` sorts in at most `nu - 2` flips (exhaustive).
- The minimum running debt a strategy needs is bounded: 0, 1, 2, 2, 2 for `n = 4..12` with
  all moves, and 1, 2, 3, 3, 3 without run-breaking cuts. Three sizes in a row, no growth.
  This is the fact that makes a finite proof plausible: a bounded-debt strategy is exactly
  what a bounded-credit certificate proves.

Proved by hand this session:

- Ladder lemma: the only structures needing debt 3 through `n = 10` are uncovered ladders,
  and they need exactly 3 for every length by one uniform three-flip maneuver per pair.
- Strong parity lemma: uncovered runs are exactly the pairs `[2j-1, 2j]`; an aligned
  engine's exterior neighbors are singletons or covered values, never uncovered pairs. So
  the one move that costs 3 with no gain is unforceable, and an engine aligns only by
  absorbing a covered run, which pays at least +2 first.
- Reduction: once all pairs are joined the rest is burnt-pancake sorting, which Cohen-Blum
  does at exactly its potential. The theorem `f(n) <= 3n/2 + O(1)` reduces to a Phase-1
  budget identity, and every adversary structure is priced under it except one: the
  hand-off when the engine aligns while free pairs remain elsewhere.

## 3. What worked and what did not

Worked:
- The retained-material successor game (`src/rmsg.py`): exact replay of all 2,295 archived
  macros, then decisive negatives in minutes. Every "can this be re-accounted" question was
  answered by it.
- Exact fixpoints over all permutations (`src/hunter_debt.c`, `src/hunter_debt_neverbreak.c`):
  one C program, one run per size, the only positive evidence we have.
- Hand mathematics on the structures the data flagged.

Did not:
- Sweeping observation children beyond the first level (thousands of searcher runs to
  confirm a pattern visible after the first level).
- Deep best-first runs at 150M nodes; they only confirmed holds.
- The symbolic Hunter game in Python at token cap 4: the state space is millions and Python
  needs kilobytes per state. Cap 3 is an information limit (no root feasible at credit 3).
- Running jobs in parallel. Six solvers and two fixpoints at once took the machine down.

## 4. Where the record stands

Not achieved. The remaining work is one finite object: the engine game (top region up to a
small token cap, the engine end's colour, credit 3) solved completely, then replayed by the
repository's verifier and model checker. Cap 4 or 5 needs a compact C++ solver or a lazy
solver; Python cannot hold it. A hand proof of the hand-off interaction would shrink the
needed cap, and that is the mathematical question to think about next.

## 5. Artifacts

- `notebook/retained-material-successor-game.md`: full account, tables, lemmas.
- `src/rmsg.py`, `src/rmsg_census.py`, `src/rmsg_cycle_probe.py`, `src/rmsg_observe_close.py`
  with `tests/test_rmsg_replay.py` (sub-second, replays every archived macro).
- `src/record_case_search.cpp` gained `--debt=N`.
- `src/hunter_debt.c`, `src/hunter_debt_neverbreak.c`, `src/hunter_ladder_lemma.py`,
  `src/hunter_game.py`, `src/hunter_game_check.py`, `src/hunter_engine_game.py`.
- `data/rmsg/`: every result table referenced above.

## 6. Addendum (2026-09-03, mathematics only)

`notebook/unit-budget-and-orientation-game.md` sharpens the target and corrects
the route: the record needs debt below `3/11` per free pair (initial blocks are
prepaid, section 2 there), every unit of debt is charged to a "blocked" top and
the adversary's only weapon is the orientation of pairs realised by forced C1
moves (sections 3-4), and engine strategies provably cannot do the all-blocks
phase below `5/2` per block (section 6), so Cohen-Blum stays a black box there.
The open quantity is one number, `alpha*` (section 7).
