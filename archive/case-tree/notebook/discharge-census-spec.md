# Discharge census spec (2026-08-19)

Question the census answers: in batching-aware Hunter-style play, do
Case-3 surplus events outnumber free-pair boundary events at least 2:1
per game, so the 3/2 route's remaining debt can be discharged?

## Model

n = 2d pancakes, pairs (1,2), (3,4), ..., (n-1, n). Target: sorted
stack. A pancake is FREE if it is not adjacent (in the current stack)
to its target neighbor within its maximal target-consecutive run; a
BLOCK is a maximal run of >= 2 pancakes that is target-consecutive
(either orientation). S = number of free pancakes, B = number of
blocks. Potential nu = (3/2) S + 2 B.

## Play (candidate policy, greedy)

Repeat until sorted, choosing the applicable case for the current top
element t (top of stack) and its target successor s (the element that
must eventually sit adjacent to t on the appropriate side):

- Case 1 (1 flip, drop >= 1): t free, s free, s reachable so one flip
  joins them (flip at s brings s to top adjacent... implement as: flip
  to bring s to top when t was just placed under, standard Hunter
  case). Any 1-flip move that pairs two free pancakes or extends a
  block by one free pancake.
- Case 2 (3 flips, drop >= 3): t free, s free, generic positions:
  bring s up and join (3 flips).
- Case 3 (1 flip, drop = 2, SURPLUS +1): t's block and s's block can
  be joined by one flip (s's block at top-reachable end, orientations
  agree). Count this event: C3.
- Bad chain (batched): t's block must join s's block but the one-flip
  join is unavailable (wrong end / wrong orientation): instead of
  paying 3 flips per join, detect the maximal chain of blocks
  A0 (top block), A1, ..., Ar that are target-consecutive and
  consolidate with the batching macro at cost 2r+1 (gap A verified:
  arbitrary order, A0 on top, <= 2r+1). Drop = 2r. Debt +1. Count
  event: CHAIN(r).
- Free-pair boundary: a maximal bad chain whose next target-consecutive
  unit (beyond A_r) is an unformed partner pair (both elements free).
  Consolidating chain + forming/attaching the pair measured cost is up
  to 2r+5 (strip-verified worst case), i.e. debt up to 2. Count event:
  FPB. Record for each FPB the position in the game (flip index) so
  injectivity of a later assignment to C3 events can be eyeballed.

Exact flip sequences for the macro do not need to be replayed; the
census needs event COUNTS and total flips vs nu(initial). But the
simulator MUST play legal flips overall (verify final stack sorted,
flip count totals consistent) so the event stream is from real play,
not hand-waving. Where the greedy policy has choices, pick
deterministically (lowest target index first). PYTHONHASHSEED=0,
seeded RNG.

## Runs

1. Random permutations: n in {50, 100, 200}, 2000 permutations each
   (seeds 0..1999).
2. The anti-oriented domino ladder family (blocks pairwise reversed,
   ladder order) at n in {50, 100, 200} - the known adversarial family.
3. Report per run set: mean and min over games of (C3 count) /
   (FPB count) (min matters: discharge must work per game), the
   distribution of chain lengths r, total flips / n, and nu-accounting
   residual (total flips - (nu_init - 2) - debts + surpluses; should be
   <= O(1) per game if the accounting is right).

## Intended cross-check

Two implementations would independently report the mean and worst-case
ratios, chain-length histograms, flips per pancake and accounting residuals.
The critical question was whether free-pair boundary events ever exceeded
half the number of Case-3 events in any game. See the [outcome](three-halves-attack.md).
