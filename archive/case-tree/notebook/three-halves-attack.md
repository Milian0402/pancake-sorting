# The 3/2 attack: batched bad chains (2026-08-19)

> **Historical notebook with a retired model.** The finite potential tables,
> tight-set classification, and greedy/lookahead conclusions below used
> ordinary linear `|a-b|=1` runs rather than Hunter's paired cyclic
> equivalence. Those claims are withdrawn and the named scanner has since been
> replaced. Concrete flip-word identities and explicitly signed-strip results
> remain valid in their stated models. Start with
> [`hunter-potential-correction.md`](hunter-potential-correction.md) for the
> corrected definitions, artifacts, and current boundary.

The proposal was to adapt Hunter's two-sided 3/2 bound
(arXiv 2211.14678, verified: h(k) <= 3/2 k + O(1) for prefix+suffix
reversals; prefix-only left open; Hunter calls 3/2 "a natural barrier")
to prefix-only by batching the one suffix-requiring case. Checker:
`src/check_three_halves_batching.py` (PYTHONHASHSEED=0).

## What is now machine-verified

**The monotone batching identity (their proven lemma): CONFIRMED.**
The recursive flip sequence P_1 = (1,3,2), P_r = (P_{r-1}+2, r+3, r+1)
maps A0 X1 A1 ... Xr Ar Y to Xr Ar A(r-1) ... A0 X1 ... X(r-1) Y in
exactly 2r+1 prefix flips. Replayed at concrete pancake level, r = 1..6,
30 randomized chunk-size trials each: identity exact, all chunks upright,
no reversal boundary ever cuts a block. So r spatially monotone bad joins
really do cost one unit of debt total, not r. This is a genuine
amortization discovery and it evades our pairing-attack wall honestly:
the paired local calculus we measured at exactly 2.0 was a
bounded-window calculus, and batching is unbounded-window.

**Gap A (arbitrary-order consolidation): CONFIRMED at r <= 6, exhaustive.**
(r <= 4 by the Python checker; r = 5, 6 by the validated C prober
src/strip_probe.c, including the full 2.21e9-state space at r=6 s=7.
Worst A0-top = 2r+1 at every spectator count; arbitrary-top = 2r+2.)
Their unproved lemma: r+1 compatible blocks, A0 on top, arbitrary stack
order, consolidate without splitting in <= 2r+1. In the signed-strip
model they reduced it to (blocks atomic, spectators atomic, all
orientations, all spectator counts 0..r+1), backward BFS over the full
state space says the worst case from an A0-top start is exactly 2r+1
for r = 1, 2, 3, 4. Two structural facts fall out:
- The bound is tight (worst case equals 2r+1, no slack anywhere).
- A0-on-top is load-bearing: from arbitrary top chunks the worst case
  is 2r+2 once there are >= 2 spectators.

**Gap B (chain ending at a free pair, target 2r+3): REFUTED as stated.**
Exhaustive BFS in the same model, pair modeled as two single pancakes
that must extend the consolidated chain (both pair-end conventions
tested): worst case from A0-top starts is 2r+4 with <= 2 spectators and
**2r+5 with 3 spectators** (r = 1, 2; witnesses in the checker output,
e.g. `A0+ s p s A1+ A2+ s q` needs 9 at r=2). So the debt at a free-pair
boundary is up to **2**, not the 1 their Case-2 arithmetic assumed; even
their claimed-achievable 2r+4 is beaten by adversarial placement.

**Debt is CONSTANT in r (C prober, 2026-08-19): worst = 2r+5 exactly at
r = 1, 2, 3** (s swept 0..5, both conventions; r=1 reaches 7 once s >= 3,
which the Python's small s-range missed; r=3 worst witness
`A0- s A1+ A2+ A3+ s q s p` at 11, the direct analogue of the r=2 one).
Nothing reaches 2r+6. So the boundary debt does not grow with chain
length: the discharge framing is well-posed at exactly 2 units per
free-pair boundary.

## Where the program stands

The conditional theorem survives with worse constants at the boundary:

- flips(bad chain + good join) = paid exactly (verified arithmetic).
- flips(bad chain + free pair) carries debt up to 2 in the
  no-splitting model.

The whole 3/2 program now rests on ONE surviving statement: a
discharging lemma assigning each free-pair chain ending up to two units
of Case-3 surplus, injectively.

**Route B (split-allowing recount): KILLED 2026-08-19.** Exact
pancake-level optima over all 181 worst-distance A0-top witnesses
(src/split_recount_probe.py, data/split_recount_probe.tsv): allowing
block splits recovers 2r+3 on 64 witnesses and lands at 2r+4 covered
by nu-drop on 115 more, but the two printed 3-spectator witnesses
(`A0- s A1+ A2+ s q s p`, `A0+ s p s A1+ A2+ s q`) stay at exactly 9
flips against budget nu_drop+1 = 8, at block sizes 2 and 3 alike. So
splitting narrows the obstruction to exactly those two boundary shapes
but does not remove it. Useful structure for the discharge: the
uncovered set is tiny and explicit. Caveat: split gains at size 2 are
not always size-robust (one r=1 recovery reverts at size 3); no
positive split result generalizes beyond tested sizes.

Consistency note: our informational-wall analysis put the capped prize
in [4/3, 3/2) and the restart law at sigma(cap K) = 1/(K-1). Hunter's
"3/2 natural barrier" and this batching route (unbounded window, i.e.
cap -> infinity) both sit exactly at that boundary. Three independent
sessions (refusal ledger, guarded continuation witnesses in PR #11,
this batching route) have now reduced to the same shape: a density /
discharging statement about who owns the continuation at a boundary.
That is the delivery-point kernel.

## Next moves

1. Measure the free-pair boundary density: in Hunter-style play, how
   often does a maximal bad chain end at a free pair rather than a good
   join? If Case-3 events outnumber free-pair endings 2:1 with an
   injective assignment, 3/2 closes. This is a finite question on the
   champion's 558-leaf census first, then general.
2. Test the 2r+5 witnesses as the sharpest known
   adversarial configurations.

## Census status (2026-08-19)

Two attempts to run the [planned census](discharge-census-spec.md) ended
before collecting measurements.

A quick structural census written in their place
(src/census_discharge_structural.py) is a DOCUMENTED KILL: it measures
initial configurations, and a random permutation has only ~2
target-adjacencies total, so it sees no blocks and therefore no
junction events (mean C3 = 0, mean FPB = 0 at n = 50/100/200). The
discharge lemma's events live in mid-play structure. A real play
simulator is still the missing measurement.

Worth keeping from the failure: the block structure the discharge
argument operates on is manufactured by the player's own chase order,
not handed to it by the adversary. That is an argument against
expecting a purely density-based obstruction, and in favour of the
scheduling route.

## Play census verdict (2026-08-19): the naive density discharge fails on the ladder

Instrument: src/census_discharge_play.py (my own greedy player and
event classification, NOT a faithful port of Hunter's four cases; every
game plays legal prefix flips and asserts the stack ends sorted).
Surplus merge = one flip that nets a new adjacency (the good-join,
Case-3 analogue). Debt merge = the wrong-end situation needing a
repositioning flip first (two flips for one adjacency). Output:
data/discharge_census/play_census.txt.

Density (the discharge lemma's necessary condition, surplus >= 2*debt):

| family | surplus/debt mean | min | games failing 2:1 |
| --- | ---: | ---: | --- |
| random n=50 (400) | 2.91 | 1.42 | 57 of 400 |
| random n=100 (200) | 2.92 | 1.74 | 8 of 200 |
| random n=200 (60) | 3.06 | 1.93 | 1 of 60 |
| anti-oriented ladder n=50/100/200 | 1.00 / 0.96 / 0.98 | - | 1 of 1, every size |

**The known adversarial family sits at ratio ~1, half of what a
counting discharge needs, at every size tested.** On random inputs the
ratio concentrates above 2 as n grows (failures 57/400 -> 8/200 ->
1/60), so the obstruction is adversarial, not typical.

Reading, stated conservatively: this is evidence against a PURELY
DENSITY-BASED discharge. It is not a refutation of the discharge lemma,
because the classification here is mine rather than the route's exact
event set, and because the lemma may still hold via scheduling (route
A's reordering freedom) rather than counting. What it does say is that
any surviving proof must earn its charge from the schedule, on exactly
the ladder-like configurations where surplus and debt arrive one for
one.

Also measured, and NOT a bound of any kind: this greedy player sorts
random permutations in 1.229/1.242/1.239 n flips on average at
n = 50/100/200 (max observed 1.400 n) and the ladder family in 0.75 n.
These are average-case measurements on specific instances, not
worst-case guarantees, not proofs, and not record claims: the record
18n/11 and the target 3n/2 are worst-case statements over all inputs,
which no simulation can establish.

## RETIRED: exhaustive test of the run-based proxy (2026-08-19)

This section through the later tight-set discussion records output from the
retired ordinary-run proxy. It is not a test of Hunter's potential. The current
`src/exhaust_potential_gap.c` implements the corrected model and does not
reproduce the historical `n=12` table below.

The route's claim is `flips <= nu(initial) + O(1)` with
`nu = 1.5 S + 2 B`, which implies `f(n) <= 1.5n + O(1)` because
`nu <= 1.5n` always. That claim is stronger than the bound, and it is
exactly checkable: compute the EXACT prefix-reversal distance d for
every permutation by complete backward BFS, then maximize d - nu.

Instrument: src/exhaust_potential_gap.c (cc -O2). Validation: it
reproduces the known pancake numbers f(4..10) = 4, 5, 7, 8, 9, 10, 11
exactly, which is the strongest instrument check available here.

Result, M(n) = max over all permutations of (2d - 3S - 4B), so
M(n) <= 2c means d <= nu + c everywhere:

| n | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| M(n) | -1 | 0 | 0 | 1 | 1 | 1 | 1 | 1 |

**d <= nu + 0.5 for EVERY permutation through n = 11, with the constant
flat from n = 7 onward.** Instrument validation extends too:
f(11) = 13, again the known value. Extremal witnesses are the
reversed-run families (`0 2 1 5 4 3 9 8 7 6` at n = 10 with d = 8;
`0 2 1 4 3 7 6 5 10 9 8` at n = 11 with d = 10). n = 12 running
(479M states).

What this does and does not say. It is a necessary condition for the
route and the first exhaustive confirmation of it: the true optimum
never exceeds the potential by more than half a flip, so nothing in the
small cases falsifies the potential form. It is NOT the lemma: the
lemma needs a CONSTRUCTIVE strategy attaining that in general, and
optimal play is not a strategy anyone has proven schedulable. It is
also not asymptotic evidence on its own, since small n cannot separate
1.5 from 1.636.

Correction to the previous entry's framing: the play census measured
one-flip versus two-flip merges (general wrong-end density), which is
NOT the same event as a free-pair boundary. The ladder's ratio of ~1
therefore says less than that entry implied. Note also that the ladder
comfortably satisfies the target inequality: its nu is n (all pairs
formed, S = 0) and the player sorts it in 0.75n flips. The ladder is
adversarial for one proof strategy's bookkeeping, not for the bound.

## RETIRED: n=12 proxy confirmation and constructive gap (2026-08-19)

**Necessary condition, extended: d <= nu + 0.5 through n = 12.** The
exhaustive sweep finished the 479M-state level (f(12) = 14, again the
known pancake number, so the instrument stays validated). M(n) is flat
at 1 for n = 7, 8, 9, 10, 11, 12: six consecutive sizes. Nothing
exhaustively checkable falsifies the potential form of the route.
Extremal witness at n = 12: `0 2 1 4 3 7 6 5 11 10 9 8` with d = 10.

**But a simple strategy does not attain it.** src/constructive_gap.c
runs the greedy player of src/census_discharge_play.py (ported to C,
zero failures, every game verified sorted) over EVERY permutation and
reports C(n) = max(2*flips - 3S - 4B), so C(n) <= 2c means the PLAYER
satisfies flips <= nu + c:

| n | 4 | 5 | 6 | 7 | 8 | 9 | 10 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| optimal play, M(n) | -1 | 0 | 0 | 1 | 1 | 1 | 1 |
| greedy player, C(n) | -1 | 0 | 2 | 2 | 2 | 5 | 6 |
| player excess over optimal, E(n) | 1 | 2 | 4 | 4 | 5 | 7 | 8 |

The two rows separate. Optimal play holds a flat constant of 0.5; the
greedy player is already at 3.0 by n = 10 and climbing, and its excess
over optimal reaches 8 flips at n = 10. Worst-C witness at n = 10 is
not a reversed-run family at all but a scrambled state
(`0 4 7 6 2 1 8 3 5` at n = 9), i.e. the greedy player's failures are
not confined to the structured extremal instances.

**What this locates.** The route's inequality is true of the OPTIMUM
and false of NAIVE play, and the discharge lemma is precisely the claim
that some constructive schedule closes that gap. So the remaining lemma
is not a formality: it is carrying real weight, and any proof attempt
that reasons as though greedy chase order suffices is attacking the
wrong statement. Caveat, stated plainly: the greedy player here is my
own heuristic, not the route's strategy, so this calibrates the
difficulty rather than refuting anything.

## The maneuver the optimum uses, and why naming it is not enough (2026-08-19)

n=11 extends the constructive gap: greedy C(11) = 7, i.e. flips <=
nu + 3.5, still climbing while the optimum stays at nu + 0.5.

**What the optimum does differently** (src/diff_optimal_vs_greedy.py,
worst-C witnesses at n = 8 and 9, exact BFS paths against replayed
greedy paths): the optimum spends NULL-PROGRESS SETUP FLIPS. On the
n = 9 witness `0 4 7 6 2 1 8 3 5` its potential goes
11.5, 11.5, 10.5, 10.5, 10.5, 9.5, 8.0, 6.0, 4.0, 2.0: three flips buy
nothing measurable, and the tail is three consecutive 2.0 drops, i.e. a
cascade of block-block merges. The greedy player instead takes the
immediate 1.5 drops (singleton attachments), never assembles the
cascade, and then hits states where its own move set is empty and its
classical fallback fires, which can RAISE the potential (greedy's nu
goes 6.0 -> 7.5 at step 9). That is the batching idea appearing
independently in exact optimal play: invest setup, then cascade.

**Naming it did not close the gap.** src/lookahead_gap.c implements the
rule directly (depth-3 lookahead maximizing potential drop per flip, so
null flips are accepted when they unlock a cascade). It does not
terminate on a large fraction of inputs: 18,731 guard trips at n = 8,
and the worst cases are exactly the ladder-like states
(`1 0 3 2 5 4 7 6`), where every move scores equally and the player
cycles. The C(n) values it reports are therefore meaningless as a
comparison and are not quoted here.

The instructive part is WHERE it fails: the same anti-oriented
ladder family that broke the density condition. Investing setup flips
is the right idea and is provably what optimal play does, but turning
it into a strategy requires deciding WHICH setup flip when they all
look alike, which is the scheduling question the discharge lemma asks.
Three independent instruments have now failed at the same place, which
is evidence the kernel is real rather than an artifact of any one
framing.

Instrument note: the greedy player's adjacency count can dip because
its classical fallback guarantees suffix progress, not adjacency
progress. Verified, not a bug (play() and the trace agree exactly on
flip counts, every game ends sorted).

## The macro planner: planning depth versus the potential constant (2026-08-19)

The naive lookahead cycled because it scored single flips. The proper
fix is a change of unit, not a tie-break hack: plan a whole MACRO, a
flip sequence of length <= D that ENDS in a strict potential drop, and
commit to it. Then nu strictly decreases once per macro, so termination
is automatic, and null setup flips are allowed inside a macro exactly
when they buy a cascade. That is the batching idea expressed as a
scheduling rule. Instrument: src/macro_gap.c, run over EVERY
permutation, ZERO failures at every depth tested (the termination
argument holds in practice as well as on paper).

C(n) = max(2*flips - 3S - 4B), so the entry is the constant c in
flips <= nu + c, doubled. The optimum's own value is 1 (nu + 0.5).

| n | depth 3 | depth 4 | depth 5 | depth 6 | optimum |
| --- | ---: | ---: | ---: | ---: | ---: |
| 4 | 0 | 0 | 0 | 0 | -1 |
| 5 | 1 | 0 | 0 | 0 | 0 |
| 6 | 2 | 2 | 1 | 1 | 0 |
| 7 | 3 | 2 | 1 | 1 | 1 |
| 8 | 4 | 4 | (running) | | 1 |
| 9 | 5 | | | | 1 |

Two things are visible. First, depth pays: at depth 3 the constant
grows exactly as n-4 (linear, i.e. a 2n-class algorithm), while depth 5
and 6 both reach the optimum's constant of 1 at n = 6 and 7. Second,
depth 5 and depth 6 agree wherever both are known, which is weak
evidence that the useful macro length saturates rather than growing
without bound.

The decisive open number is C(8) at depth 5. If it stays at 1, a
bounded-depth macro planner matches the optimum's constant across
n = 6, 7, 8 and becomes a genuine CANDIDATE STRATEGY for the route,
measured on small n: not a proof, not asymptotic evidence, and not a
record claim. If it rises to 2 or beyond, then required planning depth
grows with n, which would say the discharge lemma cannot be realized by
any bounded-lookahead local rule and needs global scheduling. Either
answer is worth having, and the second would be the sharper statement
of the kernel.

### The decisive number: C(8) at depth 5 is 2, and its witness names a family

Depth 5 holds the optimum's constant at n = 6, 7 but rises at n = 8,
and the worst case is `1 0 3 2 5 4 7 6`: every partner pair FORMED but
REVERSED. Note this is a different family from the anti-oriented
alternating ladder, which the planner finds easy (it sorts ladders in
3, 3, 6, 6 flips at n = 4..10, far under nu).

Measured on the all-reversed-pairs family directly (single instances,
so n reaches 20; nu = n exactly for this family since S = 0):

| n | 4 | 6 | 8 | 10 | 12 | 14 | 16 | 18 | 20 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| depth 3 and 4 | 4 | 7 | 10 | 13 | 16 | 19 | | | |
| depth 5 and 6 | 4 | 6 | 9 | 11 | 14 | 16 | 19 | 21 | 24 |
| nu | 4 | 6 | 8 | 10 | 12 | 14 | 16 | 18 | 20 |

Depth 3 sits at exactly 1.5n - 2. Depth 5 improves it to about 1.2n,
and depth 6 changes nothing at all. Against nu = n, the excess grows
LINEARLY: flips - nu runs 0, 0, 1, 1, 2, 2, 3, 3, 4 at n = 4..20.

**This is a linear separation between bounded-depth planning and the
optimum.** The exhaustive sweep proved d <= nu + 0.5 for every
permutation through n = 12, so on this family the optimum needs about
n flips while the bounded-depth planner needs about 1.2n, and the gap
widens without bound. Deeper planning stops helping (5 and 6 agree
everywhere).

**What it says about the kernel.** The discharge lemma cannot be
realized by a bounded-lookahead local rule of this kind: no fixed
planning depth attains flips <= nu + O(1). Whatever schedules the
setup flips has to reason globally, across a number of pairs that grows
with n. That is now a measured statement rather than an intuition, and
it is the sharpest form of the delivery-point kernel this campaign has
produced.

Stated conservatively: this rules out one natural family of strategies
(best potential-drop-per-flip macros of bounded length, committed to
whole), not every local rule. A different local invariant could still
work. But any proof of the discharge lemma now has to explain what
global information the scheduler uses, because bounded local
information provably does not suffice here.

## The family's uniform macro, and why bounded planning cannot find it (2026-08-19)

Extracting exact optimal sequences on the all-reversed-pairs family
(src/reversed_pairs_optimum.py, meet-in-the-middle BFS) gives a clean
palindrome:

    n=4  [3, 4, 3]
    n=6  [3, 5, 6, 5, 3]
    n=8  [3, 5, 7, 8, 7, 5, 3]
    n=10 [3, 5, 7, 9, 10, 9, 7, 5, 3]

General form: the odd cuts 3, 5, ..., n-1 ascending, then the whole
stack n, then the same odd cuts descending. Length exactly n-1.

Both halves of the claim are machine-checked
(src/reversed_pairs_macro.py):

  * OPTIMAL: exact BFS gives d = 3, 5, 7 at n = 4, 6, 8, equal to the
    macro length n-1 each time.
  * UNIFORM: replay sorts the family for every even n through 40, always
    in exactly n-1 flips. Since nu = n on this family, the macro comes
    in at nu - 1: it BEATS the 3/2 route's budget here by one flip.

**Why bounded lookahead provably cannot find it.** The macro's length
grows with n, and its first half buys almost nothing locally. At n = 10
the potential runs 10.0, 9.5, 9.5, 9.5, 9.5, 9.5, 8.0, 6.0, 4.0, 2.0:
five flips buy half a unit between them, then the last four buy six.
Any planner with fixed depth D sees only the flat stretch and takes a
locally better move instead, which is exactly the linear separation
measured in src/macro_gap.c (~1.2n at depth 5 and 6 alike).

**This is the kernel stated sharply.** The scheduler must commit to a
plan of length Theta(n) whose first half shows no local progress. That
is what "global scheduling" means here, concretely, and it explains the
whole chain of failures: the density census, the naive lookahead, and
the bounded macro planner all failed for the same reason.

It is also a real proof ingredient rather than a measurement: an
explicit uniform maneuver, verified optimal on small n and verified
correct to n = 40, for the family that most resists the route. The
remaining work is whether such maneuvers can be scheduled together
across a general stack, which is the discharge lemma itself.

## Generalization: two maneuver families, both global (2026-08-19)

Instrument: src/macro_generalization.py (meet-in-the-middle BFS, so
every "optimal" below is a true optimum).

**(i) The palindrome survives perturbation, compositionally.** On the
reversed-pairs family with one pair turned upright, the optimum is
`[4, 2, 5, 7, 9, 10, 9, 7, 5]` at n = 10: a two-flip local fix followed
by the palindrome started one cut later. Permuting two pairs gives
`[5, 7, 9, 10, 9, 7, 5]`, the palindrome again with a shifted starting
cut. So the maneuver is parameterized by where the unresolved part
begins, and short local repairs compose in front of it. That is the
shape a scheduling primitive needs.

**(ii) The instances that break naive players are NOT the binding
ones.** The worst-C witnesses of the greedy and macro planners sit at
d - nu between -2.0 and -4.0, comfortably inside the budget. They are
hard for weak players, not tight against the potential. The binding
instances are the ones the exhaustive sweep flagged: the reversed-RUN
families at d = nu + 0.5.

**(iii) The binding family uses a different maneuver, and it is
blatantly global.** Optimal sequences for the exhaustive sweep's
extremal witnesses:

| instance | nu | d | optimal sequence |
| --- | ---: | ---: | --- |
| `0 3 2 1 6 5 4` | 5.5 | 6 | `[7, 5, 7, 5, 7, 3]` |
| `0 3 2 1 7 6 5 4` | 5.5 | 6 | `[8, 6, 8, 6, 8, 3]` |
| `0 2 1 5 4 3 8 7 6` | 7.5 | 8 | `[2, 9, 5, 9, 7, 9, 5, 2]` |
| `0 2 1 5 4 3 9 8 7 6` | 7.5 | 8 | `[2, 10, 6, 10, 8, 10, 5, 2]` |

Every one of them alternates the FULL-STACK flip with descending cuts,
using the whole-stack flip exactly three times. A full-stack flip is
the most non-local move available: it changes nothing about the local
structure at the top, it repositions everything. No bounded-window
analysis will propose it, and no local potential argument prices it.

**The synthesis.** Both families that matter here are solved by
Theta(n)-length structured maneuvers built on global moves: the
reversed-pairs family by the odd-cut palindrome, the extremal
reversed-run family by whole-stack shuttling. This is the same wall the
campaign measured earlier from the other side, when the reveal game's
token cap made the barrier informational rather than combinatorial. The
discharge lemma needs a scheduler that reasons about the whole stack,
and we now have two explicit, verified maneuver families it would have
to contain.

## External all-block lemma: VERIFIED, and it is one flip stronger (2026-08-19)

A further conjecture was the ALL-BLOCK LEMMA: when S = 0 (every
pair formed, blocks in any order and orientation), the B blocks combine
into one target-cycle run in at most 2B - 2 prefix reversals, so the
no-free-pancake phase pays exactly and orientation is not an
obstruction there.

Checked exhaustively (src/all_block_lemma_check.c): complete backward
BFS over all n! permutations from the goal set of single cyclic runs,
then every all-blocks configuration (B! * 2^B of them) tested.

| B | n | configs | worst distance | bound 2B-2 | verdict |
| ---: | ---: | ---: | ---: | ---: | --- |
| 2 | 4 | 8 | 1 | 2 | HOLDS |
| 3 | 6 | 48 | 3 | 4 | HOLDS |
| 4 | 8 | 384 | 5 | 6 | HOLDS |
| 5 | 10 | 3,840 | 7 | 8 | HOLDS |
| 6 | 12 | 46,080 | 9 | 10 | HOLDS |

**The lemma holds, with one flip of slack everywhere: the true worst
case is 2B - 3, not 2B - 2.** (Confirmed through B = 6, the full
479M-state level.) The worst configurations are the
reversed-pairs family with one pair left upright
(`1 0 3 2 5 4 7 6 8 9` at B = 5), which is the same family our own
maneuver work identified as extremal. Two independent lines converging
on the same configurations is a good sign that this family is the real
extremal object of the S = 0 phase.

The corrected batching calculation shows that maximal bad chains
are NOT independent objects, because intervening material (another
block, half of a split pair) may be needed to pay for more than one
chain operation. That agrees exactly with what this repo measured from
the other direction: no bounded-depth local planner attains nu + O(1),
and the optimal maneuvers are global. Two sessions, two methods, same
conclusion.

Net effect on the route: the S = 0 phase is now proved (by them) and
independently verified (here), and the surviving gap is the MIXED
phase, states with both free pairs and blocks. That is a sharper and
smaller target than the free-pair boundary framing we started from.

## RETIRED: proxy tight set, enumerated and characterized (2026-08-19)

The permutations that ATTAIN d = nu + 0.5 are the only ones that bind
the route's inequality; everything else has slack. Instrument:
src/tight_set_enumerate.c (complete backward BFS, then every
permutation classified by run-length signature).

| n | tight members | of n! | all runs descending |
| ---: | ---: | ---: | ---: |
| 7 | 1 | 0.0198% | 100% |
| 8 | 2 | 0.0050% | 100% |
| 9 | 6 | 0.0017% | 100% |
| 10 | 11 | 0.0003% | 100% |

**The tight set is tiny and is exactly one shape class.** Every member,
at every size, has the form `0` followed by maximal DESCENDING runs
partitioning 1..n-1: `0 3 2 1 6 5 4`, `0 4 3 2 1 9 8 7 6 5`,
`0 2 1 5 4 3 9 8 7 6`, and so on. Not one member of the tight set has
an ascending run anywhere. Run-length signatures at n = 10 are
4.3.2.1 (6 members), 6.3.1 (2), 5.4.1 (2), 3.3.3.1 (1).

**Shuttling is uniform on the two-run half of the family.** Optimal
sequences extracted for all 20 tight members at n = 7..10:

  * The d = 6 members (shape `0 | run | run`) are 10 of 20, and ALL TEN
    have the shuttle form: exactly three full-stack flips, evenly
    spaced, e.g. `[10, 8, 10, 7, 10, 4]` for `0 4 3 2 1 9 8 7 6 5`.
    The macro is [n, a, n, b, n, c] with the cuts determined by the run
    lengths.
  * The d = 8 members (three runs) are mixed: 4 of 10 show the same
    shuttle form with a small prefix and suffix flip, e.g.
    `[2, 10, 6, 10, 8, 10, 5, 2]`.

Caveat, and it matters: the extractor returns ONE optimal path per
instance, so a member printed without the shuttle form may still admit
a shuttle-form optimum. The 14 of 20 figure is a lower bound on shuttle
coverage, not an upper bound on anything.

**Why this is the strongest ingredient so far.** The binding cases of
the 3/2 inequality are not a vague adversarial class: they are a
handful of explicitly describable permutations, all of one shape, and
at least the two-run half of them is solved by a single parameterized
maneuver. Combined with the externally proved all-block lemma (verified
here at 2B-3, one flip better than claimed), the phases now stand as:
S = 0 proved, the tight extremal set characterized and half of it
covered by a uniform macro, and the mixed phase still open. That mixed
phase is the discharge lemma, and it remains unproved.

## Shuttle word identity, with retired potential framing (2026-08-19)

The six-flip identity in this section remains correct. Its classification as a
Hunter-tight family and the `nu+0.5` accounting are withdrawn because `nu`
here is the ordinary-run proxy.

**Statement.** Let T(a,b) be the two-run tight shape: `0`, then a
descending run of length a, then one of length b, with n = a+b+1. Then

    SHUTTLE(a, b) = [n, n-2, n, b+2, n, a]

sorts T(a,b) in exactly six prefix flips, for all a, b >= 2.

**Verification** (src/shuttle_macro_lemma.py): replayed for all 666
instances with n <= 40. Every one sorts, always in exactly 6 flips, and
every T(a,b) has S = 1, B = 2, hence nu = 5.5, so the cost is exactly
nu + 0.5 in all cases. Optimality spot-checked by exact
meet-in-the-middle distance: optimal at (3,3), (3,4), (4,3), (5,3),
(4,5), (6,3), i.e. on every tight member checked. The one exception is
the degenerate T(2,2) at n = 5, where the exact distance is 5 and the
macro spends 6; T(2,2) is not a tight member (it has slack the other
way), so the lemma is unaffected.

Two consequences. The cost is a CONSTANT six flips however large n
grows, which is why every two-run tight member had d = 6. And the macro
uses the full-stack flip three times, so no bounded-window analysis can
express it, which is the separation measured in src/macro_gap.c.

**The three-run members admit shuttle optima too.** Complete
enumeration of ALL optimal paths at n = 9 (backward BFS, then every
distance-decreasing path): each of the three three-run tight members
has 80, 86 and 88 optimal paths respectively, of which 12, 8 and 8 are
shuttle-form (exactly three evenly spaced full-stack flips), e.g.
`[2, 5, 9, 7, 9, 5, 9, 2]`. So the earlier 14-of-20 figure was indeed
an artifact of extracting one optimum per instance: shuttle form is
available for EVERY tight member at n = 7, 8 and 9. At n = 10 seven of
eleven are confirmed by single-path extraction and the remaining four
are untested (complete path enumeration there needs the 3.6M-state BFS
in C rather than Python).

**Status of the extremal cases.** The binding cases of the route's
inequality are now understood constructively: a tiny explicit family,
one shape class, with a closed-form maneuver for the two-run half
verified to n = 40 and shuttle-form optima available for the rest at
every size fully enumerated. This is an ingredient, not the lemma. The
mixed phase remains open and the record is unchanged.
