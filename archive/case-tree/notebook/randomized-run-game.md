# A randomized run player, and what a record now needs

**Status.** No new upper bound is claimed. This note moves the attack from the
unit game to the run game of `notebook/two-pairings.md` (score `t + 2r`, any
glue of two runs counts) and makes the player choose at random. That removes
the adversary's main lever in every earlier note, the forced landing: a loose
top value can glue onto either target neighbour, so the player, not the
adversary, decides where most cuts fall. The resulting player is the most
robust one found so far, and the record reduces to a statement about the
early part of its play, with about four times the slack the data shows. One
structural lemma (traps) is proved. What is missing is again a control on how
long flips recreate the hard configurations.

## 1. The player

`rgr_S` in `src/run_game.c` (seed `S`): if the top value can be glued onto a
target neighbour standing at the top of its run, glue onto one of them chosen
uniformly at random; otherwise flip at a uniformly random run boundary after
which such a glue is available, or at any run boundary if there is none. It
never cuts inside a run. Its score is `min_t (t + 2 r_t)`, reported minus
`nu_0` like a unit-game debt; `rgavgK` is the mean over seeds `1..K`. 40 plays
were replayed independently as complete sorting words (cuts applied, runs read
off, Theorem 2.1 and the finishing flips of `src/unit_game.py`).

| attack | result |
| --- | --- |
| stored hard stacks | mean `-38` to `-65` at 80 to 240 pancakes |
| grower against `rgavg8` (2,000 tries and 2,000 polishing moves per size) | never above `-3`; `-35` at 160 (`-0.44` per pair), falling steadily |
| annealing `rgavg8`, 40 pancakes, 300,000 steps | best `-6` |

These attack the eight seeds the adversary knows, which overstates the
expectation (`notebook/parity-and-randomized-play.md`, section 3), and they
are still negative at every size. On the stack the grower ended with, the
player sorts in about `1.28 n` flips; the record is `1.64 n`.

## 2. Where the waste is

`profile` in `src/run_game.c` records, over 16 seeds, the wasted flips (flips
that glue nothing) after each tenth of the `n - 1` glues:

| stack | 10% | 20% | 30% | 40% | 50% | 60% | 70% | 80% | 90% | 100% | best glues minus waste |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| grown against `rgavg8`, 160 | 0.0 | 0.2 | 1.4 | 3.4 | 5.9 | 10.2 | 17.0 | 24.2 | 31.8 | 40.5 | `0.741 n` |
| grown against the greedy, 160 | 0.0 | 0.3 | 1.3 | 3.1 | 5.6 | 8.8 | 14.2 | 20.7 | 28.6 | 36.9 | `0.763 n` |
| grown against `rand3`'s mean, 240 | 0.2 | 0.8 | 1.7 | 4.9 | 8.8 | 13.8 | 22.5 | 31.9 | 43.9 | 56.6 | `0.748 n` |
| random, 160 | 0.0 | 0.4 | 1.5 | 3.0 | 6.1 | 9.9 | 14.4 | 21.6 | 29.5 | 37.9 | `0.745 n` |

The adversary's stacks look like random stacks to this player, and almost all
the waste comes at the end, when few loose values are left.

## 3. What a record needs

For a play that never cuts inside a run, from a stack without adjacencies,
`r_t = n - m_t` where `m_t` counts the glues so far, so Theorem R gives
`f <= 2n - (m_t - i_t) + 4` with `i_t` the wasted flips. Stopping after the
`M`-th glue, a record follows from an expected waste

```text
E[i] <= M - (4/11 + eps) n
```

for a randomized player (some outcome of the coins is at least as good as the
expectation). In particular:

| stop after | expected waste allowed | per glue | measured (stacks above) |
| --- | ---: | ---: | ---: |
| `0.5 n` glues | `0.136 n` | 0.27 | about `0.037 n` (0.07 per glue) |
| `0.6 n` glues | `0.236 n` | 0.39 | about `0.06 n` (0.10 per glue) |
| `0.7 n` glues | `0.336 n` | 0.48 | about `0.10 n` (0.15 per glue) |

So it is enough to show that **in the first 70% of its glues the player wastes
at most about one flip for every two glues, on average**; it wastes about one
for every seven. Nothing about partner matchings, parked pancakes or the end
of the play enters.

## 4. Traps

Call a run `u` a *trap* if every target neighbour of its bottom value lying
outside `u` belongs to a run of length at least 2 and sits at the end of that
run farther from `u` in the stack.

**Lemma T.** Flip the prefix that ends with the run `u`, so that `u` comes to
the top, reversed. Afterwards a glue is available exactly when `u` was not a
trap before the flip. At any moment there are at most `2 rho` traps, where
`rho` is the number of runs of length at least 2.

*Proof.* After the flip the top value is `u`'s old bottom value `b`. A glue
needs an outer target neighbour `w` of `b` that is a single value or the top
value of its run `W`. If `W` lies below `u` it is not moved, and `w` is its
top value exactly when it is the end nearer to `u`. If `W` lies above `u` it
is inside the reversed prefix, so its ends change roles, and `w` is its top
value afterwards exactly when it was its bottom value, again the end nearer to
`u`. When the flip is itself a glue, the old top run merges with the target's
run; checked case by case, the rule still holds (the old top value was the far
end of its run, or a single value, and the target's run keeps its far end at
the bottom). For the count: a trap uses, for at least one outer neighbour of its
bottom value, an end of a long run whose outer neighbour is that value; a long
run has two ends, each with one outer neighbour, and a value is the bottom
value of at most one run. QED.

Checked on 5,687 lifts in random positions reached by never-break flips.

Every flip brings the run directly above its cut to the top, and a glue onto
`y` is the flip that brings up the run standing directly above `y`. Hence:

**Corollary T1.** In a play that never cuts inside a run, the top is stuck
exactly when the previous flip brought up a trap. While runs outnumber
`2 rho` there is always a run that is not a trap, and a player that lifts such
a run when stuck wastes exactly one flip for each glue that exposed a trap.

So the waste of such a player is the number of glues whose target has a trap
standing directly on it. A trap needs a long run pointing the wrong way at
it, and there are at most two per long run, so early in the play, when most
runs are single values, traps are scarce. If the runs a glue exposes behaved
like random runs, the waste rate would be at most `2 rho / r`.

## 5. Where the argument stops

Two things are missing.

1. **Traps are recreated by long flips.** Whether a run is a trap depends on
   which end of each neighbouring run is nearer to it, and reversing a prefix
   swaps those roles for every run inside it and moves the run's bottom value
   to its other end. So one long flip can turn many non-traps into traps, and
   the count `2 rho` bounds the traps present at any moment, not how often the
   adversary can put one under the next target.
2. **Even the heuristic is too weak.** If every glue exposed a run that is a
   trap with probability `2 rho / r`, with `rho` as large as the number of
   glues so far (each glue makes at most one new long run), the expected waste
   after `x n` glues would be about `2 n (ln(1/(1-x)) - x)`, and the best
   stopping point gives glues minus waste of only about `0.19 n`, short of the
   `0.364 n` needed. The true waste is ten times smaller than this heuristic
   (section 2): far-end blockers are much rarer than `2 rho`. A proof would
   have to count blockers more finely, not only bound them by the number of
   long runs.

**The trap-avoiding player.** `rgt_S` is `rgr_S` except that it chooses among
its glues one whose exposed run is not a trap (a test on the current stack, by
Lemma T) whenever one exists. By Corollary T1 its waste is exactly the number
of glues where every option exposes a trap; for a lone top value with two
glues that needs traps standing directly on both of its target neighbours. 30
plays were replayed as complete sorting words. Waste over 16 seeds:

| stack | 50% of glues | 70% | 100% | glues where every option exposes a trap | best glues minus waste |
| --- | ---: | ---: | ---: | ---: | ---: |
| grown against `rgavg8`, 160 | 3.6 | 12.6 | 34.5 | 35.5 | `0.778 n` |
| grown against the greedy, 160 | 3.5 | 11.6 | 33.6 | 34.6 | `0.784 n` |
| grown against `rand3`'s mean, 240 | 4.8 | 16.8 | 50.1 | 51.1 | `0.775 n` |

In the first half of its glues it wastes about `0.02 n` against an allowance
of `0.136 n`, and in the first 70% about `0.07 n` against `0.336 n`. The open
statement for this player is: **at most about one glue in two, during the
first 70% of the glues, has every option exposing a trap.**

## 6. Toward the early-game statement: what is measured, what is missing

**Forced traps have one option.** In the first 70% of the glues of `rgt` (20
seeds, two adversarial 160-pancake stacks), the glues where every option
exposes a trap number about 12 per play, and almost all of them have a single
option: a long run on top (its top value has one outer neighbour), or a lone
value with one usable neighbour. Lone values with two options are almost never
forced. So the waste is the rate at which a single-option glue lands under a
trap.

**Trap density over the play** (8 seeds; `T` traps, `r` runs, `J` junctions,
i.e. target-adjacent ends of two different long runs, `S2` single values with
long runs on both sides):

| glues done | `r` | long runs | `J` | `S2` | `T` | `T / r` | `(2J + S2) / r` |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 10% | 145 | 14 | 1.4 | 1.0 | 1.2 | 0.009 | 0.026 |
| 30% | 113 | 36 | 12.5 | 6.6 | 8.0 | 0.071 | 0.280 |
| 50% | 81 | 47 | 27.6 | 10.1 | 18.0 | 0.222 | 0.807 |
| 70% | 49 | 40 | 33.9 | 5.1 | 18.2 | 0.372 | 1.487 |

(stack grown against `rgavg8`; a random stack gives nearly the same numbers).
A long trap needs a junction and a lone trap needs `S2`, so `T <= 2J + S2`,
but that bound is four times too large: each junction is a trap only if the
long run faces away, about half the time on each side. And the measured waste
(0.02 to 0.04 per glue in the first half) is below even `T / r`: choosing
among glues, and lifting non-traps, steer away from traps.

**What a proof needs.** If the walk were frozen (no flips), it would be a
composition of two one-to-one maps on values, "go to a target neighbour, then
to the value directly above it", and a walk of one-to-one maps hits a set of
`T` units about once per `r / T` steps however the set is placed; with the
measured densities that is far inside the budget. Two things are missing:

1. *Orientation behaves like a coin.* Whether a junction makes a trap depends
   on which way the long run faces, which the adversary could in principle
   steer. The principle of deferred decisions (a random bit nobody has looked
   at is still fair) does not apply directly: the player's only cheap
   randomness, the neighbour a lone value glues onto, decides which values
   form a run, not a hidden orientation bit.
2. *The walk does not funnel.* Flips reshuffle the stack, so the one-to-one
   picture holds only between flips.

**A potential search fails, as it must.** A linear program over 1,025 visited
states (exact expectations over the player's choices) finds no potential in
the counts of single values, long runs, 2-runs and traps that pays for the
wasted flips: at a stuck state those counts barely move. A certificate would
need a term that measures how close the walk is to a trap, which is the
funneling question itself.

**Keeping long runs off the top does not help.** `rgs_S` is `rgt_S` that,
when a lone top value has two safe glues, prefers one that exposes a lone
value. Its waste is the same as `rgt`'s at every tenth of the play (for
example 3.3 against 3.6 at half the glues, 34.4 against 34.5 at the end, on
the stack grown against `rgavg8`). The forced moments are single-option
positions, where the only randomness is whatever earlier choices left in the
stack.

**Next: spend the slack on designed randomness.** The record allows about
0.48 wasted flips per glue in the first 70% of the glues, and the players
waste about 0.15. The difference, about 0.3 flips per glue, can pay for
randomness that a proof can use: random restarts (lift a uniformly random
non-trap run with some probability after each glue, so the walk is a series
of short excursions from uniform starting points), or a random choice of which
of two values lands on the other when a pair forms (so the orientation of a
new run is a fair coin that later steps have not seen). The constants in a
crude version of either argument do not yet fit the budget; that is the
current open design problem.

## 7. Reproduction

```bash
cc -O2 -std=c11 -o run_game src/run_game.c -lm
./run_game play rgavg16 <stack>                 # mean score over 16 seeds
./run_game tape rgr_7 <stack>                   # one play: score, argmin t, runs there, cuts
./run_game profile rgr 16 <stack>               # waste after each tenth of the glues
./run_game profile rgt 16 <stack>               # the same for the trap-avoiding player
./run_game profile rgs 16 <stack>               # trap-avoiding, preferring lone exposures
./run_game grow rgavg8 160 2000 2000 3 3 14 7 9 13 11 4 5 12 8 1 0 15 6 2 10
python3 -m pytest -q tests/test_randomized_run_game.py
```
