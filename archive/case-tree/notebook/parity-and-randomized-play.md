# One bit decides every join, and a randomized player

**Status.** No new upper bound is claimed. This note proves that whether a
block on top can join its neighbour in one flip is a single parity bit, which
changes exactly at the flips that cut between the two blocks. It then shows
that on the adversary's stacks the player's losses come from those bits being
steered against it (the one-flip joins disappear), not from stuck positions,
and that a player choosing at random among its debt-free moves is much harder
to steer: on the best stacks adversarial searches found against its average
debt, the expected debt (over coin flips the search never saw) is at most
`+2.7`, and from 80 pancakes on it is negative and falls by about a fifth of a
flip per pair. What a proof would still have to show is stated at the end;
none of the three forms is proved.

Notation as in `notebook/idle-flips-and-bail-out.md` and
`notebook/two-pairings.md`.

## 1. Extremal values

Call a value `v` *extremal* in the current stack when it lies above both of
its target neighbours `v - 1`, `v + 1`, or below both. Write `c(v) = 1` then,
`c(v) = 0` otherwise. A value inside a run is never extremal. The value on top
of the stack is always extremal.

**Lemma P1 (the join bit).** Let a block `J` be on top, `j` its top value and
`q` the target neighbour of `j` outside `J`, an end of a block `Y`. Then `J`
joins `Y` in one flip (C3) if `c(q) = 0`, and `J` faces the bottom end of `Y`
(the stuck orientation) if `c(q) = 1`.

*Proof.* `j` is on top, so it is above `q`. The other target neighbour `q'` of
`q` lies in `Y`. If `c(q) = 0`, `q` lies between `j` and `q'`, so `q` is above
`q'`: it is the top end of `Y`. If `c(q) = 1`, `q` cannot be above both (it is
below `j`), so it is below both: the bottom end of `Y`. QED.

**Lemma P2 (how the bit moves).** A flip of the top `k` units changes `c(v)`
exactly for the values `v` in the prefix that have exactly one target
neighbour in the prefix. In particular, for an end `q` of a block `Y` whose
outer neighbour is `x`, a flip changes `c(q)` exactly when it contains `Y`
and not `x`.

*Proof.* Reversing the prefix reverses the stack order of every two values
both inside it and keeps every other order. `c(v)` compares the order of `v`
with `v - 1` and with `v + 1`; it changes when exactly one of the two orders
changes, that is, when `v` and exactly one neighbour are in the prefix. A flip
never cuts a block, so for a block end `q` the inner neighbour is in the
prefix exactly when `q` is. QED.

**Corollary P3 (the junction parity).** For two target-consecutive blocks `J`
and `Y` facing each other through ends `j` and `q`, the bit
`c(j) XOR c(q)` changes exactly at the flips that contain one of the two blocks
and not the other, that is, the flips whose cut falls between them. When
either block comes to the top, it joins the other in one flip if this bit is 1
and faces away from it if the bit is 0 (Lemma P1, since the top value has
`c = 1`). So every one-flip join, and every stuck orientation, is decided by
the parity of the number of cuts that fell between the two blocks since the
second of them formed.

The landing that brings a block to the top never changes the bit of the block
it faces (that block is either entirely in the reversed prefix together with
the exposed block, or outside it), so the decision is made by the earlier
flips.

Checked on 1,460 block tops of `attach3` plays on random stacks of 12 to 40
pancakes: the neighbour was a top end exactly when `c(q) = 0` (748 times) and a
bottom end exactly when `c(q) = 1` (712 times).

In the language of signed blocks the same fact reads: for target-consecutive
blocks `X` (lower values) and `Y`, the pair faces away exactly when both have
the same sign and stand in the wrong order, joins in one flip exactly when `X`
decreases and `Y` increases, and otherwise (`X` increases and `Y` decreases,
or the same sign in the right order) needs two flips, or none if the two are
already adjacent.

## 2. The adversary's lever is the gains

`attach3` under each matching (per free pair; random stacks of 160 pancakes,
and the three stacks grown against `attach3`):

| stack | matching | block tops | stuck tops (attach) | one-flip joins |
| --- | --- | ---: | ---: | ---: |
| random (3 stacks) | first | 0.70 to 0.81 | 0 | 0.18 to 0.34 |
| random (3 stacks) | second | 0.73 to 0.79 | 0 | 0.25 to 0.34 |
| attach3-1/2/3-grown-n240 | first | 0.75 to 0.99 | 0.06 to 0.09 | **0** |
| attach3-1/2/3-grown-n240 | second | 0.84 to 0.97 | 0 | 0.33 to 0.46 |

On random stacks `attach3` never gets stuck, and its negative debt is the
one-flip joins. The adversary barely creates stuck positions; it removes every
one-flip join, by steering the parities of Corollary P3. The other matching,
whose junctions are different value pairs, keeps its joins.

## 3. A randomized player

`rand3` (`src/unit_game_campaign.c`) is `attach3` except at a block top with
no one-flip join: there it picks uniformly at random among *all* moves of debt
at most 0 (flip the block then join; the two-flip join on its bottom side;
C2; the two-flip join of every well-oriented block pair anywhere in the stack;
every attachment cash) and attaches only when there is none. Its only move of
positive debt is the attach (`+2`). Every play is a unit-game play: 60 plays
on random stacks (two seeds each) were replayed by `complete_sort`.

A randomized player is enough for an upper bound: if its *expected* debt on a
stack is at most `D`, some sequence of coin flips achieves at most `D`, and
Theorem 1 of the reduction note turns that play into a sorting word. And
expectations add, which is what makes them a natural target for a proof.

**Results.** `ravgK` is the mean debt over `K` seeds (rounded up), `rminK`
the best of them.

- On the stored hard stacks the mean is negative everywhere; on the three
  stacks grown against `attach3` (`+11`, `+11`, `+17`) it is `-35`, `-34`,
  `-32`.
- A grower against the mean of 8 seeds (3,000 tries and 3,000 polishing
  moves per size): at most `+5` (32 to 56 pancakes), then falling steadily
  to `-21` at 240. With 1,500 tries: at most `+5`, `-6` at 140. A grower that
  inserts consecutive values anywhere (`GROW_SYM=1`) holds it at `+4` to `+5`
  from 40 to 120 pancakes and `+1` at 160.
- Those numbers overstate the expectation: the grower knows the 8 seeds and
  partly fits the stack to them. Re-evaluated with 64 seeds it never saw, the
  stacks it found have mean debt `+1.2` to `+2.7` at 40 pancakes, `-3.5` to
  `-4.9` at 80, `-9` to `-11` at 120, `-15.5` to `-18` at 160 and `-31` at 240.
  So on the adversary's best stacks the expected debt is a small constant at
  small sizes and then falls by about a fifth of a flip per pair.
- With the same number of tries and polishing moves, `look8` reaches at most
  `+2` and ends at `+2` at 160, the end-switching variant of section 5 `+4`, and the variant
  that lifts and lands at every deep stuck top (`lookD2`, a fixed `+1` each)
  `+24` at 158, still rising.

**Attaches are not rare; they are repaid.** On the stacks grown against its
mean, `rand3` attaches about twice per play at every size from 40 to 140
pancakes (mean over 32 seeds). But a grower that maximizes the expected number
of attaches forces about 0.36 per pair (24 per play at 140 pancakes), and on
that stack the mean debt is still `-19`: nearly every attach is cashed later.
So randomization does not remove the repayment question of
`notebook/attachment-repayment.md`.

**The coin is not fair.** On the same attach-heavy stack, block tops facing
the bottom end of a block with the other side free occur 31 times per play,
one-flip joins 20.5 times. The adversary keeps a bias on the parities even
against random choices; it only loses its total control.

## 4. What a stuck top looks like, and what it costs

Call a block top *stuck* when the attach players find no move of debt at most
0: no one-flip join, no two-flip join on the top block's other side, no C2,
and no well-oriented block pair anywhere (`half_free_top` in
`src/attach_strategy.py`). There `attach3` cashes an outstanding attachment if
it has one and attaches otherwise.

**Lemma S1.** In any position with no well-oriented block pair (in
particular at a stuck top), in every pair of target-consecutive blocks the
upper block faces the lower one with its top value, and each block is the
upper block of at most one such pair. If moreover every value is in a block,
every pair faces away (the upper block faces with its top value, the lower
with its bottom value), which is the pattern `-1, -2, ..., -m` of Theorem 2.1.

*Proof.* A pair is well oriented exactly when the upper block faces with its
bottom value, so with no well-oriented pair every upper block faces with its
top value. A block has one top value, and that value has one outer
neighbour, so the block is upper in at most one pair. If every value is in a
block, the `m` blocks and `m` pairs form one cycle; each block is upper in
exactly one pair, the one at its top value, and lower in the other, where it
faces with its bottom value. QED.

In bit terms (section 1), a pair is well oriented exactly when the facing
value of its upper block is not extremal, so a stuck top needs every pair's
upper facing value to be extremal at once. If those bits behaved like
independent coins this would cost a factor `2` per pair, so stuck tops should
only happen while there are few pairs. They do: on the three stacks grown
against `attach3`, its 41 stuck tops all came with 1 to 7 block pairs (mostly
2 to 4) and 4 to 18 blocks; 33 of them came with 30 to 116 free pairs still
left, the other 8 in the last 8 pairs of one play. At its other block tops
there were up to 14 pairs, 40% of them well oriented.

**Lemma S2 (landings never separate blocks).** The cut of a landing lies
directly above a free value, so it never falls between two blocks. A pair of
blocks standing directly on top of each other therefore changes class only at
flips that contain both (which exchange `BB` and `TT` and keep `TB`) or at joins and idle flips that cut exactly between them. *Proof:*
Lemma 3.1 of the bail-out note. QED.

**What stuck tops cost.** With attachments cashed in two flips and never lost,
each stuck top would cost `1/2` on average (attach `+2`, the next stuck top
cashes `-1`), and the record would need fewer than `6/11` stuck tops per pair.
The ledger says the cashes are mostly explicit and often take three flips, so
in practice `attach3`'s debt tracks its number of stuck tops almost exactly
(debt and stuck tops: 11 and 10, 11 and 12, 17 and 19, 14 and 13, 12 and 11,
9 and 8 on six adversarial stacks), and the record needs fewer than `3/11`
stuck tops per pair. On those stacks there are 0.08 to 0.16. Two stuck tops can
follow each other with no pair formed in between, even with 100 free pairs
left, so no lemma that spaces them out locally is true; the bound, if it
holds, is a statement about averages. For `look8`, deep stuck tops (no
non-losing continuation within eight flips) are rarer still: one in 80 pairs
on the stack grown against it.

## 5. Two attempts at a global technique

A stuck top needs a rigid pattern (Lemma S1) to be present all at once, and
the question is why it cannot recur often. In probability the standard tool
for "a process rarely returns to a bad state" is a counter that the process
pushes away from the bad value faster than it falls back (a drift or
supermartingale argument). Two counters were tried.

**The number `W` of well-oriented pairs.** A stuck top needs `W = 0`. Under
`rand3` (12 seeds; `src/random_player.py` is a Python version that records
`W` before every move), on random stacks and on the stacks grown against its
mean `W` is 4 or more most of the time, landings push it up (`+0.3` to `+0.6`
on average) and block-top moves pull it down. On the stack built to maximize
its attaches it sits at 0 or 1: the attach takes it from 0 to 1, and at
`W = 1` block-top moves change it by `-0.30` on average and landings by
`-0.28`. So `W` has no drift away from 0 against an adversary. The reason is
the one behind every failure here: a landing, which the adversary controls,
changes the class of every pair its cut falls between, so it can wipe out
reserves anywhere in the stack.

**Durable pairs.** Call two target-consecutive blocks standing directly on top
of each other a *durable pair*.

**Lemma D1.** A landing never separates a durable pair. It either contains
both blocks, which exchanges the classes `BB` and `TT` and keeps `TB`, or
neither. A landing never destroys a durable pair and creates at most two, both
containing the block it forms. Consequently, if the durable pairs are listed
from the top down with their classes in `{BB, TT}`, a landing reverses an
initial segment of the list and swaps its symbols, and inserts at most two
entries, so the number of places where the symbol changes moves by at most 5.

*Proof.* The cut of a landing lies directly above a free value, so it is
never between two blocks standing on top of each other. The pairs above the
cut form an initial segment of the list; reversing the prefix reverses their
order and, by Lemma 3.1 of the bail-out note, exchanges `BB` and `TT` and keeps
`TB`. Inside the segment the changes of symbol are preserved; only the place
where the segment meets the rest can change. The only new adjacency of the flip
is between the lander and its partner, two free values, so no block-to-block
adjacency is lost, and the new block can stand directly on a block at most on
each of its two sides. QED.

This is the only global quantity found here that a long flip cannot swing. A
stuck top needs every durable pair in `TT` or `TB` (a durable `BB` pair is a
well-oriented pair), so a player that keeps a list of durable pairs with many
changes of symbol could not be stuck again until the landings had removed them
all.

**Parking.** At a stuck top the top block faces the bottom end of a block `Y`
(otherwise C3 or C2 would apply), and flipping everything above `Y` (one flip,
`+1`) leaves the top block reversed directly on `Y` as a durable `BB` pair.
The *parking* player (`park:` in the C tool: `rand3` that parks instead of
attaching; 56 plays replayed by `complete_sort`) never attaches, so its debt
is exactly its parks minus its one-flip joins minus bonus cashes. But each
park costs a flip and creates one reserve, which one later threat can use, so
parking at most halves the cost of the threats; it cannot make them rarer. The
adversary agrees: a grower that maximizes its stuck tops forces 0.56 per pair
(the expected debt on that stack is still `-19.5`, since one-flip joins pay,
against `-32.9` for the attaching `rand3`), and a pairing-neutral grower on its
mean reaches `+14` at 74 pancakes with the seeds it knows and `+3.0` with
fresh seeds at 80, where the attaching `rand3` has `-8.1`. Attaching repays
better than parking.

So neither counter works as it stands. What is still missing is a reason the
adversary cannot keep the threats themselves frequent.

## 6. Three ways a proof could go, none done

1. **Repayment.** Show that the attaches of an explicit player (deterministic
   or `rand3`) are repaid at a rate that leaves at most `(3/11 - eps)` per
   pair. This is the statement the earlier notes isolated.
2. **Mixing.** Show that for `rand3`, at each block top facing a block end,
   the expected value of the join bit given the past is at least about
   `1/2`, up to exposures that can be charged to something rare. Then expected
   gains pay for expected attach costs. Section 3 says the bias does not vanish
   on adversarial stacks, so the statement would have to be about the
   balance, not the coin.
3. **Two matchings.** Show that the sum of the debts under the two matchings
   is at most `(6/11 - eps)` per pair (`notebook/two-pairings.md`). For `look`
   the worst sum found by annealing (1,500,000 steps, three seeds, calibrated
   against the exact value 2 at 12 pancakes) is 2, 3, 4, 3, 4, 4, 4, 5 and 3
   at 12, 14, 16, 18, 20, 24, 28, 32 and 40 pancakes; a grower seeded with the worst
   16-pancake stack reaches 6 at 34 to 40 pancakes and `-1` at 100; glued
   copies of that stack go `4, -3, -13, ...`. The worst sum stays at a small
   constant in every test, but nothing explains why.

## 7. Two negative results

**Switching ends.** The target set is closed under flipping the whole stack,
so one flip makes the bottom unit the new top. That flip contains every
block, so it keeps a facing-away pair facing away (Lemma P2): the stuck block
waits at the bottom, and every later flip that passes over its partner toggles
the pair between stuck and two-flip joinable. A whole-stack flip is a lift of
the bottom unit. `ends8` (`look8` that flips the whole stack at a deep stuck
top when the new top is not stuck; plays replayed on 72 stacks) does no
better: `+4` against `+2` for `look8` under the same grower.

**Paying one flip per stuck top is linear.** Already known for the variants
that join the hard way; the lift-and-land variant `lookD2`, which earlier
growers had left at 19 at 220 pancakes, reaches `+24` at 158 under the
grower above.

## 8. Reproduction

```bash
cc -O2 -std=c11 -o unit_game_campaign src/unit_game_campaign.c -lm
./unit_game_campaign play ravg16 <stack>            # mean debt of rand3 over 16 seeds
./unit_game_campaign rstats 32 <stack>              # mean debt, joins, facing-away tops, attaches
./unit_game_campaign tape rand3_7 <stack>           # one play's debt and cuts
./unit_game_campaign grow ravg8 240 3000 3000 6 3 14 7 9 13 11 4 5 12 8 1 0 15 6 2 10
./unit_game_campaign grow ratt8 140 2000 2000 8 3 14 7 9 13 11 4 5 12 8 1 0 15 6 2 10   # maximize attaches
./unit_game_campaign anneal sum:look 16 1500000 2   # worst summed debt of the two matchings
./unit_game_campaign play park:ravg16 <stack>       # the parking player's mean debt
./unit_game_campaign tape park:rand3_7 <stack>      # one parking play
python3 -m pytest -q tests/test_parity_and_randomized_play.py
```
