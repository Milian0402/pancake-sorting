# A potential over gaps: the record reduces to costly repairs

**Status.** No new upper bound is claimed. This note proves a new reduction for
the run game of `notebook/two-pairings.md` (score `t + 2r`, Theorem R). A player
that repairs every stuck position in one of four fixed ways, and splits value
gaps by a parity rule, sorts every stack in at most

```text
1.5 n + (costly events) + 6
```

flips, where a costly event is one of two rare, explicitly described moments
(Corollary 3). The record `18n/11 = 1.636 n` therefore follows from a player
whose expected number of costly events is below `(3/22 - eps) n = 0.136 n`.
Players whose choices are random have `0.06 n` to `0.08 n` of them on every
stack tried, including stacks grown against them (section 5), but no proof
bounds them; players whose choices are predictable have as few as `0.003 n`
on random stacks and are broken by stacks grown against them. The new
statement is narrower than the early-game statement of
`notebook/randomized-run-game.md` (a specific kind of stuck position, not any
wasted flip), but its measured slack for the robust players is smaller, about
a factor 2 against about 3.5. Section 7 adds the strongest evidence so far:
counting the potential globally, a player that searches up to 6 flips ahead
when stuck never lost potential on any stack tried; if that held on every
stack it would give `f <= 1.5 n + 6`. No fixed search depth suffices for every
position, so a proof would have to be amortized.

Sections 20 and 21 (October 2026) characterize the fully hostile positions
exactly (Lemma H), show that an adversary choosing the randomized player's
coins can force them at `0.25 n` while the coins themselves meet `0.015 n` on
the same stack, so any proof must use the coins, and reduce the restarts'
share to a statement about single positions (the chain reduction). The
running register of proved, conditional and refuted statements is
`notebook/research-ledger.md`.

## 1. Gaps

Write `e_v` for the value-edge `{v, v + 1}` (indices mod `n`, the cyclic
target). It is *glued* when the two values are adjacent in the stack, so the
runs are the maximal value intervals joined by glued edges, and a glue glues
exactly one edge. A *gap* is a maximal cyclic stretch of unglued edges; a gap
of length `L` holds `L - 1` single values, and long runs (length at least 2)
sit at both of its ends. A gap of length 1 is a *junction* between two long
runs.

A glue is *good* if the edge it glues lies in a gap of length at least 3, and
*bad* otherwise (a junction, or one of the two edges around a single value
flanked by long runs). In a gap with edges `e_0, ..., e_{L-1}` in value order,
gluing `e_0` or `e_{L-1}` is an *end glue* (the gap shrinks to `L - 1`), and
gluing `e_j` with `1 <= j <= L - 2` is a *split* into gaps of lengths `j` and
`L - 1 - j`.

## 2. The repair player

The player never cuts inside a run and glues whenever a glue exists. When the
top run `U` is stuck (no glue exists), every outer target neighbour of its top
value `x` is the bottom value of a long run. It then repairs:

| case | flips | the glue that ends it |
| --- | --- | --- |
| `U` is a single value `z` | lift a run `W` whose bottom is a neighbour of `z`, then glue | across a gap of length 2: bad |
| `U` long, `v` (outer neighbour of `U`'s bottom value `b`) is the bottom of a long run `V` | lift `V`, glue `v` onto `b` | junction: bad |
| `U` long, `v` the top of a long run `V` | flip `U` alone, glue `b` onto `v` | junction: bad |
| `U` long, `v` a single value | lift `v`, glue `v` onto `b` | end glue next to `b` ("LGv") |
| (optional) LGv would be costly | flip `U` alone, lift the blocker `W` of `x`, glue `x`'s neighbour onto `x` | junction: bad, after two wasted flips ("junction fix") |

**Lemma A.** In each case the glue at the end is available. *Proof.* A lift
of the run ending at position `k` reverses positions `0..k`, so the lifted
run's old bottom value is on top and `U`, reversed, ends at position `k` with
its old bottom value `b` as its top value; the value above `b` is the old value
at position `z + 1`, which is not a target neighbour of `b` because `z` ends
the run. In the first case `z` is a single value, so it is the top of its run.
In the "flip `U` alone" cases nothing below `U` moves. For the junction fix,
the first flip reverses `U`, the second puts `U` back in its original
orientation directly below the reversed prefix with `x` on top, and the lifted
run's old bottom value is on top. QED. (`repair_play` in `src/run_game.c`
aborts if a repair glue is missing; it never has.)

Call a wasted flip *uncharged* if its repair ends with a good glue, or if it is
the first of the two wasted flips of a junction fix. Let `G`, `B`, `W`, `U*`
count good glues, bad glues, wasted flips and uncharged wasted flips.

**Theorem 1.** For every play of the repair player from a stack with `r_0`
runs, `f <= 2 (r_0 - 1) - G + U* + 6`.

*Proof.* The play glues `r_0 - 1` times, so it has `t = r_0 - 1 + W` flips
and ends with one run; Theorem R gives `f <= t + 2 + 4`. Every repair ends with
a glue, so `W <= B + U*`, and `B = r_0 - 1 - G`. QED.

## 3. The gap potential

Let `g(L) = floor((L - 1) / 2)` and `Psi = G - U* + sum over gaps of g(L)`.

**Lemma G.** (a) An end glue in a gap of length `L >= 3` raises `Psi` by 1 if
`L` is even and leaves it unchanged if `L` is odd. (b) A split never changes
`Psi`, except a split of an odd gap into two even gaps, which lowers it by 1.
(c) A single top value strictly inside a gap whose two neighbours are single
values has two glues, and one of them does not lower `Psi`; a single top
value next to a long run end has either a split at `j = 1`, which does not
lower `Psi`, or also the end glue. (d) A bad glue does not change `Psi`. (e)
A repair ending with a bad glue does not change `Psi`; an LGv repair raises
`G` and `U*` by one and lowers `Psi` by 1 exactly when the gap is odd; a
junction fix lowers `Psi` by 1.

*Proof.* (a), (b): with `A = j - 1` and `B = L - 2 - j`, the split changes the
sum of `g` by `floor(A/2) + floor(B/2) - floor((A + B)/2) - 1`, which is `-1`
unless `A` and `B` are both odd, in which case it is `-2`; both odd means `L`
odd and `j` even. The end glue changes it by `g(L - 1) - g(L)`. (c): the two
glues of a value inside a gap are adjacent splits `j = i - 1, i`, of opposite
parity. (d): `g(1) = g(2) = g(0) = 0`. (e) follows from (a) and (d). QED
(checked for all `L < 120` in `tests/test_gap_potential.py`).

Call a step *costly* if it lowers `Psi`: a split of an odd gap into two even
gaps, an LGv repair in an odd gap, or a junction fix. The *parity rule*
chooses, among the available glues, one that does not lower `Psi`; by (c) it
always exists, so for a player following the parity rule the only costly
steps are repairs (and the rare lift that happens to glue).

**Corollary 3.** For every play of the repair player,
`f <= 1.5 n + (number of costly steps) + 6`.

*Proof.* At the end there are no gaps, so `Psi_end = G - U*`, and by Lemma G
`Psi_end >= Psi_start - (costly steps)`. Since `g(L) >= (L - 2)/2`, the gaps
at the start, whose lengths add up to `r_0` and whose number is the number
`rho_0` of long runs, give `Psi_start >= r_0 / 2 - rho_0`, so
`2 r_0 - Psi_start <= 1.5 r_0 + rho_0 <= 1.5 n` because `n >= r_0 + rho_0`. For
a stack without adjacencies the first glue leaves one gap of length `n - 1`
and `Psi = 1 + g(n - 1) >= (n - 1)/2`. Theorem 1 finishes. QED.

A randomized player with expected costly steps at most `(3/22 - eps) n`
therefore gives `f <= (18/11 - eps) n + 6`.

## 4. The gap game: one half is the most a potential can give

Forget the stack and let an adversary choose, at every step, which single value
or long-run end acts (and, next to a long run, whether the end glue is
available), while the player chooses among the glues offered. With the
parity rule the number of good glues from a gap of length `L` is exactly
`g(L)` against the best adversary (dynamic programming, `L <= 200`): Lemma G is
tight, and `1.5 n` is the limit of this method. A player that ignores parity
in odd gaps only gets `0.40 n`, and one that keeps the parity with probability
`p` gets:

| `p` | 0.5 | 0.7 | 0.8 | 0.9 | 0.95 | 1 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| good glues per value | 0.400 | 0.421 | 0.437 | 0.461 | 0.478 | 0.500 |
| bound `2 - (that)` | 1.600 | 1.579 | 1.563 | 1.539 | 1.522 | 1.500 |

So a player may give up some parity for randomness and still leave room below
`1.636` for its costly steps.

## 5. Measurements

`run_game repstat MODE 16 <stack>` reports, over seeds 1 to 16, the counts and
the bound of Theorem 1 divided by `n`. Modes: 2 no preference among glues
(ties: avoid exposing a trap, then random), 3 leave the fewest gaps of length 1
or 2, 4 the parity rule, 5 the parity rule with junction fixes, 7 mode 2 with
junction fixes, 8 the parity rule with a one-step lookahead that avoids
exposing a costly stuck run, 9 mode 8 that first searches every lift for a
repair ending in a bad glue or an even end glue. For each mode, the grower
(`grow rpbM_8 200 3000 3000`) built a stack against its mean bound
(`data/unit_game/repair_attacks.json`).

| mode | random stack: bound | flips | costly steps | stack grown against it: bound | flips | worst bound on the other stacks |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 2 | 1.528 | 1.173 | 0.065 n | 1.567 | 1.190 | 1.553 |
| 3 | 1.497 | 1.177 | 0.057 n | 1.548 | 1.196 | 1.527 |
| 4 | 1.499 | 1.194 | 0.018 n | **1.709** | 1.416 | 1.533 |
| 5 | 1.505 | 1.206 | 0.022 n | **1.739** | 1.503 | 1.738 |
| 7 | 1.532 | 1.185 | 0.067 n | (none grown) | | 1.566 |
| 8 | 1.503 | 1.197 | 0.018 n | **1.935** | **1.825** | 1.545 |
| 9 | 1.491 | 1.183 | 0.003 n | **1.863** | **1.681** | 1.509 |

(`n = 200` except the stacks grown against modes 3 and 9, `n = 160` and
`n = 140`.) Three things stand out.

1. On random stacks every mode is far below the record, and the parity modes
   are near the `1.5 n` of the gap game: their costly steps are rare.
2. Each grown stack breaks only the mode it was grown against (and mode 5,
   which shares its rules with mode 8). The modes whose choices in odd gaps are
   random (2, 3, 7) are not broken: their worst bound is `1.567`.
3. Predictable players are broken badly, in their actual flips and not only in
   the bound: mode 8 needs `1.825 n` flips on its stack, above the record. The
   grown stacks steer the deterministic choices into a long run that is stuck
   again and again behind a junction, each time with an odd gap at its other
   end.

## 6. What is missing

Corollary 3 is proved. Missing is a randomized player with expected costly
steps below `0.136 n`. Mode 3 has about `0.06 n` on random stacks and `0.07 n`
on the stack grown against it. A costly step needs a specific coincidence: a
long run comes to the top with a junction end on top whose partner run faces
away, its other end borders an odd gap of length at least 3, and (mode 9) no
lift anywhere ends in a free glue. This is a much narrower event than the
earlier "a glue exposes a trap". The budget is about twice the measured rate
for the randomized modes, most of whose costly steps are parity losses that a
partly random parity player (section 4) would mostly avoid, and forty times
the rate of mode 9 on random stacks. What a proof has to rule out is exactly what the
grower does to modes 4, 5, 8 and 9: steering the walk back to the same
junction. Randomness in the choices defeats the steering in every experiment,
but the argument that turns that into an expectation bound is the same missing
"orientation is a fair coin" step as before.

## 7. A player that never loses potential

Count the potential globally instead of charging each repair: let
`Phi = (glues so far) - (wasted flips so far) + sum over gaps of g(L)`. A wasted
flip changes `Phi` by `-1`, a bad glue by `+1`, and a good glue by
`1 + (change of the sum of g)`, which is `0` or `+1` except for a split of an
odd gap into two even gaps (`-1`). At the end there is one run, so
`Phi_end = r_0 - 1 - W` and

```text
t = r_0 - 1 + W = 2 (r_0 - 1) - Phi_end.
```

So **if `Phi` never decreases (counted from the first glue for a stack
without adjacencies), then `f <= 2 (r_0 - 1) - Phi_start + 6 <= 1.5 n + 6`**,
by the computation in the proof of Corollary 3. Lemma G (c) gives, in every
position whose top can glue, a glue of value at least 0. So everything rests
on the stuck positions: does every stuck position have a short sequence of
flips at run boundaries, ending with a glue, whose values add up to at least
0? The one-waste repairs of section 2 do this except in the costly cases;
longer sequences cover those in every case tested:

* **Exhaustively** (`run_game exhaustsafe N 6`, all stacks of `N` pancakes up
  to rotation of the values, for every stack whose top is stuck): the least
  length of a non-losing sequence is at most 4 for `N <= 9`, and at most 6
  for `N = 10` (2 stacks need 6) and `N = 11` (6 stacks need 6).
* **Random positions** reached by random flips at run boundaries
  (`safescan`, 10 to 24 pancakes, about 4,000 stuck positions): at most 5.
* **Hill climbing** for the longest least length (`hardstuck`): 6 at 16 and
  20 pancakes, **7 at 24**. So no fixed length works for every position: the
  statement that can hold for all `n` is an amortized one.

The *never-losing player* (`nl_play`, modes `nlplay`, `nltape`) glues by the
parity rule (ties: avoid traps, then random) and, when stuck, plays the
shortest sequence of at most 6 flips whose values add up to at least 0 (the
best one if none exists). On every stack stored in
`data/unit_game/repair_attacks.json` it **never lost potential**, with
sequences of at most 3 flips and 1.20 n to 1.24 n flips in all. A grower
against it (`grow nlb6_4 120`, objective `1000 x losses + 10 x repairs longer
than 2 flips`) found no stack with a loss up to 120 pancakes; on its final
stack the player wastes `0.36 n` flips and still never loses, needs at most 3
flips per repair, and sorts in `1.33 n` flips.

**Where the long repairs come from.** Two facts locate them.

*Lemma J.* Let `a` in run `A` and `b` in run `B` be the two ends of a junction,
`A` above `B` in the stack. Some flip at a run boundary is followed by a flip
that glues `a` to `b` exactly when `a` is the bottom value of `A`. *Proof.*
After one flip the top value is the old bottom value of the lifted run, so the
junction can only be glued next if the lifted run is `A` or `B`. Lifting `A`
puts `a` on top only if `a` was `A`'s bottom, and leaves `B` alone, so `b` must
be `B`'s top. Lifting `B` reverses `A` too, so `b` on top needs `b = bottom(B)`
and `a` at the top of `A` afterwards, that is `a = bottom(A)` before. QED
(checked on 621 junctions of random positions).

So a stuck long top `U`, whose top value `x` faces the bottom of `W`, sits on
an inaccessible junction, and a one-waste repair gaining a point needs another
accessible junction, a bad gap, or an even gap end in the right orientation.
In the stuck positions without one, the gaps are almost always all odd: 56 of
60 sampled positions at 14 pancakes, and all 216 three-flip repairs the
never-losing player needed on the stack grown against it. That stack shows the
adversary's pattern: a chain of 2-runs `{w, w + 1}, {w + 2, w + 3}, ...`,
joined by junctions and each facing away when the growing top run reaches it,
so that the same run is stuck again after every repair (it grew from 3 to 74
values in one play). The player answers every time with three flips: a wasted
flip, a glue worth 0, and a bad glue worth +1. In 158 of the 216 three-flip
repairs over 8 plays, the +1 is the glue of the very junction that caused the
stuck position (the wasted flip cuts between `U` and `W`, which by Lemma J
makes it accessible); in the other 58 it is another bad glue. Either way each
wasted flip is paid by a distinct bad glue inside its own repair, which is
what never losing means.

**Conjecture N.** There is a player (for instance the never-losing player)
whose potential `Phi` decreases by at most `o(n)` in total on every stack. It
would give `f <= 1.5 n + o(n)`, and a decrease of at most `(3/22 - eps) n`
already gives the record.

This is the strongest form of the empirical picture of the earlier notes
(the run game has scored at most `nu_0 = 1.5 n` on every stack ever tried),
but now with a local certificate: away from the rare positions where the
shortest non-losing sequence is long, the certificate is a search of depth at
most 6 around the top of the stack. A proof needs either a case analysis
showing that non-losing sequences of bounded length exist outside a class of
positions the player can avoid, or an amortization that pays for the long
ones.

## 8. A weaker local statement that is enough: K-safety

Never losing is more than the record needs. Call a stuck position
**K-safe** if some sequence of flips at run boundaries, along which the
running total of step values never drops below `-3`, reaches one of: a total
of at least 0 after at least one glue; at least `K` glues for every point of
negative total; or the end of the play.

**Theorem K.** If every stack whose top run is stuck is K-safe, then every
stack satisfies `f <= 1.5 n + n / K + 9`. For `K = 8` this is `1.625 n + 9`,
below `18 n / 11 = 1.6364 n` for large `n`.

*Proof.* Play blocks: at a position whose top can glue, one glue chosen by
the parity rule (value at least 0, Lemma G (c)); at a stuck position, a
sequence witnessing K-safety. A block of negative total `-c` holds at least
`cK` glues, except possibly the last one, which ends the play and has total at
least `-3`; so the total of all blocks is at least `-(r_0 - 1)/K - 3`. Section 7
turns that into `f <= 2 (r_0 - 1) - Phi_start + n/K + 9 <= 1.5 n + n/K + 9`. QED

So the record follows from **Lemma K (open): every stack whose top run is
stuck is 8-safe.** It is a statement about the
existence of one good continuation of bounded length, not about frequencies,
and it is much weaker than never losing: in a stuck position needing a
seven-flip non-losing repair, a wasted flip followed by eight glues, or two
wasted flips repaid within five flips, already qualify.

Evidence (`exhaustksafe`, `ksafescan`, `hardksafe` in `src/run_game.c`,
search depth 16 to 20 flips):

* **every stuck stack of up to 15 pancakes is 8-safe** (exhaustive, up to
  rotation of the values: 120,958 stuck stacks of 11, 1,088,638 of 12,
  10,886,398 of 13, 119,750,398 of 14 and 1,437,004,798 of 15, the last in
  28 minutes of one core; searching glues before wasted flips, the search
  never needs more than 579 nodes);
* about 660 stuck positions reached by random flips at 16, 24 and 40
  pancakes: all 8-safe;
* hill climbing for the stuck position that is hardest to certify (most
  search nodes) at 20, 24, 32, 48 and 64 pancakes, 5,000 to 8,000 steps each:
  all 8-safe;
* positions built to be hard (chains of 2-runs joined by junctions, other
  values loose, every gap odd) at 24, 40 and 64 pancakes: all 8-safe.

The K-safe player (`ksplay DMAX K`: never-losing repairs of at most `DMAX`
flips, else a K-safe block) shows what an adversary can do within the
theorem: annealing at 30 pancakes against `DMAX = 3` drove its losses to
`0.1 n` (the theorem allows `n / 8`), and the same stack costs nothing once
`DMAX >= 5`.

One more exact fact describes how a junction can pay. Write its state as
(end of the upper run, end of the lower run), each "top" or "bottom".

*Lemma J2.* Bringing the upper run `A` to the top (a flip right below it)
glues the junction next exactly in state (bottom, top), and leaves a stuck
top exactly in state (bottom, bottom); bringing the lower run `B` to the top
glues it next exactly in state (bottom, bottom), and leaves a stuck top
exactly in state (top, bottom). A flip that reverses `A` but not `B` (and does
not glue the junction itself) swaps (bottom, top) with (top, top) and
(bottom, bottom) with (top, bottom); a flip that reverses both swaps
(bottom, bottom) with (top, top) and fixes the other two. *Proof.* The top
value after the flip is the old bottom value of the lifted run, a junction
end has only the other end as an outer neighbour, and a reversed run exchanges
its ends; a flip reversing both runs also exchanges which one is upper. QED
(checked on 1,398 exposures and 1,534 flips in random positions).

So a junction in state (bottom, bottom) can both pay a point and cause a stuck
position, depending on which of its runs the walk brings up first; (top,
bottom) can only cause one, and (bottom, top) can only pay. The adversary's
chains keep their junctions in (top, bottom) when the walk arrives. A proof
of Lemma K has to find, in every stuck position, either a point to win back
within a few flips or a long run of glues without a new stuck position. The costly positions are the ones with every gap of odd length
(section 7), where the only glues worth a point are junction glues, and the
junctions next to the stuck run face away (Lemma J).

**A simpler player behaves the same.** The *reset player* (`resetplay`, grow
objective `rslS`) does no search beyond one flip: it glues by the parity rule
(ties: avoid traps, then random); when stuck it uses a repair of one wasted
flip and a glue worth +1 if there is one, and otherwise flips the whole stack
(a "reset"; never twice in a row, a random lift instead). A reset turns every
badly oriented even gap end into a good one and every junction in state
(top, top) into (bottom, bottom), so the next stuck position usually has a free
repair. Its only losses are resets. Grown against its potential loss
(`grow rsl8 160 1500 1500`), it still ended every play with more potential
than it started with (14 points ahead at 160 pancakes, 0.006 resets per
pancake, 1.33 n flips). The junctions behind its resets are not the ones that
pay them back: they are glued later inside repairs, so the points that cover
the resets come from junctions glued along the walk. Its debt is not bounded
by a constant, though: annealing for the largest outstanding debt (losses not
yet covered by a point won along the walk; objective `rdbS`) found stacks
where it reaches 3 at 24 pancakes and 6 at 40 (a reset is followed at once by
another stuck position without a free repair), while its final total stays
positive and the never-losing player loses nothing on the same stacks. So the
search in the never-losing player is doing real work.

### What a proof of Lemma K has to do

The lemmas above say exactly what one wasted flip can buy.

* Every point-earning glue (a junction, the single value of a gap of length
  2, or an end of an even gap) can be harvested with at most two wasted
  flips: a flip with its cut between the two runs of a junction reverses the
  upper run only and makes the junction accessible (Lemma J2), and a lift then
  glues it (Lemma J). That nets `-1`.
* With one wasted flip it can be harvested exactly when it is already
  accessible (Lemma J for junctions; for an even gap end `e` of run `R` with
  loose neighbour `o`: unless `e` is the top of `R` and `R` is above `o`).
* So a debt is only ever repaid by a point-earning glue that the walk reaches
  without a dedicated wasted flip: the run brought up by a glue presents an
  accessible junction or gap end. Lemma K says that, from every stuck
  position, some continuation of a few flips reaches such presentations at
  least as often as it gets stuck, or gets stuck at most once per 8 glues.

The stuck positions without a free one-flip repair are few and mostly easy:
of all stuck stacks of 11 pancakes (up to rotation), 8,252 have none, and
their shortest non-losing repair has 3 flips in 7,410 of them, 4 in 802, 5 in
34 and 6 in 6 (`fhscan`). The first flip of a shortest repair is most often
flipping the stuck run alone (3,664), lifting a run just below it (2,162) or
lifting its loose neighbour `v` (1,466); never lifting `W`, which would leave
the junction inaccessible.

How long must a non-losing repair be? In the family "[4 5] on top, [2 3]
below it with 2 above 3, every other value loose" (one inaccessible junction,
one odd gap; `twoblock`), hill climbing for the position whose shortest
non-losing repair is longest gives 6 flips at 24 pancakes, 7 at 32, 8 at 48
and at least 8 at 64. The growth looks logarithmic. The witnesses have one
shape: one wasted flip (often flipping the stuck run alone), then a chain of
glues worth 0, sometimes one deliberately worth -1 (a split of an odd gap into
two even gaps), until the walk comes back to the ends of the gaps it has just
made even and glues there for +1. So the points that repay a stuck position
are made by the walk itself, a few steps after it changes the parities, which
is why a fixed search depth cannot be enough but a block that may run for a
while (K-safety) can be.

In random stuck positions this has a lot of room: at 16, 32 and 64 pancakes
(`ksafefrac`), every possible first flip, not just one, starts an 8-safe
block. The hard positions are the ones built so that every junction is owned
by an upper run whose top end faces it, every even gap end points the wrong
way, and the stuck run's other end borders an odd gap; there the witnesses
found by the search spend two or three wasted flips first and then win them
back along a chain of glues.

## 9. Is the direction a junction faces a fair coin? No

The randomized-run note listed "orientation behaves like a fair coin" as a
missing piece. Lemma J2 makes it exact. After a glue, call the new top a
*junction presentation* if the top run is long and its top value faces the
end of another long run: it is *natural* if that end is the top of its run
(the junction glues next, worth +1) and *stalled* otherwise (the top is
stuck). Stuck long tops are exactly the stalled presentations.

**Theorem C.** In every play of the repair player (counted from the first glue
for a stack without adjacencies) the step values add up to at least
`N - S - B - 1`, where `N` and `S` count natural and stalled presentations and
`B` counts glues worth -1. Hence `f <= 1.5 n + (S - N + B) + 7`, and the record
would follow from `S - N + B <= (3/22 - eps) n`.

*Proof.* A natural presentation is followed by its junction glue (a long top
has one option), worth +1. Every other glue outside a repair is worth at least
0 except the `B` glues worth -1. A repair is worth 0 unless it is costly (-1),
and only stalled presentations lead to costly repairs (single stuck values are
repaired for free); the starting position may add one. QED (replayed on 40
plays of four modes in `tests/test_gap_potential.py`).

On ordinary stacks the coin is fair: for every mode, natural and stalled
presentations are both about 0.17 to 0.23 per pancake, with the random modes
slightly on the natural side (mode 7 on a random 200-pancake stack: 0.202
against 0.188), so `S - N + B` is about `0.05 n`. But stacks grown against
`S - N + B` (objective `coinM_K`, 160 pancakes, 1,500 tries) bias it for the
player they target:

| player | stack grown against | natural | stalled | `S - N + B` | flips |
| --- | --- | ---: | ---: | ---: | ---: |
| mode 7 (random choices), seeds it was grown on | mode 7 | 0.045 n | 0.440 n | 0.46 n | 1.37 n |
| mode 7, 32 fresh seeds | mode 7 | 0.103 n | 0.361 n | 0.32 n | 1.28 n |
| mode 5 (parity rule), any seeds | mode 5 | 0.013 n | 0.488 n | 0.48 n | 1.69 n |
| modes 3, 7, 9 | mode 5 | 0.18 to 0.21 n | 0.18 to 0.21 n | 0.00 to 0.06 n | 1.12 to 1.20 n |

So **the sharp form of missing piece (1) is false**: an adversary can make a
junction face away at three to four times the rate it faces the right way,
even against fresh coin flips of the randomized player, and Theorem C cannot
give the record for these players. The randomized player still sorts that
stack in `1.28 n`: what saves it are points the theorem does not count
(single values between two runs and ends of even gaps). As before, the bias
does not carry over to other players, which suggests mixing players, but any
proof along these lines has to count those other points too.

## 10. Random restarts keep the coin fair

The players of section 9 are steered because their answer to a stuck position
is a function of the position. In a *random-restart player* (modes 13 and 14
of `repair_play`) every stuck position, single value or long run, is answered
by lifting a uniformly random run among those after which a glue exists; mode
13 then glues by the parity rule, mode 14 at random. Theorem C applies with one
change: a restart at a single value is also unpaid, so the step values add up
to at least `N - S - L - B - 1`, with `L` the stuck single values, and the
record would follow from `S - N + L + B <= (3/22 - eps) n`. (Modes 11 and 12
restart only when no free one-flip repair exists; on every stack tried that
almost never happens, and they behave like the players of section 9.)

Stacks grown or annealed against `S - N + L + B` for mode 13, then replayed
with seeds the search never saw (`SEEDOFF=1000`):

| attack | seeds | natural `N` | stalled `S` | `L` | `S - N + L + B` |
| --- | --- | ---: | ---: | ---: | ---: |
| grown to 160 (grower seed 9) | the 8 it was grown on | 0.174 n | 0.264 n | 0.013 n | 0.10 n |
| same stack | 32 fresh | 0.191 n | 0.230 n | 0.011 n | 0.05 n |
| annealed at 40, 8,000 steps | 64 fresh | 0.219 n | 0.222 n | 0.016 n | 0.02 n |
| grown to 120 (grower seed 5) | 32 fresh | 0.216 n | 0.216 n | 0.009 n | 0.01 n |
| for comparison: mode 11, grown to 160 | 32 fresh | 0.136 n | 0.306 n | 0 | 0.17 n |
| for comparison: mode 7 (section 9) | 32 fresh | 0.103 n | 0.361 n | 0 | 0.32 n |

Against coins it cannot see, the adversary's best stacks leave the restart
player's coin within about 1.2 to 1, and `S - N + L + B` at most `0.05 n`,
inside the `0.136 n` that Theorem C needs; what the searches gain on known
seeds is overfitting. The player is also good in plain terms (1.15 n flips on
the 160-pancake stack grown against it). This is the first player for which
the exact form of missing piece (1) survives an adaptive attack. It is still
evidence, not a proof: the random flip changes the whole stack above its cut,
so the walk that follows depends on the coin, and the principle of deferred
decisions does not apply as it stands. A proof would need a coupling that pairs
each restart leading to a stalled presentation with one, of the same
probability, leading to a natural presentation.

## 11. Injectivity after a random restart: true, but too weak

Missing piece (2) says the walk does not funnel into traps although flips
reshuffle the stack. For the restart player of section 10 it can be stated
exactly: after a restart chosen uniformly among the `m` restarts that are
followed by a glue, and glue options chosen uniformly, is any single run
brought to the top with probability `O(1/m)`?

**Lemma I.** From any position, a run `E` is brought to the top by the first
glue after a wasted flip at a run boundary for at most four (flip, glue
option) pairs. Hence it comes up with probability at most `4/m`.

*Proof.* After flipping the prefix that ends with run `R`, the top value is
`R`'s old bottom value `rho`, and a glue onto `y` brings up the run directly
above `y`'s run. If `y`'s run lies below the cut, the run above it is the one
that was above it before, unless `y`'s run is the first below the cut; that
case is impossible, because then `y` was directly below `rho` without being
glued to it. So `y` is the top of the run that was directly below `E`. If
`y`'s run lies inside the reversed prefix, the run above it now is the one
that was directly below it, and `y`, its new top, was its bottom: so `y` is the
bottom of the run that was directly above `E`. Either way `y` is one of two
values fixed by `E`, `rho` is one of `y +- 1`, and `rho` names `R`. QED (checked on
300 random positions in `tests/test_gap_potential.py`; hill climbing at 16
pancakes reaches exactly 4).

Over several glues the flips compound, so no such count holds a priori, but
the measured concentration stays flat: `m` times the largest probability of a
single run coming up at glue 1 to 5 after a restart is at most 4.5 in 60
random positions each at 12, 20 and 30 pancakes, and hill climbing at 16
pancakes for the fifth glue reaches 4.5 (`src/restart_analysis.py
concentration`). So the walk does not funnel, in this precise sense.

**Why this route is ruled out.** The lemma bounds the chance of meeting a
*fixed* set of runs. Whether the run that comes up stalls depends on its
neighbour's direction after the flips, so the only fixed set available is all
candidate traps: long runs with a junction end and single values between two
long runs (`D` of them), giving a stall probability of at most `4D/m` at the
first glue. Along plays of the restart player on a random 200-pancake stack,
`4D/m` averages 1.3 at stuck positions in the 20 to 40% band of the glues, 3.8
in 40 to 60%, 6.6 in 60 to 80% and 8.9 at the end: the bound is empty at every
stuck position that actually occurs. And 35 to 40% of all stalls happen at the
very first glue after a restart (0.074 n of 0.213 n on a random stack, 0.098 n
of 0.241 n on the stack grown against the player), so the first step matters,
but counting candidates cannot control it. Any proof has to use the coin
(section 10) and the injectivity together, not either alone.

## 12. Pairing restarts at the first glue: ruled out

Section 10 asked for a coupling that pairs a restart ending in a stall with an
equally likely one ending in a natural presentation. The structure behind
Lemma I suggests the obvious one. When the first glue after a restart lands on
`y` below the cut, the run brought up is the one that was directly above
`y`'s run, and the two restarts whose lifted bottom values are `y + 1` and
`y - 1` bring up the same run with the same end on top. Whether that end's
partner faces the right way (Lemma T: the partner end must be the one nearer
in the stack) then depends mostly on how often the partner run was reversed,
that is, on which side of each restart's cut it lies: in 97 of 103 such pairs
in 400 random positions, the pair gives opposite outcomes exactly when the
partner run lies between the two cuts (the 6 exceptions were not
analysed).

Two facts rule this out as the source of the fair coin. Both come from
enumerating every restart and glue option at every stuck position of a play
of the restart player (`src/restart_analysis.py pairing`):

* **About 30% of first presentations are decided by the original stack.**
  If neither flip touched the partner run, it still has its original
  direction, so the outcome is fixed once the run that comes up is fixed: 200
  of 667 presentations on a random 200-pancake stack, 147 of 549 on the stack
  grown against the restart player. A pairing of restarts cannot balance
  these; it can only trade one exposed run for another.
* **The same-target pairing almost never balances anything.** Only 34 such
  pairs occur among the 667 presentations, and 6 of them give opposite
  outcomes (44 and 5 on the grown stack).

Over all restarts the outcomes are nearly balanced (340 natural against 327
stalled on the random stack, 242 against 307 on the grown one, the 1.2 to 1
of section 10), so the fairness is real but global: it comes from which runs
the restarts bring up, not from a local swap of two restarts. A proof would
need a pairing between restarts that bring up different runs, which is the
whole difficulty again.

## 13. A hidden choice of strategy

Genuinely hidden orientation bits are not available cheaply: every flip
reverses its whole prefix in a way the next moves depend on, and turning one
run over on its own costs two or three flips. What the player can hide is one
coin at the start: which strategy it will use. Section 9 showed that a stack
grown against one player tips that player's coin but not the others', so a
player that picks one of several strategies at random, without telling the
adversary, might be protected by the choice alone. The quantity Theorem C
needs is then the average over the strategies.

**The slack, exactly.** For a stack with adjacencies the record needs less
than `0.136 n`: Theorem C gives `f <= 2 (r_0 - 1) - Phi_start + (S - N + B + L) + 7`,
so the allowance is `18 n / 11 - (2 (r_0 - 1) - Phi_start) - 7`. For the stacks
of sections 9 and 10 it is `0.199 n` (grown against mode 7), `0.124 n` (mode
5), `0.149 n` (mode 11) and `0.168 n` (mode 13). So the single players of
section 9 are still broken by their own stacks (mode 7 with fresh seeds loses
`0.32 n`, mode 5 `0.48 n`), and the restart player is not (`0.05 n`).

**The mixture.** Modes 5 (parity rule), 7 (random choices), 9 (search for a
free repair) and 13 (random restarts), one of them chosen at random (grow
objective `coinmix_K`: the average of `S - N + B + L` over the four modes).
Replayed with seeds the search never saw:

| attack | mode 5 | mode 7 | mode 9 | mode 13 | average | allowance |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| grown to 160 (16 fresh seeds each) | 0.066 n | 0.048 n | 0.032 n | 0.029 n | 0.044 n | 0.149 n |
| annealed at 40, 6,000 steps (64 fresh seeds each) | 0.047 n | 0.052 n | 0.066 n | 0.075 n | 0.060 n | |

Against the hidden choice, the adversary could not tip any of the four coins
by more than about 1.4 to 1, and every strategy, including the parity player
it breaks on its own, stays inside the allowance. On the seeds it was grown
on, the annealed stack reaches `0.155 n`, so here too the gains of the search
are overfitting.

This protects weak strategies, but it does not move the proof: the restart
player alone already did as well (section 10), and a proof for a mixture
still needs, for each stack, a bound on the average of the four coins. The
idea is recorded as evidence, not as a route.

## 14. Sorting the inverse instead

**Fact.** Prefix reversals are involutions, so if a word `w = (k_1, ..., k_t)`
sorts the inverse permutation `pi^{-1}`, then `(k_t, ..., k_1)` sorts `pi`, and
`f(pi) = f(pi^{-1})`. (Checked on 20 random stacks with complete sorting words
in `tests/test_gap_potential.py`.) So a player may sort whichever of the two it
prefers, and Theorem C needs the bound for only one of them. The inverse has
the same runs, with stack order and value order exchanged: a run at positions
`i..j` holding `v..v + (j - i)` becomes a run at positions `v..` holding `i..`,
in the same direction. In particular two junctioned runs of `pi` become
stack-neighbours in `pi^{-1}`, and stack-neighbours become junctions. The two
levers of the adversary, the value structure that makes junctions and the
stack order that steers the walk, swap places.

**Every attack stack is easy upside down.** With 16 fresh seeds, the coin loss
`S - N + B (+ L)` of each player on the stack grown against it, and on its
inverse (allowances `18/11 - (2 (r_0 - 1) - Phi_start) / n` in brackets):

| stack | player | loss on the stack | loss on the inverse |
| --- | ---: | ---: | ---: |
| grown against mode 5 | 5 | 0.475 n (0.168) | -0.041 n (0.168) |
| grown against mode 7 | 7 | 0.325 n (0.243) | 0.009 n (0.236) |
| grown against mode 11 | 11 | 0.173 n (0.193) | 0.000 n (0.186) |
| grown against mode 4 | 4 | 0.209 n (0.151) | -0.033 n (0.151) |
| grown against mode 8 | 8 | 0.390 n (0.151) | -0.041 n (0.151) |
| grown against mode 9 | 9 | 0.269 n (0.158) | -0.006 n (0.158) |

Growing against the better of the two for the parity player (objective
`invcoinM_K`: 100 times the smaller of loss minus allowance) ends at 160
pancakes with a stack on which mode 5 loses about `0.03 n` on both sides,
against an allowance of `0.161 n`.

**Why this is ruled out as a route.** For a stack that equals its own
inverse the choice is worth nothing, and such stacks can carry an attack: put
`pi` on top and its inverse below, `D(i) = n + pi(i)` and `D(n + pi(i)) = i`
on `2n` pancakes, which is its own inverse. Built from the stack grown against
mode 8, it makes mode 8 lose `0.159 n` (4 fresh seeds: 0.296 n stalled against
0.144 n natural) against an allowance of `0.146 n`. So the inverse choice
protects against every attack found so far but cannot be the missing
ingredient: the problem for a single player remains on stacks that are their
own inverse. (Mode 5 on the doubled version of its own attack, and mode 9 on
its, stay inside the allowance, and hill climbing over self-inverse stacks of
80 pancakes for mode 5 found nothing better than `-0.07 n`.)

## 15. Do restarts mix the junctions? Mostly, and the rest carries the bias

**A mixing lemma.** By Lemma J2, a flip at a run boundary that does not glue
a junction moves its state (end of the upper run, end of the lower run) by
the permutation `(bt tt)(bb tb)` if it reverses only the upper run, by
`(bb tt)` if it reverses both, and not at all otherwise (checked on random
positions in `tests/test_gap_potential.py`). So under a restart whose cut is
uniformly random, the state moves by a doubly stochastic matrix, whose
stationary distribution is uniform on the four states. A presentation through
the upper run needs its junction end at the bottom (states `bt`, natural, and
`bb`, stalled); one through the lower run needs the lower end at the bottom
(`bb`, natural, and `tb`, stalled). Under the uniform distribution each pair is
equally likely: **a fully mixed junction gives a fair coin.** This is the
deferred-decisions argument in its cleanest form; what it lacks is that the
walk's own glues also move the states, deterministically and in a way that
depends on the position, so the state at presentation is not independent of
the event of being presented.

**Measured.** For every junction presentation in 8 plays of a player (fresh
seeds), whether a wasted flip had moved that junction's state since it
appeared (`src/restart_analysis.py mixing`):

| stack, player | moved by a wasted flip: natural / stalled | never moved: natural / stalled |
| --- | --- | --- |
| random 200, restart player (mode 13) | 312 / 294 | 44 / 37 |
| grown against mode 13, restart player | 205 / 239 | 37 / 62 |
| grown against mode 5, parity player (mode 5) | 8 / 432 | 8 / 184 |

Most presented junctions (82 to 88%) have been moved by a restart, and those
come out close to even; the ones a restart never touched carry most of the
adversary's remaining bias (62 against 37), and so do the junctions no glue
had moved before they were presented (35 stalled against 1 natural on the
grown stack). The parity player's repairs move junctions just as often, but
deterministically, and the coin is 54 to 1: it is the randomness of the cut
that matters, not the moving. Glues move almost every presented junction
three times or more as well.

So the fair coin of section 10 is, as far as can be seen, the mixing lemma at
work, and a proof would have to bound two things: the presentations of
junctions that no restart has touched, and the correlation that the walk's
deterministic glues build between a mixed state and the moment of
presentation. Neither is done. Recorded as a partial explanation, not a
route yet.

## 16. Where the remaining bias lives, and aiming the restarts

Section 15 left the junctions that no restart had moved as the carriers of
the adversary's bias. Splitting them further (`src/restart_analysis.py
mixing`, 8 plays of the restart player, fresh seeds, on the stack grown
against it):

* **Not the junctions the stack starts with**: only 5 of the 62 unmixed
  stalls involve a junction present at the start.
* **Not freshly made junctions**: most unmixed presentations (43 of 57 stalls,
  28 of 37 natural) come four glues or more after the junction appeared.
* **Close pairs**: when the partner run sits one to three runs below the run
  that comes up, unmixed presentations stall 35 times against 2 natural;
  when it sits further down they are even (27 against 35). Mixed
  presentations are even at every distance. On a random stack nothing of the
  kind shows (2 against 2 for close unmixed pairs).

This is what the mixing lemma predicts. The states `bt` and `tb` are fixed by
every flip that reverses both runs or neither, so only a cut *between* the two
runs moves them, and when the runs are close a uniformly random cut almost
never lands there.

**Aiming the restarts (mode 15).** The same random-restart player, except that
half of its restarts cut between the two runs of a junction whose runs are at
most three runs apart (uniformly among such cuts that are followed by a glue).
`S - N + L` with fresh seeds:

| stack | mode 13 | mode 15 |
| --- | ---: | ---: |
| grown against mode 13 (160), 32 seeds | 0.051 n | 0.022 n |
| grown against mode 15 (160), 32 seeds | 0.013 n | 0.007 n |
| annealed against mode 15 (40), 64 seeds | 0.058 n | 0.064 n |

Aiming removes most of the bias that the 160-pancake attack had built, and the
attack grown against the aimed player gains almost nothing on fresh seeds,
but annealing a small stack still tips both players by about 1.25 to 1. So the
close pairs are the main source of bias on the large attacks, not the only
one; every number stays inside the record's allowance. Still evidence, not a
proof.

## 17. One outcome per junction: fixing every stalled junction at once

**Per-junction accounting.** A natural presentation glues its junction (a
long top run has one option), so every junction is glued once, either at a
natural presentation or inside a repair. For the restart player that makes
`S - N` the sum over junctions of (number of stalls minus one), roughly: the
coin question is how many times a junction stalls before it is joined. A
player that glues the junction behind every stuck long top run at once (the
junction fix of section 2: flip the run alone, lift the blocker, glue; net -1)
makes every junction stall at most once, so each junction contributes exactly
one outcome, natural (+1) or stalled (-1), and Theorem C's condition becomes:
the fraction `q` of junctions that stall at their *first* presentation is at
most `1/2 + allowance / (2 x junctions)`, about 0.68 with 0.37 n junctions and
the plain allowance. Only first presentations matter, and they need not be
fair. (Modes 16 and 17 of `repair_play`: parity or random glue choices, always
the junction fix; single stuck values get their free repair. Checked: no
junction stalls twice, and the stalled one is glued within three flips.)

**Ruled out.** On ordinary stacks both are nearly fair (`q` from 0.45 to 0.56
on the stacks of sections 9 and 10). But stacks grown against them make first
presentations stall almost always, with fresh seeds:

| player | stack grown against it | natural | stalled | `q` | flips |
| --- | --- | ---: | ---: | ---: | ---: |
| mode 16 (parity glues) | 160 pancakes | 0.079 n | 0.316 n | 0.80 | 1.60 n |
| mode 17 (random glues) | 160 pancakes | 0.006 n | 0.456 n | 0.99 | 1.74 n |

Mode 17 sorts its stack in more flips than the record (the stack starts with
some adjacencies, so it is not a counterexample to anything, but the player is
plainly bad there). The random-restart player (mode 13) is fine on both
stacks (0.226 n against 0.248 n, and 0.219 n against 0.247 n), and mode 16 is
fine on mode 17's stack and the other way round. So random choices among
glues do not protect a player; random cuts do, and a repair that kills each
junction deterministically gives the adversary exactly the first presentation
it needs to set up.

## 18. Restarts that pay for themselves

**Stalls per junction.** For the restart player (mode 13, 8 plays, fresh
seeds) the number of times each junction stalls before it is glued
(`src/restart_analysis.py stallcount`) is 0 for 381 of 600 junctions on a
random 200-pancake stack, 1 for 137, 2 for 58, 3 for 19 and 4 or 5 for 5; on
the stack grown against the player the tail is a little longer (24 junctions
with 3 stalls, one with 7). The parity player on its own attack stack instead
stalls once at 296 of 592 junctions. About 40% of all junctions are glued by
the glue right after a restart rather than at a natural presentation.

**Theorem C'.** For the restart players (modes 13 to 15) the step values add
up to at least `N + R - S - L - B - 1`, where `R` counts the restarts whose very
next glue is worth at least +1. *Proof.* Every wasted flip is a restart at a
stuck position (`S + L` of them); a repaid restart and the glue after it add
up to at least 0; natural presentations are followed by their +1 junction
glue, which is never the glue right after a restart; every other glue is
worth at least 0 except the `B` glues worth -1. QED (replayed on 30 plays in
`tests/test_gap_potential.py`). Hence `f <= 2 (r_0 - 1) - Phi_start + (S + L - N - R + B) + 7`,
and the record would follow from `S + L - N - R + B <= allowance`.

**Measured.** 80 to 84% of restarts are repaid by their next glue (`R` is
0.178 n on a random stack, 0.193 n on the stack grown against the coin, 0.188
n on the one grown against the aimed player). So `S + L - N - R + B` is about
`-0.185 n` on a random stack and `-0.134 n` on the coin attack. Growing against
this quantity itself (objective `repaidM_K`, which subtracts the exact
allowance; 160 pancakes, 1,500 tries) ends at `-0.29 n` below the allowance on
the seeds it saw and at `S + L - N - R = -0.170 n` with 32 fresh seeds: the
adversary gains about `0.03 n` over a random stack, and the record condition
holds with about `0.3 n` to spare.

**Why repayment is a one-step question.** By Lemma J2 a junction offers
exactly one lift that is followed by its own glue when it is in state `bt`
(lift the upper run) or `bb` (lift the lower run), and none in states `tt`
and `tb`. So a uniform restart is repaid with probability at least
(junctions in `bt` or `bb`, plus good even-gap ends and single values between
two runs) divided by `m`. At the stuck positions of the restart player the
junction states are close to uniformly mixed: `bt` or `bb` make up 46% of all
junctions on a random stack and 41 to 48% on the attack stacks (uniform would
be 50%; `tb`, the state of the junction that just stalled, is the most common).
That is the mixing lemma of section 15 seen over the whole population of
junctions rather than at the one being presented, which the adversary finds
much harder to bias.

So the open statement can now be put as: over a play of the restart player,
the stuck positions offer, on average, enough paying lifts, `E[S + L - R] <= E[N] + (3/22 - eps) n`.
Each term is a property of single positions and single uniform restarts (one
step, like Lemma I), but bounding the population of accessible junctions at
the moments the player gets stuck is still the orientation question.

## 19. A bound for every player, and the player that cannot be cornered

Theorem C' only used one fact about restarts: a wasted flip whose next glue
earns a point costs nothing. That holds for any play.

**Theorem C''.** In every play that never cuts inside a run (counted from the
first glue for a stack without adjacencies), the step values add up to at
least `N + R - W - B`, where `W` counts the wasted flips, `R` those whose next
flip is a glue worth at least +1, `N` the natural presentations and `B` the
glues worth -1. Hence `f <= 2 (r_0 - 1) - Phi_start + (W - R - N + B) + 6`.
*Proof.* A natural presentation comes after a glue and is followed by its
junction glue, worth +1, so it is never the glue right after a wasted flip;
every glue is worth at least -1, and only the `B` ones are worth -1. QED
(replayed on 40 plays of nine players in `tests/test_gap_potential.py`.)

For a player that, when stuck, uses a one-flip repair worth a point whenever
one exists, `W - R` is just the number of stuck positions with no such repair
anywhere, the *fully hostile* ones of sections 6 and 7. The randomized version
of that player (mode 11: a uniformly random choice among the free one-flip
repairs, a uniformly random restart only when there is none) gives, with
fresh seeds:

| stack | mode 11: fully hostile stuck positions | `W - R - N + B` | allowance |
| --- | ---: | ---: | ---: |
| random, 200 | 0.000 n | -0.210 n | 0.161 n |
| grown against mode 11's coin (section 10) | 0.000 n | -0.136 n | 0.193 n |
| grown against this bound for mode 11 (160) | 0.000 n | -0.213 n | 0.149 n |
| annealed for fully hostile positions (40, 8,000 steps, 64 seeds) | 0.032 n | -0.161 n | 0.211 n |
| grown for fully hostile positions (120, 32 seeds) | 0.015 n | -0.204 n | 0.228 n |

for comparison, the deterministic players on their own attack stacks: mode 5
`+0.231 n` (allowance 0.168 n), mode 9 `+0.232 n` (allowance 0.158 n).

Grown against Theorem C'' itself, the randomized free-repair player never met
a single fully hostile position: every wasted flip was repaid by the next
glue, and the bound sits `0.36 n` below the allowance. Searches aimed at
fully hostile positions force them only at 1.5 to 3% of `n`, while natural
presentations come at about 20%.

So the record now follows from the narrowest statement so far:

> **For the randomized free-repair player, the expected number of fully
> hostile stuck positions is at most the expected number of natural
> presentations plus `(3/22 - eps) n`.**

A fully hostile position is a property of a single position (every junction
has its upper end on top, every even gap end points the wrong way, the stuck
run's other end borders an odd gap, and so on), not of the walk, which is why
it may be the best target for a proof: it would be enough to show that random
free repairs rarely lead into such positions. That is still missing.

## 20. Which stuck positions are fully hostile (Lemma H)

Call a value-edge *valuable* if gluing it is worth at least +1: it lies in a
gap of length 1 or 2, or it is an end edge of a gap of even length. A one-flip
repair at a stuck position is a lift (a flip at a run boundary below the top
run, or of the top run alone) followed by a glue across a valuable edge. For
an unglued edge `e = {a, b}` between two runs, call the run higher in the
stack its *upper run* `A` and `a` its *upper endpoint*.

**Lemma H.** A stuck position has a one-flip repair if and only if some
valuable edge has its upper endpoint at the bottom of its upper run (a single
value counts as its own bottom). So a stuck position is fully hostile exactly
when every valuable edge has its upper endpoint at the top of a long upper run.

*Proof.* A lift at a stuck position creates no glued edge (the only new
adjacency is between the top value and the value below the cut, and a glued
one would be a glue at a stuck position) and breaks none (the cut is at a run
boundary). So valuable edges are the same before and after it. After lifting
a run `W`, the top value is `W`'s old bottom value `w`, and a glue joins `w`
with a target neighbour `y` that is now the top of its run `Y`.
If `Y` lies below the cut it was untouched, so in the stuck position `W` was
the upper run of `{w, y}` and `w` its bottom. If `Y` lies inside the flipped
prefix it was above `W` and has been turned over, so `y` was the bottom of
`Y`, the upper run. Either way the glued edge has its upper endpoint at the
bottom of its upper run. Conversely, let `e = {a, b}` be valuable with `a`
the bottom of the upper run `A`. If `b` is the top of its run `B`, lift `A`:
`B` is untouched and `a` glues onto `b`. If `b` is the bottom of `B`, lift
`B`: `A` is turned over inside the prefix, so `a` becomes its top, and `b`
(now on top) glues onto `a`. QED

`./run_game hlemma N` compares Lemma H with a direct search over all lifts on
every stuck stack of `N` with top value 0:

| N | stuck stacks | fully hostile | disagreements |
| ---: | ---: | ---: | ---: |
| 8 | 358 | 46 | 0 |
| 9 | 2,158 | 138 | 0 |
| 10 | 15,118 | 2,730 | 0 |
| 11 | 120,958 | 8,252 | 0 |
| 12 | 1,088,638 | 210,794 | 0 |

and `src/hostile_analysis.py lemma 9`, written from the rules without the C
code, finds the same 2,158 and 138.

**Consequences.** At a fully hostile position:

1. *Few valuable edges.* The top value of a long run has one unglued edge, so
   it is the upper endpoint of at most one valuable edge. The number of
   valuable edges (junctions, plus twice the gaps of length 2, plus twice the
   even gaps of length at least 4) is at most the number of long runs.
2. *The top run is long.* A stuck single value `x` has both target neighbours
   at the bottoms of long runs, so its two edges form a gap of length 2 whose
   upper endpoint `x` is a single value.
3. *The top run's far end faces a single value in an odd gap.* Let `U` be the
   top run, `b` its bottom value and `v` the outer target neighbour of `b`.
   The edge `{b, v}` has upper endpoint `b`, the bottom of `U`, so it is not
   valuable; it is an end edge of its gap (the other edge at `b` is glued), so
   that gap has odd length at least 3, and `v` is a single value.

**Lemma R (restarts always glue).** At a fully hostile position, flipping the
top run alone is followed by a glue (`b` onto the single value `v`, an end
glue in an odd gap, worth 0). *Proof.* Consequence 3. QED So the randomized
free-repair player (mode 11) always has a restart after which a glue exists,
every wasted flip it makes is followed by a glue, a play has at most
`2 (r_0 - 1)` flips before the stack is one cyclic run, and between two fully
hostile positions there is at least one glue. (Checked: no fully hostile
stack of at most 10 pancakes lacks such a restart.)

## 21. Mode 11 as a game: what the coins do

To see where a proof has to use the randomness, `src/run_game.c` now lists
mode 11's next move with the probability its coins give it (`m11_moves`: a
glue, a free repair, or a restart at a fully hostile position). Replaying the
list with those probabilities reproduces mode 11 (`m11play`, stack grown for
fully hostile positions, 120 pancakes, 64 seeds: 0.0167 n fully hostile, 0.228 n
natural presentations; `repstat 11` with 64 fresh seeds: 0.0167 n and 0.222 n).
An adversary that picks the moves instead (`advcoin`: the move with the most
fully hostile positions, or the largest `H - N`, over 16 random continuations
of 60 moves) tests which assumptions a proof may make.

**The coins cannot be treated adversarially.** On the stored attack stacks the
adversary reaches at most 0.05 n fully hostile positions. But annealing a
40-pancake stack against it (`anneal advfh_2 40 6000 1`) finds one where it
forces 0.20 n to 0.25 n (six seeds), far above the `3/22 n = 0.136 n` the record
could afford, while mode 11's own coins meet only 0.015 n there (256 fresh
seeds; `W - R - N + B = -0.172 n` against an allowance of 0.236 n). So no
proof can bound fully hostile positions for every way of breaking mode 11's
ties: the bound has to come from the coins. Even this adversary keeps
`H - N` near 0 (natural presentations rise with it, 0.15 n to 0.28 n), and
one aimed at `H - N` itself stays at `start_cost + H - N + 6 <= 1.55 n` on
that stack.

**Which coins matter.** Letting the adversary choose only some kinds of
move (`ADVMASK`, 12 seeds on the annealed stack):

| adversary chooses | fully hostile | natural |
| --- | ---: | ---: |
| glue ties | 0.025 n | 0.200 n |
| free repairs | 0.019 n | 0.210 n |
| glue ties and free repairs | 0.027 n | 0.185 n |
| restarts | 0.117 n | 0.198 n |
| restarts and glue ties | 0.185 n | 0.167 n |
| restarts and free repairs | 0.140 n | 0.188 n |
| everything | 0.223 n | 0.196 n |

The lever is the restart at a fully hostile position: chosen badly, it leads
straight into the next one (28 of 64 consecutive pairs in the adversary's
plays are one glue apart; in mode 11's own plays measured here the closest
pair is two glues apart).

**Chain reduction (proved).** For a fully hostile position `F` let `q(F)` be
the chance, over the restart and the glue ties up to the next stuck position,
that this next stuck position is fully hostile too, and let `q*_R` be the
largest `q(F)` over fully hostile positions with more than `R` runs. Call a
fully hostile position *fresh* if the stuck position before it (if any) had
a free repair. Then for every stack

```text
E[H] <= R + E[fresh fully hostile positions with more than R runs] / (1 - q*_R).
```

*Proof.* By Lemma R the run count drops between two fully hostile positions,
so at most `R` of them have at most `R` runs. A non-fresh one with more than
`R` runs follows a fully hostile `F` with more than `R` runs; the coins used
after `F` are independent of the play up to `F`, so the expected number of
these is the expected sum of `q(F)` over such `F`, at most `q*_R` times the
expected number of fully hostile positions with more than `R` runs. QED This
uses no fairness of orientations: `q(F)` is a property of one position.

**How large is `q*`?** Exactly, over every fully hostile stack of up to 11
pancakes (`chainex`): 0 with at most 6 runs, 1/4 with 7, 4/7 with 8; the mean
is 0.01 to 0.035 (`src/hostile_analysis.py chain 10` agrees). In plays on the
annealed stack the largest `q(F)` met is 0.17 (adversary) and 0.15 (mode 11).
Hill climbing over arbitrary fully hostile stacks (`hardchain`) finds 0.36
(14 pancakes), 0.58 (20, 18 runs) and 0.54 (30, 27 runs); its worst cases are
almost adjacency-free, one junction and one long odd gap, where only the
junction is valuable. So `q*` is not small but plausibly at most about 0.6,
which would cost a factor of about 2.5 on the fresh positions. That `q*_R < 1`
holds for every size is not proved.

**Fresh positions have no one-step bound.** The same chance taken after a
free repair reaches 1: some stuck stacks of 10 and 11 pancakes (`chainex`)
have a single free repair, which leads straight into a fully hostile position
(for example `0 1 3 8 9 2 4 5 7 6`; `src/hostile_analysis.py trace`). Two other
guesses fail as well: fully hostile positions need not be spaced by many
glues (above), and the stretch since the last stuck position need not contain
a natural presentation (all 128 fresh ones on the stack grown against mode 9
had none). On the annealed stack most fully hostile positions met by mode 11
are its first stuck position (485 of 520 over 800 seeds), a constant per play.

So the open statement now splits into two pieces about mode 11's coins:
the restart chain (`q*_R <= 1 - eta` for some fixed `R`, a statement about
single positions, supported by every search so far) and the fresh fully
hostile positions, whose expected number, divided by `1 - q*`, must stay below
`(3/22 - eps) n` plus the natural-presentation credit. The second piece is
where the orientation question now lives.

**Fresh positions also need the coins.** An adversary that picks every coin
and plays for fresh fully hostile positions only (`FRESHADV=1`, objective
`advfr_K`) reaches 0.175 n of them on a 40-pancake stack annealed against it
(`anneal advfr_2 40 5000 6`; 0.15 n with 8 other seeds). It needs all three
kinds of coin together: with only glue ties, free repairs, both, or restarts
it reaches 0.009 n, 0.025 n, 0.031 n and 0.016 n, and mode 11's own coins meet
0.007 n fully hostile positions in all on that stack.

**Restarts alone may be enough.** If the adversary picks glue ties and free
repairs but the restarts stay uniform (`ADVMASK=3`), annealing a 40-pancake
stack against it (`anneal advfh_4 40 5000 7`) gives 0.054 n over 24 seeds (fresh
0.044 n), against 0.030 n for mode 11's coins on the same stack, and growing a
stack against it to 120 pancakes (`grow advfh_2 120 100 100 ...`) stays at 2.5
to 4 per play all the way, ending at 1.4 per play (0.012 n) over 24 seeds,
against 0.003 n for mode 11's coins. So the evidence allows a proof that keeps
only the restarts random and lets an adaptive adversary choose everything else.

**The positions do not add up.** Stacking 2, 4 or 8 shifted copies of the
worst 40-pancake stacks (`src/hostile_analysis.py concat`: each copy's values offset by 40,
every other copy optionally mirrored) keeps the fully hostile positions of
mode 11 at about one per play (1.36, 1.33, 1.06, 1.18 for the stack annealed
against mode 11's coins; 0.56 to 1.11 for the adversarial-coin stack; 1.34 for
one copy and 0.02 for two or more copies of the restricted-adversary stack),
and `W - R - N + B` stays near `-0.2 n`. Every attack so far, by annealing,
growing or concatenating, finds `O(1)` fully hostile positions per play under
mode 11's coins, not a positive fraction of `n`. If that held on every stack,
Theorem C'' would give expected flips at most `start_cost + O(1) <= 1.5 n + O(1)`
whenever `B` stays bounded, far below the record. That is a conjecture, not a
result: the attacks are local searches, and the fully hostile positions they
find sit at the start of the play.

**What the forced positions actually cost.** Theorem C'' credits only two
kinds of glue worth +1 (natural presentations and repayments). The exact
count is simpler: the run-game flips equal `start_cost` plus the *potential
loss*, minus the total of step values (`advcoin` prints both; they agree on
every play). An adversary that forces 0.25 n fully hostile positions on
`adversarial_coins_mode11` reaches a potential loss of only -0.05 n to +0.05 n
(1.35 n to 1.45 n flips before the finish, against 1.10 n to 1.18 n with mode 11's
coins): the other +1 glues pay for most of what it forces. So the right
target is the potential loss itself, and the question reopens whether mode
11 needs its coins for the record at all:

| search | player | potential loss minus allowance at the end |
| --- | --- | ---: |
| anneal, 40 pancakes (`advlh_2`) | adversary picks the coins | -0.086 n (best stack: loss 0.125 n against an allowance of 0.211 n, also with 32 continuations of 80 moves) |
| anneal, 80 pancakes (`advlh_2`) | same | -0.26 n |
| grow to 160 (`detls0`, `detls1`, `detls2`) | mode 11 with a fixed rule instead of coins (first, last, middle listed move) | -0.22 n, -0.28 n, -0.27 n |
| grow to 160 (`detbd0`, `detbd1`: `H - N` against the allowance) | same | -0.11 n, -0.17 n |
| grow to 160 (`rloss5_1`) | mode 5 | **+0.22 n** |
| grow to 160 (`rloss9_1`) | mode 9 | -0.26 n (but its stored attack stack gives **+0.049 n**) |

No search has pushed mode 11 over the allowance, even with its coins
replaced by an adversary or a fixed rule. The comparison rows calibrate this:
the same search breaks mode 5 by a wide margin but misses mode 9's known
weakness, so a negative result here is moderate evidence only. A
deterministic statement (mode 11 with any tie-breaking loses at most
`(18/11 - eps) n - start_cost + C` potential) is therefore open and not refuted.
For the fully hostile positions alone, the coins are needed (above).

## 22. One step after a restart: ruled out as a uniform bound

**Exact count.** In mode 11 every stuck position is answered by exactly one
wasted flip followed by a glue (a free repair, or a restart by Lemma R), and
the same holds for the restart player of section 10 (mode 13). So a play has
exactly `r_0 - 1` glues and `S` wasted flips, `S` the number of stuck
positions, and `f <= r_0 - 1 + S + 6`. The record is equivalent, for these
players, to `E[S] <= (18/11 - eps) n - r_0 - C`; on a stack without adjacencies,
fewer than `7/11` stuck positions per glue. (Replayed on 20 plays of modes 11
and 13: no two wasted flips are consecutive and the glues number `r_0 - 1`.)

**The idea.** The glues split into chains, one after each stuck position
(plus the opening one). If, at every stuck position, a uniform restart were
followed on average by a chain of more than `11/7` glues, then, because the
restart's coins are fresh at that position, the expected number of glues would
be at least `11/7` times the expected number of stuck positions, which gives
the record. The same argument in the units of the gap potential needs the
expected *value* of a restart and its chain (the restart's -1 plus the step
values of the glues up to the next stuck position) to be at least
`-(3/22 - eps)` at every stuck position. Either would be a statement about a
single position with fresh coins, with no fairness assumption: the cleanest
form the record could take.

**Both fail.** `./run_game chainlen N` and `chainval N` compute both quantities
exactly at every stuck stack of `N` (top value 0), and `hardlen` hill-climbs
for the worst one with a minimum number of runs.

* *Chain length.* The ladder `0 2 1 4 3 6 5 ...` (reversed pairs, then the
  rest in order) is stuck with `k` runs for every `k`, and every restart is
  followed by exactly one glue before the next stuck position. Mode 11 and
  mode 13 play it with about one wasted flip per glue throughout (0.49 n wasted
  flips at 200 pancakes). It is harmless for the record (it starts with
  `r_0 = n/2` and is sorted in 0.99 n flips), but it shows that no bound per
  glue can hold: each of its glues is a junction worth +1, which is exactly
  what the gap potential counts. So chain length is the wrong unit.
* *Chain value.* Over every stuck stack of up to 10 pancakes the average
  expected chain value is positive (+1.3 to +1.7), but its minimum reaches
  -1 (for example `0 1 4 8 9 3 6 7 5 2`, 7 runs) and 2 to 3% of the stuck
  stacks with 6 to 8 runs fall below `-3/22`. Hill climbing finds -0.67 at
  20 pancakes (14 runs) and -0.97 at 30 pancakes (26 runs). The 30-pancake
  example is fully hostile, has four runs of length 2 among 22 single values
  and only odd gaps (lengths 1, 1, 5 and 19): its restarts are followed by
  chains of 4.6 glues on average, almost all worth 0.

So every bound on the cost of a single stuck position with fresh coins fails,
in either unit, and for any minimum number of runs. The bad positions are the
ones with few valuable edges (mostly odd gaps), the same ones that make fully
hostile positions possible. A proof has to show that a play cannot keep
returning to such positions, which is an amortized statement across positions
(the common obstruction of `notebook/alternating-graph.md`, section 1), not a
one-step one. The one-step idea is ruled out in both forms.

## 23. Credits by glue type: ruled out

Section 22 tried two units for the chain after a stuck position (glues, and
step values). Both are special cases of a three-parameter family that keeps
an exactly known total, so it was worth testing the whole family at once.

**Two conservation laws.** Sort glues by what they do to their gap: a
junction glue `J` removes a gap of length 1 (worth +1), a split `S` cuts a gap
into an odd and an even piece or into two odd pieces (worth 0), an even end
glue `E` shortens an even gap, including one of length 2 (worth +1), an odd
end glue `O` shortens an odd gap of length at least 3 (worth 0), and `B` cuts
an odd gap into two even pieces (worth -1). Each `J` removes one gap and each
split adds one, and each `E` removes an even gap while each `O` adds one and
each `B` adds two, so over a play

```text
#J - #S - #B = gaps_0,        #E - #O - 2 #B = E_0,
```

the numbers of gaps and of even gaps at the start (at most 1 and 1 for a stack
without adjacencies, counted from the first glue).

**The reduction.** Give a glue the credit `alpha + beta (#J - #S - #B) + gamma (#E - #O - 2 #B)`
counted for that glue alone: `alpha + beta` for `J`, `alpha - beta` for `S`,
`alpha + gamma` for `E`, `alpha - gamma` for `O`, `alpha - beta - 2 gamma` for `B`.
The credits of a whole play add up to `alpha (r_0 - 1) + beta gaps_0 + gamma E_0`.
If at every stuck position (with more than some fixed number of runs) the
chain after mode 11's move earns at least 1 credit on average over the move's
coins, then, since those coins are fresh, `E[S]` is at most the total, and
`f <= r_0 - 1 + S + 6` gives the record as soon as `alpha < 7/11`, the credits
of `J`, `S`, `E` and `O` are non-negative (so that the opening chain, before any
stuck position, cannot go below 0), and two mild conditions hold for stacks
with adjacencies (`(1 + alpha)/2 + beta/2 <= 18/11` and
`2 (1 + alpha)/3 + (beta + gamma)/3 <= 18/11`, from the extreme stacks with
`n/2` gaps of length 1, and with `n/3` gaps of length 2). Section 22's two
attempts are `alpha = 7/11, beta = gamma = 0` (chain length) and `alpha = 1/2, beta = gamma = 1/2` (step value) plus a
slack.

**Ruled out by two explicit families.** `./run_game chaintypes <stack>` gives
the expected number of glues of each type in the chain after mode 11's move,
and a cutting-plane search (linear program for the smallest `alpha`, then hill
climbing for positions that violate the current credits) found the families
that decide it:

* the ladder `0 2 1 4 3 6 5 ...` of section 22: every restart is followed by
  one `E` glue (the single value 0 lands across a gap of length 2), so
  `alpha + gamma >= 1`;
* the *closed ladder with a gap*: pairs `(16 15) (18 17) ... (n-2 n-3) (0 n-1)`
  on top, then `11, (2 1), 14, (9 10), (7 8), 12, (4 3), (6 5), 13`. Every
  junction has its upper end on top, it is fully hostile with `n/2 + 2` runs at
  every even size tested (20 to 80 pancakes), and every lift of a ladder pair
  is a trap: only 6 lifts are followed by a glue at every size tested, and
  each of those is followed by a
  single glue worth 0 and then a stuck position. The glue is a split with
  chance 9/16 and an odd end glue with chance 7/16, so
  `alpha - (9/16) beta - (7/16) gamma >= 1`.

With `alpha + beta >= 0` (the junction credit is non-negative), these give
`1 <= alpha + (9/16) alpha - (7/16) (1 - alpha) = 2 alpha - 7/16`, so
`alpha >= 23/32 = 0.719 > 7/11 = 0.636`, and the families have arbitrarily many
runs, so no lower bound on the number of runs helps. The linear program over the positions found by search agrees (smallest
`alpha` 0.70 using only stacks of 32 pancakes with at least 16 runs; 0.96 with
the smaller ones too). Dropping the condition on `B` does not help, since
neither family uses it. Both families are checked in Python, independently of
the C code.

The second family is also the sharpest example so far of funneling (missing
piece (2) of `notebook/randomized-run-game.md`): however long the ladder, a
uniform restart has only 6 options, all inside the same small region, because
everything else is a trap. Any proof must cope with stacks where the restart
coin has a bounded number of outcomes.

## 24. Stalls per junction: the average is far below the threshold, single junctions are not

Sections 22 and 23 showed that no bound on one stuck position at a time can
work. This section tries the next unit up: one junction over its whole life.

**The reduction.** In mode 11 (and 13) every stuck position either has a single
value on top (`L` of them) or has a long top run `U` whose top value faces the
bottom of a long run: the edge between them is a junction (both its neighbours
are glued), and the position *stalls* that junction. A junction never grows
and is glued exactly once, so

```text
S = L + sum over the junctions of a play of their stalls,
```

and by the first conservation law of section 23, `#J = #S + #B + gaps_0`, the
number of junctions is at most `(G + gaps_0)/2` (`G = r_0 - 1` glues). With
`f <= G + S + 6`, the record follows if

```text
E[stalls] <= sigma E[#junctions]  and  E[L] <= lambda n,  with sigma / 2 + lambda < 7/11,
```

for every stack (for a stack with adjacencies `G + gaps_0 <= n` keeps the same
condition). So junctions may stall up to about `14/11 = 1.27` times each on
average. (Replayed in Python on 16 plays of modes 11 and 13: every stuck
position is a single top or stalls a junction, junctions are glued once, and
there are at most `(G + gaps_0 + 1)/2` of them.)

**The average.** Mode 11 with its own coins (16 seeds):

| stack | stalls per junction | junctions per glue | single tops per play |
| --- | ---: | ---: | ---: |
| random, 200 | 0.57 | 0.39 | 1.1 |
| grown for fully hostile positions, 120 | 0.52 | 0.42 | 0.4 |
| grown against mode 11's coin, 160 | 0.75 | 0.41 | 0.6 |
| grown against mode 13's coin, 160 | 0.60 | 0.38 | 1.0 |
| grown against mode 9, 140 | 0.60 | 0.41 | 0.9 |
| ladder, 60 | 0.93 | | |
| closed ladder with a gap, 60 | 0.91 | | |

The two families that defeat every one-position bound (sections 22 and 23)
stall each junction about once, inside the threshold. With an adversary
choosing the coins (playing for fully hostile positions) the average rises to
0.49 to 0.90 on these stacks and to 1.30 on the 40-pancake stack annealed for
it, just over `14/11`, though there junctions are only 0.38 per glue and the
play stays within the record's count of stuck positions.

**One junction at a time: false.** A per-junction lemma would bound, at the
moment a junction appears, its expected number of stalls given the history.
`./run_game jstalls SEEDS K <stack>` estimates this along a play by continuing
it `K` times from each junction's appearance. With 256 continuations, a
junction appearing at flip 143 of a play on a random 200-pancake stack expects
1.47 stalls (another 1.39), and on the stack grown against mode 11's coin one
expects 3.3 (another 2.5), all with mode 11's own coins. So some junctions
are close to certain to stall several times (their two runs sit close in the
stack, section 16, so cuts rarely separate them), and the bound can only hold
on average over the junctions. This is the per-junction form of the same
obstruction as before: an amortized statement over the whole play, with about
a factor 2 of measured slack (0.52 to 0.75 against 1.27).

## 25. Pair formations are free: the threshold per junction rises to 7/4

**Lemma P.** A glue that joins two single values (a *pair formation*) is a
split: its edge lies inside a gap of length at least 3. So it is never a glue
across a valuable edge, never the glue of a free repair, and in mode 11 a pair
formation right after a wasted flip can only follow a fully hostile position.
*Proof.* Both values are single, so both other edges at the glued edge are
unglued; a gap of length 1 has long runs on both sides, a gap of length 2 holds
one single value, and the end edge of a longer gap touches a long run. QED

Splits are exactly the pair formations, so the first conservation law of
section 23 reads: *junction glues = pair formations + initial gaps* (plus one
for the first glue of a stack without adjacencies).

**The reduction.** Write `G` for the glues, `LL` for the pair formations and
`LL_r` for those right after a restart. The glues not right after a wasted flip
number `G - S` and include every pair formation except those `LL_r`, so
`S <= G - LL + LL_r`. With section 24, `S = L + stalls` and the junctions number
at most `LL + gaps_0 + 1`. If `E[stalls] <= sigma E[junctions]`, the two bounds
on `E[S]` are linear in `E[LL]` with opposite signs; eliminating it,

```text
E[S] <= ( sigma (G + gaps_0 + 1 + E[LL_r]) + E[L] ) / (1 + sigma),
```

and since `G + gaps_0 + 1 <= n`, the record follows when
`sigma (4/11 + h) < 7/11 - lambda` with `E[LL_r] <= h n` and `E[L] <= lambda n`:
for `h, lambda -> 0` the threshold is `sigma < 7/4`, against `14/11` in
section 24. The adversary cannot both make few pairs (which keeps the
junctions few) and many stalls per junction. (Every step is replayed in Python
on plays of mode 11, including stored stacks where pair formations do follow
restarts: each such one follows a fully hostile position.)

**Measured** (mode 11, 16 seeds; the threshold uses the measured `h` and
`lambda`):

| stack | stalls per junction | pairs after restarts | threshold |
| --- | ---: | ---: | ---: |
| random, 200 | 0.57 | 0 | 1.74 |
| grown against mode 11's coin, 160 | 0.75 | 0.1 | 1.74 |
| grown for fully hostile positions, 120 | 0.52 | 1.2 | 1.69 |
| annealed against adversarial coins, 40 | 0.61 | 0.4 | 1.69 |
| annealed for fresh hostile positions, 40 | 0.56 | 0.1 | 1.69 |

The margin is a factor 2.3 to 3. With an adversary choosing the coins (playing
for fully hostile positions) the stall rate stays below the threshold on every
stack except the one annealed for it, where 8 of its 9 restarts per play are
followed by pair formations, the threshold falls to 1.13 and the stall rate is
1.30: the coins are needed here too. The uniform version is still false (the
junction that expects 3.3 stalls in section 24 is above 7/4), but the one
expecting 1.47 on a random stack is now inside.

**Relation to the gap potential.** Counting instead the glues that follow
wasted flips (a free repair glues a junction or an even gap end, and both
are bounded by the conservation laws) gives `S <= G/2 + H + B + O(1)`, which is
Theorem C'' without the credit for natural presentations: the same accounting
cut the other way. Section 25's form trades the fully hostile positions for
the stalls per junction, a quantity the player's coins keep at about a third
of its threshold.

## 26. The parity rule never loses a point (Lemma B)

Every bound since section 9 carries a term `B`, the glues worth -1, and every
play ever measured had `B = 0`. It is a theorem.

**Lemma B.** Whenever the top value has a glue worth -1, it also has a glue
worth at least 0. So a player that chooses among glues by the parity rule
(score `4 (change of the sum of g + 2)` before the trap bit and the coin) never
makes a glue worth -1, and its repairs (glues across valuable edges, or the
fixed repairs of section 2, which end in junction, length-2 or end glues) never
do either: `B = 0` for modes 4, 5, 11, 13, 15 and 16.

*Proof.* A glue worth -1 cuts an odd gap of length `L >= 5` at an edge with
even index `j`, `2 <= j <= L - 3` (edges numbered `0, ..., L - 1` along the gap),
leaving two even pieces. Its two values are single, so the top value `x` is a
single value whose two edges are consecutive edges `j` and `i = j +- 1` of that
gap, with `i` odd and `1 <= i <= L - 2`. The far value of edge `i` is single too
(its other edge, index `i +- 1`, is also in the gap), so it is the top of its own
run and the glue across edge `i` is available; it cuts the gap into pieces `i`
and `L - 1 - i`, both odd, worth 0. In the score a glue worth 0 beats one worth -1 by 4,
more than the trap bit (2) and the coin (at most 3 after multiplying by 4)
can make up. QED

Checked exhaustively: at every stack of up to 11 pancakes with a glue
(`./run_game lemmab N`; 3,507,840 positions at 11, of which 354,184 offer a glue
worth -1), one worth at least 0 is offered too and mode 11 never takes the
-1, and `src/hostile_analysis.py` agrees at 9 pancakes (2,564 such positions).
In plays, 324 pairs of a stored stack and a parity player (modes 4, 5, 11,
13, 15, 16; 4 fresh seeds each) made no glue worth -1.

**Consequences.**

1. Theorem C'' for mode 11 reads `f <= start_cost + H - N + 6`, and the
   missing statement is `E[H - N] <= (18/11 - eps) n - start_cost - C`.
2. *The gap-potential bound by counting alone.* Free repairs glue only
   junctions and even gap ends, so pair formations and odd end glues are all
   natural or come right after a restart (in mode 11 every restart's glue is
   worth 0). With `B = 0` the two conservation laws of section 23 give
   `#pairs + #odd ends = (G - gaps_0 - E_0 - 1)/2`, hence
   `S <= G/2 + H + (gaps_0 + E_0 + 1)/2` and `f <= 1.5 (r_0 - 1) + H + O(n - r_0) + 7`:
   on a stack without adjacencies, `f <= 1.5 n + H + O(1)` in every play.
   (Replayed in Python on mode 11 plays, with `+ 1` for the first glue.)
3. Section 25's condition did not use `B`; with `B = 0`, consequence 2 is a
   second, independent sufficient condition. The record follows if *either*
   the fully hostile positions after which the restart's glue is worth 0 are
   fewer than `(3/22 - eps) n` *or* junctions stall fewer than about `7/4`
   times each on average.

## 27. Two attacks on the remaining conditions

**An early phase is not easier (ruled out).** Since every glue after the
first `alpha` of them costs at most one more wasted flip, the record would
also follow from at most `(alpha - 4/11) n` stuck positions in the first
`alpha` of the glues, for some fixed `alpha`; if the adversary could not make
early stalls, that early phase might have a deterministic proof. It can.
Profiling the stuck positions by tenth of the glues (`advcoin` prints them):
on a random stack they do come late (none in the first tenth, 3 of 44 in the
first 40%), but on the stack grown against mode 11's coin 27 of 47 come in the
first 40% of the glues, with mode 11's own coins, and with an adversary choosing
the coins on the 40-pancake stack annealed for it, the stalls run at one per
two glues or more from the second tenth on, so that only `alpha >= 0.8`
satisfies the condition there. No fixed early phase is easier than the whole
play.

**The stalls-per-junction condition under direct attack.** Section 25's
condition has not been attacked directly. Objective `sigma_K`: `1000` times its
margin `sigma (4/11 + h) - (7/11 - lambda)` over `K` seeds of mode 11's own
coins (positive means it fails on that stack). The strongest searches so far,
re-measured on 64 seeds they never used (`jstalls`):

| search | margin on its own seeds | stalls per junction, fresh seeds | with an adversary for `H` | threshold |
| --- | ---: | ---: | ---: | ---: |
| anneal, 60 pancakes, 100,000 steps (`anneal sigma_16 60 100000 32`) | -0.35 | 0.595 | 0.77 | 1.67 |
| grow to 160, 1,500 tries a step (`grow sigma_8 160 1500 1500 9 ...`) | -0.34 | 0.595 | 0.74 | 1.58 |

What the searches gain on their own seeds (0.70 to 0.78 stalls per junction)
is overfitting. The condition holds with a factor of about 2.7 to spare on
fresh seeds, and 2.1 against an adversary choosing the coins. Both stacks are stored (`sigma_against_mode11_60`, `_160`).

**The two routes cover each other.** Lemma B's count
`S <= G/2 + H + O(1)` bounds the stalls, and with `B = 0` the junctions are
`G/2` minus the odd end glues `O`, up to constants, so

```text
stalls per junction <= (G/2 + H + O(1)) / (G/2 - O).
```

With few fully hostile positions, reaching `7/4` needs `O >= 0.21 G`. Measured,
`O` is 0.085 to 0.15 of the glues in every play (fair or adversarial coins);
the attack against `sigma` raised it from about 0.12 to 0.15, which is how it
lowered the junctions to 0.35 of the glues. So an adversary that defeats the
stalls-per-junction route must make many odd end glues *and* stall each
junction often, while one that defeats the gap route must make fully hostile
positions frequent; no stack found does either.

## 28. Escaping for good: the whole question as one position at a time

Sections 22 to 25 tried bounds for one stuck position, one chain and one
junction, and all failed somewhere. This section takes the whole future of a
fully hostile position as the unit.

**Theorem E (escape reduction).** For a fully hostile position `F`, let `e(F)`
be its *escape chance*: the probability, over mode 11's restart at `F` and all
its later coins, that the play meets no further fully hostile position before
the stack is one run. If every fully hostile position with more than `R` runs
has `e(F) >= p`, then for every stack

```text
E[H] <= R + 1/p,  so  E[flips] <= start_cost + R + 1/p + 6.
```

*Proof.* Mode 11's moves depend only on the current position and fresh coins,
so after the `i`-th fully hostile position `F_i` the rest of the play is a play
from `F_i`, and a next one follows with probability `1 - e(F_i)`. By Lemma R the
run count drops between fully hostile positions, so those with more than `R`
runs come first, and their number is dominated by a geometric variable with
mean `1/p`; at most `R` others follow. Theorem C'' with Lemma B (`N >= 0`)
gives the second bound. QED

Two consequences:

* a constant `p` gives `E[flips] <= 1.5 n + O(1)` on every stack, far below the
  record;
* the record itself needs only `E[H] <= (3/22 - eps) n`, so it is enough that every
  fully hostile position escapes with probability at least about
  `(22/3) / n = 7.4 / n`.

The second is the weakest one-position requirement so far: a fully hostile
position may lead to further ones almost surely, as long as it escapes with
probability of order `1/n`. To break it, a stack would need fully hostile
positions from which another one follows with probability at least
`1 - 7.4/n`, over every restart and every later coin.

**Measured.** `./run_game escape SEEDS K <stack>` estimates `e(F)` at every
fully hostile position met in plays (`K` continuations each), and `hardescape`
hill-climbs for small escape chances (with fixed coins, so its winners are
re-measured with fresh ones):

| where | escape chance |
| --- | --- |
| positions met in 32 plays on the stored attack stacks (6 stacks, 232 positions) | mean 0.49 to 0.95, smallest 0.22 |
| closed ladder with a gap (section 23), 20, 40, 80 pancakes | 0.77, 0.78, 0.78 |
| exact, every fully hostile stack of 10 and of 11 pancakes (`src/hostile_analysis.py escape N`) | smallest 3/7 (8 runs), 7/12 (7 runs) |
| hill climbing, 24 pancakes, re-measured on 4,096 fresh continuations | 0.164 (22 runs: one junction and an odd gap of 21) |
| hill climbing, 32 and 40 pancakes, re-measured on 2,048 | smallest 0.32 and 0.53 |

At 8 and 9 pancakes no play meets two fully hostile positions (every escape
chance is 1), and every fully hostile stack of up to 10 pancakes has at least
3 restart options. The worst position found is again the near
adjacency-free kind. (Correction, section 29: at 24 pancakes its 0.164 is
*below* `7.4/24 = 0.31`, so the uniform weak form fails there; the threshold
only bites for large `n`, and section 29 shows a few such positions do no
harm.)

**What this is and is not.** `e(F)` is a statement about the whole future of a
position, so a lower bound for it is the strong conjecture of section 21 (a
bounded expected number of fully hostile positions) restated one position at a
time, not an easier problem; what Theorem E adds is that the record needs only
an escape chance of order `1/n`, and the clean test it gives. The natural
attack on that weak form is a fully hostile position with very few restart
options whose forced continuation reaches another one; none exists up to 10
pancakes.

## 29. The escape identity: only the average escape chance matters

Theorem E needs every fully hostile position to escape, so a single bad
position spoils it, and section 28 even overstated the evidence: the
24-pancake position with escape chance 0.164 is below `7.4/24 = 0.31`. The
fix is an identity.

**Escape identity.** For every stack, with `F_1, F_2, ...` the fully hostile
positions met in a play of mode 11 and `e(F)` their escape chances,

```text
E[ e(F_1) + e(F_2) + ... + e(F_H) ] = P(H >= 1).
```

*Proof.* `F_i` is the last fully hostile position of the play exactly when
it escapes, and given the play up to `F_i` that happens with probability
`e(F_i)` (mode 11 has no memory). So the left side is the expected number of
last fully hostile positions, which is `P(H >= 1)`. QED

So `E[H] = P(H >= 1) / e_bar`, where `e_bar` is the average escape chance of the
fully hostile positions met, each counted as often as it is expected to be
met. Consequences:

1. *High-escape positions are automatically rare:* for every `p`, the expected
   number of fully hostile positions met whose escape chance is at least `p`
   is at most `1/p`.
2. *Robust Theorem E:* `E[H] <= 1/p + E[number met with escape chance below p]`.
   A few positions that escape rarely cost only their own visits.
3. With Theorem C'' and Lemma B, the record follows if, on every stack, the
   fully hostile positions met have average escape chance at least about
   `(22/3) / n`, or if those with escape chance below some fixed `p` are met
   fewer than `(3/22 - eps) n - 1/p` times on average.

**Checked.** Exactly, over every coin of mode 11, for every stack of 9 and of
10 pancakes (`src/hostile_analysis.py identity N`: 1,110 and 17,086 stacks
that can meet a fully hostile position), the two sides agree; the largest
expected number of fully hostile positions is 1 at 9 pancakes and `11/7` at 10
(the stack of section 28 with escape chance 3/7). By sampling
(`./run_game escape 64 64 <stack>`, 64 plays, escape chances from 64
continuations each): 2.00 fully hostile positions per play against
`P(H >= 1) / e_bar = 2.04` on the stack grown for them, 1.70 against 1.70 on
`long_restart_chain`, 1.34 against 1.38 on `hostile_against_mode11_40`.

The open question is unchanged in substance: it is the statement that the
fully hostile positions a play meets are not, on average, ones from which
another follows almost surely. What the identity removes is the need for a
bound at every single position.

## 30. Restarts over every boundary: ruled out

**Why it looked promising.** By Lemma J2, a closed junction in state `tb`
(upper end at the top of its run, lower end at the bottom of its) stays
closed under every flip that covers both of its runs; only a cut *between*
them opens it. When the two runs lie directly on top of each other, that is
one boundary, and in the closed ladder of section 23 every such boundary is a
trap (the lift there is followed by no glue). Mode 11 restarts only among
lifts followed by a glue, so it can never cut there: the funneling of
section 23 seemed to be what keeps such fully hostile structures alive. A
restart uniform over *every* run boundary, traps included (`ALLRESTART=1`),
costs nothing extra in Theorem C'' (the restart is unpaid either way, and
after a trap the next stuck position has the opened junction as a free
repair), and it would cut between those runs.

**Measured** (64 plays each, mode 11's own coins otherwise; escape chances
from 32 continuations):

| stack | fully hostile per play, mode 11 | every boundary | flips per n, mode 11 | every boundary |
| --- | ---: | ---: | ---: | ---: |
| grown for fully hostile positions, 120 | 2.00 | 2.00 | 1.122 | 1.135 |
| `long_restart_chain`, 20 | 1.70 | 1.94 | 1.073 | 1.092 |
| `hostile_against_mode11_40` | 1.34 | 1.47 | 1.148 | 1.151 |
| `adversarial_coins_mode11`, 40 | 0.66 | 0.70 | 1.156 | 1.156 |
| closed ladder with a gap, 40 | 1.28 | 1.27 | 0.956 | 0.953 |
| the 24-pancake stack of section 28 | 1.91 | 1.94 | 1.109 | 1.132 |
| random, 200 | 0 | 0 | 1.202 | 1.202 |

The wider restart never helps: it meets as many fully hostile positions or
more, escapes slightly less often (mean escape chance 0.46 against 0.50 on
the first stack) and costs slightly more flips. On the closed ladder itself,
where it should unlock the closed junctions, nothing changes: almost all of
its fully hostile positions are the first one, before any restart. So the
exclusion of traps from the restart is not what protects fully hostile
structures, and spending the slack on wider restarts does not buy escape.

## 31. Reproduction

```bash
cc -O2 -std=c11 -o run_game src/run_game.c -lm
./run_game repstat 3 16 <stack>          # counts and the bound of Theorem 1
./run_game reptape 9 5 <stack>           # one play: counts and its cuts
REPTRACE=1 ./run_game repstat 9 1 <stack> # print every stuck position and its repair
./run_game nlplay 6 8 <stack>            # the never-losing player: flips, losses, longest repair
./run_game exhaustsafe 10 6              # every stuck stack of 10: least non-losing length
./run_game hardstuck 24 6000 8 24        # hill climbing for a stuck position needing long repairs
./run_game exhaustksafe 11 8 16          # every stuck stack of 11: is it 8-safe?
./run_game hardksafe 20 8000 8 20 120    # hill climbing for a stuck position that is not 8-safe
./run_game ksplay 6 8 4 <stack>          # the K-safe player: flips, losses, K-safe blocks
SEEDOFF=1000 ./run_game repstat 7 32 <stack>  # natural and stalled presentations, fresh seeds
SEEDOFF=1000 ./run_game repstat 13 32 <stack> # the same for the random-restart player
./run_game grow coin13_8 160 1500 1500 9 3 14 7 9 13 11 4 5 12 8 1 0 15 6 2 10
python3 src/restart_analysis.py concentration 20 30 1 5   # Lemma I and the flat concentration
python3 src/restart_analysis.py pairing random_200 ./run_game
./run_game grow coinmix_4 160 1500 1500 9 3 14 7 9 13 11 4 5 12 8 1 0 15 6 2 10
./run_game grow invcoin5_4 160 1500 1500 9 3 14 7 9 13 11 4 5 12 8 1 0 15 6 2 10
python3 src/restart_analysis.py mixing random_200 ./run_game 13
SEEDOFF=1000 ./run_game repstat 15 32 <stack>   # the restart player with aimed restarts
python3 src/restart_analysis.py stallcount random_200 ./run_game 13
./run_game grow repaid13_8 160 1500 1500 9 3 14 7 9 13 11 4 5 12 8 1 0 15 6 2 10
SEEDOFF=1000 ./run_game repstat 11 32 <stack>    # Theorem C'' line, fully hostile positions = restarts
./run_game grow anyrep11_8 160 1500 1500 9 3 14 7 9 13 11 4 5 12 8 1 0 15 6 2 10
./run_game grow fhstall11_8 120 1500 1500 9 3 14 7 9 13 11 4 5 12 8 1 0 15 6 2 10
./run_game grow coin7_8 160 1500 1500 9 3 14 7 9 13 11 4 5 12 8 1 0 15 6 2 10
./run_game grow rpb3_8 200 3000 3000 9 3 14 7 9 13 11 4 5 12 8 1 0 15 6 2 10
./run_game hlemma 11                        # Lemma H on every stuck stack of 11
python3 src/hostile_analysis.py lemma 9     # the same from an independent implementation
./run_game m11play 64 <stack>               # mode 11 replayed from its move list
./run_game advcoin 0 16 60 6 <stack>        # an adversary picks mode 11's coins
ADVMASK=4 ./run_game advcoin 0 16 60 12 <stack>   # ... only the restarts
./run_game anneal advfh_2 40 6000 1         # a stack where the adversary forces many
CHAINQ=1 ./run_game fhgaps 0 0 0 800 <stack> # chain chances, spacing and approaches
./run_game chainex 11                       # restart chain chance, every hostile stack of 11
python3 src/hostile_analysis.py chain 10
./run_game hardchain 20 200000 1            # hill climbing for a large chain chance
FRESHADV=1 ./run_game advcoin 0 16 60 8 <stack>   # the adversary for fresh positions
./run_game anneal advfr_2 40 5000 6         # a stack where it forces many
ADVMASK=3 ./run_game anneal advfh_4 40 5000 7   # an adversary for everything but the restarts
./run_game anneal advlh_2 40 5000 8         # the adversary's potential loss against the allowance
./run_game grow detls0 160 1500 1500 9 3 14 7 9 13 11 4 5 12 8 1 0 15 6 2 10   # mode 11 without coins
./run_game grow rloss5_1 160 1500 1500 9 3 14 7 9 13 11 4 5 12 8 1 0 15 6 2 10 # the same search on mode 5
./run_game chainlen 10                      # expected chain length after a restart, every stuck stack
./run_game chainval 10                      # expected value of a restart and its chain
./run_game chainlenpos 0 2 1 4 3 6 5 8 7 9  # one stuck stack: both quantities
HARDVAL=1 ./run_game hardlen 30 15 20000 1  # a stuck stack with many runs and value near -1
./run_game chaintypes 16 15 18 17 0 19 11 2 1 14 9 10 7 8 12 4 3 6 5 13   # glue types of the chain
HARDTYPE=1 TYPEW=0.7009,-0.7009,0.2991 ./run_game hardlen 32 16 20000 11   # violators of given credits
./run_game typesall 10 6                    # every stuck stack of 10 with 6 runs or more: glue types
ADVMASK=0 ./run_game advcoin 0 1 1 16 <stack>   # stalls, single tops, junctions and glues per play
./run_game jstalls 16 256 <stack>           # stalls per junction, and expected stalls at appearance
ADVMASK=0 ./run_game advcoin 0 1 1 16 <stack>   # also pairs, pairs after restarts and restarts
./run_game lemmab 11                        # Lemma B at every stack of 11 with a glue
./run_game anneal sigma_16 60 100000 32      # against the stalls-per-junction condition
./run_game jstalls 64 1 <stack>              # stalls per junction on fresh seeds
./run_game escape 32 64 <stack>              # escape chances at the fully hostile positions met
./run_game hardescape 24 12 40000 2 48       # a fully hostile stack that rarely escapes
python3 src/hostile_analysis.py escape 10    # exact escape chances, every fully hostile stack of 10
python3 src/hostile_analysis.py identity 10  # the escape identity exactly, every stack of 10
ALLRESTART=1 ./run_game escape 64 32 <stack> # restarts over every run boundary, traps included
python3 src/hostile_analysis.py trace 0 1 3 8 9 2 4 5 7 6
python3 src/hostile_analysis.py concat ./run_game   # do hostile gadgets add up?
python3 -m pytest -q tests/test_gap_potential.py
```
