# The unit game: one obligation left for a prefix-only record

**Status.** No new upper bound is claimed. This note proves that the second of
the two obligations in `notebook/record-proof.md`, section 7 (the
"arbitrary-state extension") is not needed, and that the first one is
narrower than earlier notes assumed: two value-adjacent blocks can be joined
in two flips whenever the upper one faces with its bottom end, so a "stuck"
block is never a blocked top. It also answers the first open item of
`notebook/unit-budget-and-orientation-game.md`, section 12, and records a
probe of concrete players.

| result | kind | where |
| --- | --- | --- |
| Theorem 1: any stack costs at most `nu_0 + d + 4`, where `d` is the debt of any play of the unit game | proved, replayed on 44,066 stacks in two merge rules | sections 1 to 3 |
| Proposition 4: a two-flip join for every well-oriented block pair; the only forced loss is a *half-free* top | proved, replayed on 3,314 joins | section 4 |
| Proposition 3: an attachment-free three-pair gadget that forces a half-free top | proved for all spectators, replayed | section 5 |
| Probe: myopic play is pushed to about `1/4` to `1/3` debt per pair; rollout and beam play: no positive debt found | evidence, replayable certificates | section 6 |

## 1. The unit game

Values `0..n-1` on the target cycle, `n` even, partners `(2i, 2i+1)`, Hunter's
runs, free values, blocks, and `nu = 3F + 2B` exactly as in
`notebook/record-proof.md`, section 1.

A *unit configuration* splits the stack into consecutive segments called units.
A unit is either one free value (a *free unit*) or a *block unit*: a segment of
target-adjacent values, running monotonically along the cycle, that contains
only complete partner pairs. Its potential is

```text
nu(U) = 3 (#free units)/2 + 2 (#block units).
```

The *initial configuration* `U(pi)` makes every Hunter block a block unit and
every other value a free unit, **including values that are physically attached
to a block or cross-paired**. Free units of `U(pi)` are exactly Hunter's free
values and its block units are exactly Hunter's blocks, so

```text
nu(U(pi)) = nu(pi).
```

A *move* reverses the first `k` units, i.e. performs the physical prefix
reversal whose length is the total size of those units. Afterwards two
stack-adjacent units merge into one block unit when

1. both are free units holding partner values (a partner bond), or
2. both are block units and their facing values are target-adjacent (a join).

A free unit never merges with a block, so attachments and cross pairs are
ignored. Merging is checked across the whole configuration (`merge='all'` in
`src/unit_game.py`). Merging only at the cut of the move (`merge='cut'`) is
also sound and is replayed too, but it is a strictly weaker game: it cannot
see the last step of C2 or the C1-attach bonus, where a new pair lands next to
a block end that was already there. A play's *debt* is its number of moves
minus its potential drop.

**Lemma A (merging is sound).** A merged unit is a block unit. *Proof.* Case 1
is a complete pair of target-adjacent values. In case 2 let `u` be the bottom
value of the upper block `X` and `l` the top value of the lower block `Y`, with
`l = u + e`, `e = +-1`. The value sets of `X` and `Y` are disjoint target
intervals; `u` is an end of `X`'s interval and `l` is an end of `Y`'s, so the
intervals are adjacent at `u | l`. Reading `X` downward therefore approaches
`u` in direction `e`, and reading `Y` downward leaves `l` in direction `e`. The
concatenation is one monotone run of complete pairs. QED.

Every move cuts at a unit boundary, so a block unit is never split. The game
recognises fewer bonds than physics, never more.

## 2. The theorem

**Theorem 1.** Let `pi` be any stack. Suppose a play of the unit game from
`U(pi)` reaches, after `t` moves, a configuration with no free units and `m`
block units. Then `pi` can be sorted in at most

```text
t + 2m + 4 = nu(pi) + d + 4
```

prefix reversals, where `d = t - (nu(U(pi)) - 2m)` is the debt of the play.

*Proof.* The `t` moves are physical prefix reversals. When no free unit is
left, the `m` block units are target intervals with an orientation that tile
the cycle. Cut the cycle at a boundary between two of them and read them as a
signed word of `m` atoms. Theorem 2.1 of `notebook/record-proof.md` sorts any
signed word of `m` atoms to one cyclic target run in at most `2m` reversals and
never cuts inside an atom. Its proof uses nothing about the atoms beyond this
(they need not be maximal runs; an atom may happen to be bonded to its stack
neighbour). Corollary 5 below gives an independent `2m` bound. Hunter's
Lemma 2.2 finishes in at most 4 more. Finally `nu(U) = 2m` at the end, so
`t + 2m = nu(U(pi)) + d = nu(pi) + d`. QED.

**Corollary 2 (record criterion).** If some strategy for the unit game has debt
at most `alpha F_0 + B_0 + c` from every initial configuration, with
`alpha < 3/11` and `c` absolute, then

```text
f(n) <= (3 + alpha) n/2 + O(1) < 18n/11.
```

*Proof.* Theorem 1 and the arithmetic of `notebook/record-proof.md`,
Theorem 6.1. QED.

## 3. What this removes, and what it does not

`notebook/record-proof.md`, section 7, listed two obligations: lone-and-pure
scheduling, and an arbitrary-state extension that would handle attached and
cross-paired runs "without a linear loss". Theorem 1 makes the second one
unnecessary. Attached and cross-paired values are free values in Hunter's
count, so the unit game simply treats them as free units, and the physical
stack never has to respect the ignored adjacencies: cutting them is legal and
does not appear in the unit game's bookkeeping. Proposition 4.1's stack
`(7,5,1,2,3,0,4,6)` is an example: its attached value `1` is an ordinary free
unit, and the reference replay sorts the stack in 7 flips with unit debt 0
under the cut-only rule and `-2` under the full rule, which sees the bonus
join when `0` lands on `1` next to `[3,2]`.

What remains is the first obligation, stated for the unit game:

> **The one remaining statement.** There is a unit-game strategy whose debt
> from every configuration is at most `alpha F_0 + B_0 + c` with
> `alpha < 3/11`.

A caution for whoever proves it: the statement must cover **every unit
configuration**, not only stacks that are physically lone-and-pure. `U(pi)`
may place free unit `3` directly on free unit `4`, or a free value next to the
matching end of a block. A proof phrased in units, orientations and the moves
below covers these automatically, because every flip count and potential drop
used (C1, C2, C3, the two-flip joins of section 4, bad joins and escapes)
depends only on the unit configuration. A free value lying next to the
matching end of a block can only add a bonus merge when its pair forms.

## 4. Two-flip joins, and the only forced loss

Call two block units *value-adjacent* when an end value of one is
target-adjacent to an end value of the other; these are their *facing* values.
For value-adjacent blocks `X` above `W` on the stack, say the pair is
*well-oriented* when `X`'s facing value is the bottom value of `X`.

**Proposition 4 (two-flip join).** A well-oriented pair is joined by two
moves, wherever the two blocks are. Write the stack as `A X B W C`.

```text
W faces with its bottom value (BB):
A X B W C -> rev(W) rev(B) rev(X) rev(A) C      reverse through W
          -> B W rev(X) rev(A) C                reverse everything above rev(X)

W faces with its top value (BT):
A X B W C -> rev(X) rev(A) B W C                reverse through X
          -> rev(B) A X W C                     reverse everything above W
```

*Proof.* In BB the first move turns `X` over, so its facing value is now its
top value, and puts `W` on top with its facing value up; the second move
reverses `W B` back, leaving `W`'s facing value at its bottom, directly on top
of `rev(X)`. In BT the first move brings `X` to the top with its facing value
up; the second lands it on `W`'s top value. Every cut is at a unit boundary.
QED.

The only well-oriented pair that involves the top block `J` is `J` with the
block on `J`'s *bottom-side* exterior: `J` is above everything, and its
bottom value faces that side. So:

**Corollary 5 (the all-block phase never blocks).** If `F = 0` and `B >= 2`,
the top block always has a join of at most two moves: C3 if its top-side
exterior is a top end, otherwise Proposition 4 on its bottom side, whose
exterior is a block end. Joining greedily at the top therefore finishes the
all-block phase in at most `2(B-1)` moves, a second proof of the `2B` bound of
`notebook/record-proof.md`, Theorem 2.1.

**Corollary 6 (the only forced loss).** In the unit game the top has a move of
net at least zero among C1, C3, C2 and the joins of Proposition 4, unless all
of the following hold:

- the top is a block `J`;
- the exterior on `J`'s top side is the **bottom** end of a block (otherwise C3
  or C2 applies);
- the exterior on `J`'s bottom side is a **free** value (otherwise
  Proposition 4 applies with `J` itself);
- every value-adjacent block pair on the stack is ill-oriented (otherwise
  Proposition 4 applies elsewhere).

Call such a top *half-free*.

This corrects three statements in earlier notes. In
`notebook/unit-budget-and-orientation-game.md`, section 4, a `(B,B)` boundary
costs two moves, not four, and a stuck block (both exteriors bottom ends) is
never blocked when it surfaces: its bottom side is a well-oriented pair. The
definition of a blocked top in the earlier pairing argument, section 3
("J's other exterior is not a top end") should read "is free". And the chain
accounting of `notebook/unit-budget-and-orientation-game.md`, section 5, which
charged bad joins to stuck blocks, is superseded: by Corollary 5 the adversary
gets nothing from blocks alone. Both gadgets in this repository, the two-pair
gadget and Proposition 3 below, end at half-free tops.

## 5. An attachment-free half-free gadget

`notebook/unit-budget-and-orientation-game.md`, section 12, asked for a
blocked-top gadget in a singleton sea that never passes through an attached
state. Here is one with three pairs.

Let `U = (u0, u1) = (2a, 2a+1)` and `Y = (y0, y1) = (2a+2, 2a+3)`, let
`X = (x, x')` be any other pair except `(2a-2, 2a-1)`, and let `A`, `B`, `D`
be any words of the remaining values such that the stack

```text
y1 A u0 y0 B x u1 x' D
```

has no target adjacency at all. Play C1 three times:

```text
y1 A u0 y0 B x u1 x' D
-> u0 rev(A) y1 y0 B x u1 x' D          (y1 lands on y0)
-> x rev(B) y0 y1 A u0 u1 x' D          (u0 lands on u1)
-> u1 u0 rev(A) y1 y0 B x x' D          (x lands on x')
```

**Proposition 3.** Every state above is lone-and-pure, each move lowers `nu` by
exactly 1, and the final top is half-free.

*Proof.* A prefix reversal creates exactly one new stack adjacency, at its cut,
and the three cuts create the partner adjacencies `y1 y0`, `u0 u1`, `x x'`.
The initial stack has no target adjacency, so the only target adjacencies ever
present are these partner pairs, and every run is a single value or a complete
pair. Hence every state is lone-and-pure and every C1 is neutral. At the end
the top block is `[u1, u0]` with top value `u1`; its non-partner neighbour is
`u1 + 1 = y0`, which is the bottom end of `[y1, y0]`. Its other end `u0` has
outer neighbour `u0 - 1`, whose pair is not `X`, so `u0 - 1` is free. The only
blocks are `U`, `Y`, `X`; `U` above `Y` faces with its top value, and if `X`
is value-adjacent to `Y` then `Y` lies above `X` and faces it with its top
value `y1`. So no pair is well-oriented. QED.

So a controller that plays C1 whenever the top is free pays one unit per three
pairs on this gadget, `alpha = 1/3 > 3/11`, without any attachment. The
adversary does not need attachments; the two-pair gadget's brief attachment
was incidental.

Whether other macros escape depends on the spectators. On the canonical
instance `5 0 2 4 9 6 3 7 1 8` a three-flip continuation is neutral, because
the unit directly below the top block happens to be the partner of the top
block's outer neighbour. On `1 6 10 0 5 8 3 11 2 7 4 9` no sequence of at most
four physical flips (all `11^4` of them) lowers `nu` by its length: every local
answer loses at least one unit. The proposition does not show that the gadget
can be chained against every controller.

## 6. Probe: who loses, and how much

`src/probe_unit_game.py` defines three players with full information and a
simulated-annealing adversary over stacks.

- **Myopic.** Plays the best macro of at most two unit flips (three if every
  shorter one loses), scored by potential drop minus flips, plus a small bonus
  when the new top has a non-losing move. Macros that drop nothing are not
  played.
- **Rollout.** At every decision, plays each of the myopic player's six best
  macros, finishes Phase 1 with the myopic player, and keeps the macro that
  ends best. Still an explicit rule, about one second per stack at `n = 32`.
- **Beam.** Beam search over all unit-boundary flips, width 2000, ranked by
  running debt. Its word is a certificate: an upper bound on the optimal
  unit-game debt of that stack.

Worst stacks found by annealing (debt minus `B_0`, all with `B_0 = 0`):

| player attacked | `n` | steps | worst debt | `F_0` | per pair |
| --- | ---: | ---: | ---: | ---: | ---: |
| myopic | 24 | 3,000 | 4 | 12 | 0.33 |
| myopic | 32 | 2,000 | 3 | 16 | 0.19 |
| myopic | 40 | 1,500 | 5 | 20 | 0.25 |
| rollout | 24 | 500 | -3 | 12 | -0.25 |
| rollout | 32 | 300 | -4 | 16 | -0.25 |
| rollout | 40 | 200 | -6 | 20 | -0.30 |
| beam (width 200) | 20 | 700 | -4 | 10 | -0.40 |
| beam (width 200) | 28 | 500 | -6 | 14 | -0.43 |

Certificates in `data/unit_game/probe_instances.json`, replayed as complete
physical sorting words (Phase 1, then Theorem 2.1, then the finishing flips):

| stack | `n` | `F_0` | myopic debt / flips | rollout debt / flips | beam debt / flips | `18n/11` |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| myopic-annealed-n24 | 24 | 12 | 4 / 40 | -4 / 34 | -9 / 29 | 39.3 |
| myopic-annealed-n32 | 32 | 16 | 3 / 52 | -6 / 44 | -11 / 39 | 52.4 |
| myopic-annealed-n40 | 40 | 20 | 5 / 66 | -10 / 52 | -18 / 44 | 65.5 |
| rollout-annealed-n24 | 24 | 12 | 0 / 31 | -3 / 30 | -8 / 30 | 39.3 |
| rollout-annealed-n32 | 32 | 16 | -3 / 46 | -4 / 45 | -11 / 39 | 52.4 |
| rollout-annealed-n40 | 40 | 20 | -4 / 56 | -6 / 55 | -16 / 46 | 65.5 |
| beam-annealed-n20 | 20 | 10 | 0 / 32 | -4 / 27 | -7 / 24 | 32.7 |
| beam-annealed-n28 | 28 | 14 | -3 / 42 | -6 / 34 | -10 / 34 | 45.8 |

Reading. Short lookahead is not enough: the myopic player sits at about
`1/4` to `1/3` of a unit per pair, at or above the `3/11` the record allows,
and annealing gets weaker as `n` grows, so the true worst case is likely
higher. On two of its stacks its complete sorting word is longer than
`18n/11` (40 against 39.3, 66 against 65.5). All 13 losses it takes across the
eight probe stacks come at half-free tops, as Corollary 6 requires (replayed by
`src/check_unit_game.py`). Looking further ahead removes
them on every stack found so far: the rollout and beam players turned every
myopic-hard stack into a surplus, and annealing against them found no stack
with positive debt. This is evidence about direction, not a bound.

*A direction, not a result.* At a half-free top `J` with free bottom-side
exterior `q*`, two moves attach `q*` to `J`'s bottom value (reverse through
`q*`, then reverse everything above `rev(J)`), dropping nothing: debt `+2`.
Later the pair of `q*` forms next to `J`, which joins it at once (drop 3).
If the partner arrives on top by itself while `q*` lies above `J`, or `q*`
arrives on top with `J` under it, that takes one move (debt `-2`). Otherwise
it takes a deliberate two or three moves (debt `-1` or `0`), which keep the
attachment. So an outstanding attachment is a move of net at least zero at any
later half-free top. Whether attaching beats paying one unit per half-free top
in the worst case is open.

*Correction history.* The first version of this note used the cut-only merge
rule. That rule cannot complete C2, so the myopic player appeared to lose
`0.64` to `0.75` per pair. With the full merge rule the same stacks give the
numbers above.

## 7. Claim ledger

**Proved here**

- Lemma A and Theorem 1: the unit game bounds the physical cost of every stack.
- Corollary 2: a record follows from a unit-game strategy alone.
- Proposition 4 and Corollaries 5 and 6: two-flip joins; the all-block phase
  never blocks; the only forced loss is a half-free top.
- Proposition 3: the attachment-free three-pair gadget.

**Replayed** (`src/check_unit_game.py`, `tests/test_unit_game.py`)

- 44,066 stacks (all `n <= 8`, 1,500 random and 1,500 attachment-rich stacks
  with `10 <= n <= 40`, and Proposition 4.1's stack), in both merge rules: unit
  `nu` equals Hunter `nu`, every reference move has the tabled cost and drop,
  and the complete physical word sorts within `nu_0 + d + 4`.
- Proposition 4 on all 3,314 well-oriented pairs in 3,000 attachment-rich
  stacks.
- The gadget on its canonical instance, on 1,000 random spectator fillings, and
  the four-flip exhaustive check on the strong instance.
- C2 in three moves on 2,000 configurations whose top block has a free
  top-side exterior.
- Every probe certificate, as a complete physical sorting word, and the
  myopic player's 13 losses across the probe stacks, all at half-free tops.

**Not proved**

- Any value of `alpha` for the unit game. The record remains open.
- That half-free tops, the gadget, or any gadget can be forced repeatedly
  against every controller.
- Anything about stacks larger than those probed.

## 8. Reproduction

```bash
python3 src/check_unit_game.py
python3 -m pytest -q tests/test_unit_game.py
python3 src/probe_unit_game.py myopic 24 3000 11
python3 src/probe_unit_game.py rollout 24 500 21
python3 src/probe_unit_game.py beam 28 500 2 200
python3 src/probe_unit_game.py certify NAME 2000 "[...stack...]"
```

The two check commands take a few seconds. The probes are exploratory and
take minutes. They are single-process Python with small memory.
