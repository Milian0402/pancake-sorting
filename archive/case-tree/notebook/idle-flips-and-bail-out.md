# Idle flips, bail-out, and what the record still needs

**Status.** No new upper bound is claimed. This note is mathematics only. It
gives an exact formula for the debt of any unit-game play, proves that a play
can always be abandoned at a cost of one flip per remaining free pair, records
how a flip changes the orientation class of every block pair, and states the
record in its sharpest remaining form. Notation: the unit game with the full
merge rule (`notebook/unit-game-reduction.md`); `nu = 3 f + 2 b` for `f` free
pairs and `b` blocks; debt = flips minus the drop of `nu`; `F_0`, `B_0` at the
start.

## 1. Every flip is idle, a pair landing, or a block join

By Lemma 1 of `notebook/stuck-top-lookahead.md`, a flip lowers `nu` only at the
single *bonding cut* of the position. So every flip is exactly one of:

- **idle**: drop 0;
- a **landing** (C1 type): the top is a free value `t` and lands on its partner
  `p`;
- a **join** (C3 type): the top is a block and lands on a block whose top value
  is the exterior of its top value.

**Lemma 1.1.** A join lowers `nu` by exactly 2. A landing lowers `nu` by
`1 + 2m`, where `m` in `{0, 1, 2}` counts the attachments it cashes: `t`
attached to the block directly below it, and `p` attached to the block directly
below `p`.

*Proof.* Only one adjacency is new after a flip: the old top, reversed, against
the unit below the cut. Inside the reversed prefix every adjacent pair faces
the same two values as before (the pair is reversed as a whole), and those
pairs were not bonded, or they would already have merged. After a join, the
merged block's neighbours face it with the same values as before: no further
bond, drop 2. After a landing, the new pair `[t p]` is a block, so its
neighbours may now bond with it. Above `t` sits the unit that was directly
below `t`, reversed, facing `t` with the same end as before; the bond exists
exactly when that unit is a block whose facing end is target-adjacent to `t`,
that is, when `t` was attached to it. Below `p` nothing moved; the bond exists
exactly when `p` was attached to the block below it. A merged neighbour faces
its own other neighbour with unchanged values, so nothing cascades further.
QED.

**Proposition 1.2 (debt identity).** In any play that ends with no free value,

```text
flips = F_0 + K + Z,        debt = Z - K - 2 M,
```

where `Z` counts idle flips, `K` joins, and `M` the attachments cashed by
landings.

*Proof.* A pair forms only by a bond between two free partners, which needs a
new adjacency, hence a cut, with one of them on top: a landing. Every free pair
forms exactly once, so there are `F_0` landings. By Lemma 1.1 the total drop is
`F_0 + 2M + 2K`. QED.

So the debt is the number of idle flips, minus one for every join made by a
single flip, minus two for every attachment that a landing cashes. In these
terms:

| macro | idle | join | landing cash | debt |
| --- | ---: | ---: | ---: | ---: |
| C1 (plain) | 0 | 0 | 0 | 0 |
| C3 | 0 | 1 | 0 | -1 |
| two-flip join (Proposition 4) | 1 | 1 | 0 | 0 |
| C2 | 2 | 0 | 1 | 0 |
| attach (either orientation) | 2 | 0 | 0 | +2 |
| cash in two flips | 1 | 0 | 1 | -1 |
| cash in three flips | 2 | 0 | 1 | 0 |
| a free landing on an attached value | 0 | 0 | 1 | -2 |
| join `J` and `W` the hard way | 2 | 1 | 0 | +1 |
| lift a free value and land it | 1 | 0 | 0 | +1 |

**Corollary 1.3.** A free top never needs an idle flip: its partner is free and
below it, so its landing is always available. Idle flips are needed only at a
block top with no join, and by Corollary 6 of the reduction note a loss can be
forced only at a half-free top. At a stuck top every flip
is idle, so whatever a player does there costs one idle flip that only a later
join or landing cash can repay.

## 2. Bail-out

**Theorem B (bail-out).** Let a unit-game play reach, after some flips, a
position with `f` free pairs, `b` blocks and debt `d` so far. Then the stack can
be sorted with at most

```text
nu_0 + d + f + 4
```

flips in total.

*Proof.* Treat every unit of the position as a signed atom, a free value being
an atom of one value (either sign). Theorem 2.1 of `notebook/record-proof.md`
is stated for states without free values, but its proof (Reductions I to III
on the signed atom word, each costing two flips and removing one active atom,
or the all-negative word at two flips per atom) never uses the length of an
atom, and a one-value atom is the same physical stack in either orientation.
So it sorts the `m = b + 2f` atoms into one cyclic run with at most `2m`
flips, and at most 4 more flips finish (`finish_cyclic_run`). The flips so far number `d + nu_0 - nu`, where
`nu = 3f + 2b`. Total: `d + nu_0 - nu + 2b + 4f + 4 = nu_0 + d + f + 4`. QED.

Replayed (`all_block_phase` and `finish_cyclic_run` of `src/unit_game.py`) at
6,140 positions of `look8` plays: the excess over `nu + f` was at most 3.

**Corollary 2.2.** For every stack and every play,

```text
f(stack) <= nu_0 + min over t of (d_t + f_t) + 4.
```

The record follows from a strategy for which, on every stack, some moment has
`d_t + f_t <= (3/11 - eps) F_0 + B_0 + C`.

So losses late in the play never cost more than one flip per free pair that is
still left. On join-variant-grown-1-n140 (`data/unit_game/look_variant_instances.json`)
the variant that joins chains link by link ends at debt 56; it makes 21
hard-way joins in a row with 3 free pairs left and 9 more with 1 left. The
best moment to bail out is when 7 free pairs remain, at debt 19: total 26.
That is a large saving, but still above the record's allowance of about 19 (3/11 of its 70 pairs), because
runs of 2 to 7 such joins also occur earlier. The corollary cannot help with a
steady loss: bailing out when a fraction `phi` of the pairs is left costs
`phi F_0` on its own.

The same accounting allows a partial version, the *declare* move: turning one
free pair into two one-value atoms raises `nu` by exactly 1 (`-3 + 2 + 2`) and
keeps the final accounting valid, because the final phase handles one-value
atoms exactly as in Theorem B. It costs the same as every other way of leaving a stuck
top without an attachment.

## 3. How a flip changes a block pair's orientation

Call a value-adjacent block pair, upper `X` and lower `Y`, `UV` when `X` faces
`Y` with its `U` end and `Y` faces `X` with its `V` end (`U, V` in top/bottom).
It is well oriented when `U` is bottom (Proposition 4: joinable with one idle
flip).

**Lemma 3.1.** Under a flip of the first `k` units:

- if the cut separates `X` from `Y` (only `X` is reversed), `X` stays above
  and its facing end turns over: `TB <-> BB`, `TT <-> BT`;
- if both are reversed, they swap places and both facing ends turn over:
  `BB <-> TT`, while `BT` and `TB` are unchanged;
- if neither is reversed, nothing changes.

*Proof.* Reversing a prefix reverses the order of its units and turns each one
over. QED.

Consequences.

1. A `TB` pair (the stuck kind) stays `TB` under every flip that does not
   separate it, and becomes well oriented exactly when a flip separates it.
   Flipping the top block `J` alone separates it from every block below, so all
   of `J`'s pairs become well oriented at the cost of one idle flip; this is
   the first flip of "join `J` and `W` the hard way".
2. A chain of `TB` pairs (the pattern `-1, -2, ..., -r` of Theorem 2.1, and
   the stuck-position lemma of `notebook/attachment-repayment.md`) is carried
   intact by any flip whose cut lies outside it. Phase 2 sorts such a chain
   within its budget of 2 per block, so joining its links during Phase 1 is
   pure loss: each link joined there costs two idle flips and one join (debt
   `+1`), unless some bonding flip happens to separate the link first.
3. A bonding flip can separate a link only if its cut falls between the two
   blocks in the stack. The cut of a landing lies directly above a free value,
   and the cut of a join directly above a block whose top value is the
   exterior of the top block's top value. Nothing forces bonding cuts to
   avoid a chain; on the grown stacks, the attach-based players, whose play
   keeps moving, met such chains far less often than the variants that join
   them.

**Lemma 3.2 (what a join needs).** A join flip lands the top block `T` on a
block `Y` exactly when the pair `T` above `Y` is `TT` (both face each other
with their top values) and `T` is on top. Counting only flips whose cut
separates or contains the pair, reaching `TT` takes at least: none from `TT`,
one containing flip from `BB`, one separating flip from `BT`, and from `TB` a
separating flip followed later by a containing flip. So if those preparatory
flips are idle, joining the pair costs, net of the join's gain of 1: `-1` from
`TT`, `0` from `BB` or `BT`, `+1` from `TB`.

*Proof.* The join reverses `T` alone onto `Y`, so `T`'s top value must meet
`Y`'s top value: `T` faces with its top and `Y` with its top. By Lemma 3.1, a
containing flip fixes `TB` and `BT` and swaps `BB` with `TT`, and a separating
flip swaps `TB` with `BB` and `TT` with `BT`. From `TB` a containing flip
changes nothing, so a separating flip must come first, giving `BB`, and then a
containing flip gives `TT`. The other cases are one step. QED.

Preparation is free when it is done by bonding flips: every landing and every
join separates the pairs that straddle its cut and contains those above it.
That is how gains arise without being planned.

**Remark 3.3 (why joining the hard way cascades).** Joining `J` and `W` the
hard way flips `J` alone, then everything through `W`, then everything above
`J`. Let `W2` be `W`'s other neighbour in a chain of `TB` pairs, below `W`.
The first flip involves neither `W` nor `W2`; the second and the third each
separate `W` from `W2`. By Lemma 3.1 the pair `W`, `W2` therefore keeps its
class `TB`. When `W` lay directly under `J`, the merged block is the new top
and faces `W2` exactly as `J` faced `W`: a stuck top again. A chain of `k`
blocks stacked one under the other thus costs `k - 1`, which is the cascade
the join variant meets (21 joins in a row with three free pairs left on
join-variant-grown-1-n140). A single separating flip would instead have left the
next pair `BB`, joinable at no net cost.

## 4. What the record needs, in these terms

Put together: a strategy beats `18n/11` if, on every stack, at some moment of
its play

```text
Z_t - K_t - 2 M_t + f_t  <=  (3/11 - eps) F_0 + B_0 + C,
```

that is, if its idle flips so far, less its single-flip joins and twice its
landing cashes, plus the free pairs still left, stay below the allowance.

What is known about the parts:

- **Idle flips are forced only at block tops without a join**
  (Corollary 1.3), and at a stuck top every continuation starts with one
  (Lemma 2 of the look-ahead note pins down the only shapes that can repay it
  within a few flips).
- **They cannot be repaid by counting alone.** The variants that answer every
  deep stuck top with a single `+1` resolution are driven to debts of 0.8 to
  0.9 per pair by growers, with chains of `TB` pairs doing the damage
  (look-ahead note, section 6). Any proof must use a mechanism that produces
  later joins or landing cashes.
- **Joins are prepared by the flips that pass over a pair** (Lemma 3.2). The
  parity of separating flips decides whether a pair of blocks facing away
  from each other ever becomes cheap to join; landings do this preparation
  for free but uncontrolled.
- **Attachments are such a mechanism.** An attach move spends two idle flips
  on an attachment that a later landing can cash for 2 with no idle flip. For
  `attach2` no attachment was ever lost on 672 test stacks, so (with
  Proposition A' of the repayment note) its debt is the total number of idle
  flips spent cashing its attachments (0 after a free landing, 1 for a
  two-flip cash, 2 for a three-flip cash), minus its joins and other gains.
- **No local potential certifies any of the players**, even with a look-ahead
  built in (look-ahead note, section 5), so the repayment must be shown by a
  global argument.
- **The game itself is not the obstacle on small stacks**: best play ends at
  least 1 below `B_0` on every stack of at most 10 pancakes.

The cleanest open statement is therefore about the attach mechanism. For one
fixed attach-based player (`hyb8` is the strongest so far), show that the idle
flips spent at stuck tops and on cashing, net of the joins and landing cashes
they make possible, are at most `(3/11 - eps) F_0 + B_0 + C`, or, by
Corollary 2.2, that this holds up to some moment when few enough free pairs
are left.
