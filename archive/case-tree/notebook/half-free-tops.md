# Half-free tops and the attachment potential

**Status.** No new upper bound is claimed. This note continues
`notebook/unit-game-reduction.md`. It introduces a potential that credits
attachments, proves a move table under it, and shows that every loss a
strategy is forced to take is tied to one attached pair in a wrong
orientation. The open question is reduced to one counting statement
(section 6). Probes say the attachment-aware player stays well below the
record's allowance on every stack found, but that is evidence, not proof.

| result | kind | where |
| --- | --- | --- |
| Theorem 7: total cost `<= nu_0 - 2 A_0 + d_Phi + 4` for the attachment potential `Phi` | proved | section 2 |
| Proposition 8: move table under `Phi`; attaching at a half-free top costs nothing | proved, replayed on 19,793 positions | section 3 |
| Corollary 9: every forced loss is one of four wrong-orientation patterns, each resolving one attached pair | proved | section 4 |
| Probe: rule-based, `Phi`-greedy and portfolio players under annealing; the portfolio never ended in debt | evidence | section 5 |
| The open lemma | open | section 6 |
| Proposition 10 and Corollary 11: the only two-move attaches, and why they cannot be coupled in general | proved, replayed | section 7 |
| Proposition 12: when one loose value separates them, the two orientations couple and exactly one resolves for free | proved, replayed | section 7 |

## 1. Attachments

Work in the unit game with the full merge rule (`notebook/unit-game-reduction.md`,
section 1). Every free value `q` has exactly one target neighbour that is not
its partner; call it `v(q)`. The free unit `q` is *attached* when it is
stack-adjacent to the block unit containing `v(q)` and `v(q)` is that block's
end value next to `q`. When the pair of an attached `q` forms next to `q`, the
full merge rule joins it to the block at once: the pair formation and the
join, a drop of 3, happen in a single move.

Only one attachment per pair can be cashed this way (the pair has one
junction to form), so credit is per pair. Let `A` be the number of unformed
partner pairs with at least one attached value, and

```text
Phi = 3F + 2B - 2A = nu - 2A.
```

`A` depends only on stack adjacencies of units. A move changes exactly one
stack adjacency (at its cut) and merges units, so `A`, unlike orientation
counts such as `#stuck`, changes by `O(1)` per move.

## 2. The accounting

Let `d_Phi` be the number of Phase-1 moves minus the drop of `Phi`.

**Theorem 7.** For any play of the unit game from `U(pi)`,

```text
total sorting cost <= nu(pi) - 2 A_0 + d_Phi + 4 <= nu(pi) + d_Phi + 4.
```

*Proof.* At the end of Phase 1 there are no free values, so `A = 0` and
`Phi = 2 B_1`. Phase 1 costs `Phi_0 - 2 B_1 + d_Phi` with
`Phi_0 = nu_0 - 2 A_0`. Theorem 1 of the unit-game note adds `2 B_1 + 4`.
QED.

So Corollary 2 of the unit-game note holds with `d_Phi` in place of `d`: a
strategy with `d_Phi <= alpha F_0 + B_0 + c`, `alpha < 3/11`, beats `18n/11`.
Initial attachments only help.

## 3. The move table under `Phi`

A move *breaks* an attachment when one of its cuts separates an attached value
from its block. Every cut of a macro below is at a unit boundary, and the
proofs check which junctions the cuts touch.

**Proposition 8.** In the unit game with the full merge rule:

| move | precondition | moves | `Phi`-debt |
| --- | --- | ---: | ---: |
| C1 | top `t` free, unless its partner hangs below its block and `t` is not attached | 1 | `<= 0` |
| C3 | top block's top-side exterior is a top end | 1 | `<= -1` |
| flip then C3 | bottom-side exterior is a top end | 2 | `<= 0` |
| Proposition 4 join, own bottom side or anywhere | a well-oriented pair | 2 | `<= 0` |
| C2 | top-side exterior `q` free, `q`'s partner not attached on the side C2 cuts | 3 | `<= 0` |
| attach | bottom-side exterior `q*` free, not directly below the top, its pair not yet credited | 2 | `<= 0` |
| E1: cash on arrival | top `t` free, unattached, its partner hangs directly below its block | 2 | `<= 1` |
| E2: cash below the top | the top block's free bottom-side exterior is attached directly below it | 2 | `<= 1` |
| E3: attach a credited pair | as attach, but the other value of the pair is already attached | 2 | `<= 2` |

*Proof sketch, by cuts.* C1 cuts directly above the partner `p`; that junction
is an attachment only if `p` hangs below its block, which is excluded. If `t`
or `p` is attached on its other side, the new pair joins that block at once
and the pair's credit is consumed: `nu` drops by 3, `A` by 1. The joins of
Proposition 4 and C3 cut only next to block ends whose outer neighbour is in a
block, which no free value can be attached to. C2's three cuts touch `q`'s
junctions, which cannot hold an attachment (`v(q)` is in the top block, whose
facing value toward `q`'s position is the wrong end), and one junction of the
partner `r`, excluded by the precondition. Attach cuts below `q*` (an
attachment of `q*` could only be to the top block, which is above) and above
the reversed top block (whose top value faces `q*`, now at the top of the
stack); it creates one credited pair: `Phi` drops by 2 in 2 moves. E1 is the
two-move cash (bring `p` up with its block under it, land it on `t`); E2
reverses the top block and its attached value and lands the value on its
partner. Both form the pair next to its block: `nu` drops by 3 and `A` by 1, so
`Phi` drops by 1 in 2 moves. E3 is an attach that adds no credit. QED.

`src/check_phi_moves.py` replays every row on 19,793 positions reached by
random play from random stacks (3,021 of them with attachments): no row ever
exceeds its stated `Phi`-debt.

There is a second attach, of the same cost, with the opposite orientation:
reverse the top block alone, then land it on `q*`, which puts the block above
`q*`. The first orientation pays off when the partner of `q*` later arrives on
top; the second when `q*` later sits directly above a landing target and
surfaces with its block underneath it.

## 4. The only forced losses

**Corollary 9.** If the top has no move of `Phi`-debt `<= 0` from the table,
then no well-oriented block pair exists anywhere, and the top is one of:

- **E1**: a free top whose partner hangs directly below its block;
- **E2**: a top block whose free bottom-side exterior is attached directly
  below it, with a bottom end on its top side (or a free top-side exterior whose
  partner blocks C2);
- **E3**: a half-free top whose free exterior belongs to an already-credited
  pair;
- **E4**: a top block whose free top-side exterior's partner is attached on the
  side C2 cuts, with no neutral move on the bottom side.

*Proof.* A free top has C1 unless E1 holds. A top block has C3 or flip-C3 or a
Proposition 4 join on its bottom side whenever an exterior is a suitable block
end; otherwise C2 (top side free) or attach (bottom side free) applies unless
blocked by the conditions listed. Any well-oriented pair elsewhere gives a
neutral join. QED.

Each pattern resolves an attached pair: E1 and E2 form it at debt 1; E3 and E4
are best answered by cashing the pair they collide with (debt at most 2). An
attached pair is created at no cost by an attach move, comes free with the
initial stack (`A_0`, already credited in Theorem 7), or arises incidentally
(a free gain of 2). So

```text
d_Phi <= #E1 + #E2 + 2 #E3 + 2 #E4,
```

and every term counts attachments made by the strategy that are later caught
in a wrong orientation. Compared with escaping at every half-free top (one
unit each), attaching costs at most the same and nothing when the attachment
is cashed naturally.

## 5. Probes

Two new explicit players (`src/attach_strategy.py`, and `phi` in
`src/probe_unit_game.py`):

- **Attach player.** Fixed rules in this order: C1 (or E1 cash); C3; flip then
  C3; Proposition 4 on its bottom side; C2; Proposition 4 elsewhere; at a
  half-free top, cash an outstanding attachment, otherwise attach. No search.
- **`Phi`-greedy player.** The myopic search of `notebook/unit-game-reduction.md`,
  section 6, scored with `Phi` instead of `nu`. It finds every macro of the
  table.

Worst stacks found by simulated annealing (debt minus `B_0`, all `B_0 = 0`):

| player | `n` | steps | worst debt | `F_0` | per pair |
| --- | ---: | ---: | ---: | ---: | ---: |
| attach | 24 | 20,000 | 4 | 12 | 0.33 |
| attach | 40 | 20,000 | 2 | 20 | 0.10 |
| attach | 64 | 20,000 | 2 | 32 | 0.06 |
| attach | 100 | 10,000 | -1 | 50 | -0.02 |
| `Phi`-greedy | 24 | 4,000 | 3 | 12 | 0.25 |
| `Phi`-greedy, disciplined | 24 | 4,000 | 3 | 12 | 0.25 |
| `Phi`-greedy, disciplined | 32 | 2,000 | 2 | 16 | 0.13 |
| `Phi`-greedy, disciplined | 40 | 1,000 | 1 | 20 | 0.05 |
| portfolio (best of the three) | 24 | 4,000 | 0 | 12 | 0.00 |
| portfolio (best of the three) | 32 | 2,000 | -2 | 16 | -0.13 |

Certificates in `data/unit_game/attach_instances.json`, replayed as complete
physical sorting words (debt / total flips):

| stack | `n` | attach | `Phi`-greedy | disciplined | `18n/11` |
| --- | ---: | ---: | ---: | ---: | ---: |
| attach-annealed-n24 | 24 | 4 / 39 | -3 / 35 | -4 / 33 | 39.3 |
| phi-annealed-n24 | 24 | -1 / 31 | 3 / 40 | -1 / 37 | 39.3 |
| phi-disciplined-annealed-n24 | 24 | -2 / 35 | -1 / 37 | 3 / 40 | 39.3 |
| phi-disciplined-annealed-n32 | 32 | -5 / 41 | -3 / 47 | 2 / 52 | 52.4 |
| phi-disciplined-annealed-n40 | 40 | -6 / 54 | -3 / 59 | 1 / 63 | 65.5 |
| portfolio-annealed-n24 | 24 | 0 / 34 | 0 / 37 | 0 / 37 | 39.3 |
| portfolio-annealed-n32 | 32 | -2 / 45 | -2 / 47 | -2 / 47 | 52.4 |

Each player's worst stack is easy for the other two. Since all three are
explicit, the *portfolio* that simulates the three and plays the best is an
explicit strategy too, and an adversary has to defeat all three at once.
Annealing found no stack on which the portfolio ends in debt (worst `0` at
`n = 24`, `-2` at `n = 32`). It is the strongest explicit candidate so far;
like everything in this section it is evidence, not a bound.

Reading. The rule-based attach player loses only through attachments it
wastes: on its worst stack a later C2 consumed the attached value from the
other side, and a second attachment was cashed by the three-move route.
Scoring the myopic search with `Phi` removes both effects. That player keeps
several attachments open and cashes them in bulk (single moves with drops of
7 and 5 on a traced stack), and it finishes every stored hard stack of the
earlier probes with a surplus of 3 to 12. Its losses all sit at the patterns
of Corollary 9 with no well-oriented pair anywhere (checked in
`tests/test_half_free.py`), but the plain greedy version can hit the same
attachment several times. The *disciplined* version answers every E1 or E2
position by cashing, so each attachment costs at most one unit.

Even so, annealing reaches about `1/4` per pair against both versions at
`n = 24`, just under the `3/11 ~ 0.27` allowance. On the disciplined player's
worst stack all five losses are E1 or E2 cashes, each paid once; the beam
player sorts the same stack in 28 flips (debt `-9`) against a record bound of
39.3. Explicit greedy play is therefore near the edge; global planning is far
from it.

Losses are rare on random stacks (0.045 per pair for the disciplined player
over 400 stacks with `16 <= n <= 40`), but they can come in quick succession:
the number of pairs formed between two consecutive losses was 0 or 1 in 47 of
236 cases. A proof cannot simply space losses out; it has to charge them to
gains (one-flip joins and natural cashes).

## 6. The open lemma

By Theorem 7 and Corollary 9, either of these implies a record:

> **Orientation lemma.** Some strategy creates attachments only at half-free
> tops and has at most `(3/11 - eps) F_0 + O(B_0 + 1)` E-events.

> **Frequency lemma.** Some strategy meets at most `(3/11 - eps) F_0 + O(B_0 + 1)`
> half-free tops (each then costs at most one unit, by escaping or attaching).

The three-pair gadget of the unit-game note forces one half-free top per three
pairs on naive play, so the frequency lemma needs a strategy that steers away
from such gadgets; the orientation lemma instead needs most attachments to
resolve naturally. Section 5 rules out a pure spacing argument: losses can
follow each other with no pair formed in between, so they must be charged to
gains.

Levers the strategy has and the adversary must defeat:

- **Orientation choice.** The two attach orientations of section 3 pay off on
  opposite events (the partner arriving on top, or the attached value
  surfacing with its block beneath it). Section 7 shows that coupling the two
  works only when a single loose value separates the block from its exterior;
  in general the two attaches leave the rest of the stack in different orders.
- **Postponing.** A cash can wait while any neutral move is available; forced
  losses need the global absence of well-oriented pairs (Corollary 9).
- **Portfolios.** Each probe player's worst stack is easy for the others, so
  an explicit strategy that simulates several players and keeps the best
  forces the adversary to beat all of them at once. A proof for a portfolio
  would bound the *minimum* of several debts, for example by averaging.

## 7. The coupling attempt, and why it stops short

The orientation lever of section 6 suggests a coupling: if the two attach
orientations left the rest of the stack identical, any continuation that
ignores the attachment's orientation would play the same from both until the
attachment matters, and a look-ahead could then pick the orientation that
resolves it for free. This section proves where that works and where it
cannot.

Write the stack as `J P q* C`: `J` the top block, `q*` its free bottom-side
exterior, `P` the (nonempty) units between them, `C` the rest.

**Proposition 10 (the two-move attaches).** Exactly two sequences of two moves
attach `q*` to the bottom value `j*` of `J`:

```text
up:    P      q* rev(J) C       reverse through q*, then everything above rev(J)
down:  rev(P) J  q*     C       reverse J alone, then everything above q*
```

*Proof.* A move creates one stack adjacency: the old top unit's top value
against the unit below the cut. Before any move the top value is `J`'s top
value `j`, not `j*`, so the attachment is created by the second move. Then
either `q*` is the top unit after the first move, which happens only by
reversing through `q*` (giving up), or the top unit has `j*` on top, which
happens only by reversing `J` alone (giving down). In each case the second
cut is forced. QED. Replayed on 3,000 positions: no other two-move sequence
attaches `q*`.

**Corollary 11 (where coupling breaks).** The two attaches leave identical
surroundings exactly when `rev(P) = P` as a sequence of oriented units, that
is when `P` is a single free value (a block reverses its orientation, and two
or more units reverse their order). Otherwise any two attaches with identical
surroundings and opposite orientations need three moves on one side, for
example "down" followed by reversing `P` back. That third move is exactly the
unit the coupling was meant to save.

**Proposition 12 (the special case works).** Let `P` be a single free value
`p`. Both attaches give `p Q C`, where `Q` is the attachment (`q*` and `J`)
with opposite orientations. Any continuation that never cuts inside `Q` and
never joins anything to `Q` makes the same moves from both until one of:

- (a) `Q` surfaces;
- (b) the partner of `q*` arrives on top;
- (c) a move lands a unit directly on `Q`, where a merge may happen in one
  orientation only.

At (a) and at (b), exactly one orientation resolves the attachment in one
move.

*Proof.* Until then the configurations agree outside `Q` and the moves do not
look inside it. At (a) the surfacing move exposes the end of `Q` that faced
down, which is `q*` in exactly one orientation; `q*` then lands on its partner
with `J` beneath it. At (b) the partner must land directly on `q*`, so the cut
is just above `q*`, which is outside `Q` in exactly one orientation. QED.

Replayed (`src/check_attach_coupling.py`, 3,000 positions, 189 with `P` a
single free value, using a blind continuation of C1 chains and escapes): the
two plays agreed up to every decision. In every one of the 100 decisions of
type (a) or (b), some orientation dropped the potential by 3 in one move; in
93 exactly one did, and in 7 partner arrivals the other orientation also
dropped by 3 through an unrelated incidental join. 25 runs diverged by an
incidental merge (case (c)).

So in this special case a look-ahead choice of orientation makes the
attachment free. It covers only about 6% of the half-free-like positions
sampled.

**The general case, measured.** For the other 2,811 positions, the same blind
continuation was run separately after each attach until the attachment's
decision event. Of the 1,643 attachments where both runs reached one, both
attaches were good in 433, exactly one was good in 920, and both were bad in
290 (18%). Choosing the better attach therefore helps a lot in practice, but
nothing forces one of them to be good.

**Conclusion.** The orientation lemma does not follow from coupling the two
orientations: the cheap attaches differ in the order of `P`, and making them
agree costs the flip in question. Routes that remain open:

1. shape the stack before attaching so that `P` is a single free value (the
   free case of Proposition 12);
2. charge attachments for which both orientations fail to gains made elsewhere;
3. the frequency lemma of section 6.

Route 1 is measured below and does not pay.

**Route 1, measured: shaping the gap first does not pay.** At a half-free top
the only `Phi`-neutral move is the attach itself, so any move spent reshaping
the gap costs a unit at once; shaping only helps if earlier neutral play
already leaves a single free value in the gap. `src/check_gap_shaping.py`
measures both sides. From 1,500 random half-free-like positions, a top block
with a single free value as its gap is unreachable within two moves in 1,060
cases; it is reachable at `Phi`-debt `<= 0` in 187 (mostly positions already in
that shape), at debt 1 in 94 and at debt 2 or more in 159. In 300 plays of the
disciplined `Phi` player on random stacks with `16 <= n <= 40`, only 8 of 138
attach moves met the free case. Steering into the free case costs about the
unit it would save.

## 8. Claim ledger

**Proved here**: Theorem 7, Proposition 8, Corollary 9, Proposition 10,
Corollary 11, Proposition 12.

**Replayed**: the move table on 19,793 positions (`src/check_phi_moves.py`);
the attach identities and the special-case coupling on 3,000 positions
(`src/check_attach_coupling.py`); the probe certificates in
`data/unit_game/attach_instances.json`.

**Not proved**: either lemma of section 6; any value of `alpha`.

## 9. Reproduction

```bash
python3 src/check_phi_moves.py 20000 1
python3 src/check_attach_coupling.py 3000 1
python3 src/check_gap_shaping.py
python3 src/probe_unit_game.py attach 24 20000 31
python3 src/probe_unit_game.py phi 24 4000 41
python3 src/probe_unit_game.py phi-disciplined 24 4000 51
python3 src/probe_unit_game.py portfolio 24 4000 61
```
