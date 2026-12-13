# The unit budget and the orientation game: what a prefix-only record actually requires

Status: mathematics only, no new computation. Everything marked *proved* is proved
here by hand from the definitions in `notebook/hunter-potential-correction.md`
and Hunter's paper (arXiv:2211.14678). Everything marked *open* is stated as a
precise conjecture with the quantity that decides it. No new bound is claimed.

Notation: values `0..n-1` on the cycle, partners `(2i, 2i+1)`, runs are maximal
cyclic target-adjacency runs. `S` = free values (partner outside the run),
`F = S/2` free pairs, `B` = blocks (runs containing a complete pair),
`nu = 3F + 2B`. A free value is *lone* if it is a run of its own, *attached* if
its run also contains a block, and *cross-paired* if its run is `[2i+1, 2i+2]`
(two free values, no block). A block is *pure* if its run is exactly the block.

## 1. Hunter's four cases, prefix only, with exact costs (proved)

Let `j` be the top value, `J` its block if it has one, `q` the non-partner
neighbour of `j` (Hunter's `j - o_j`), `Y` the block of `q` if it has one.

| case | condition | flips | `nu` drop | net |
| --- | --- | ---: | ---: | ---: |
| C1 isolated | Free `j`, with both partners unattached | 1 | 1 | 0 |
| C1 attach | Free `j`, with a block continuing the run directly below `j` or directly below its partner | 1 | 3 | +2 |
| C2 | Block `J` contains `j` and `q` is free (hence lone) | 3 | 3 | 0 |
| C3 (good join) | The upper endpoint of `Y` is `q` | 1 | 2 | +1 |
| C4 (bad join) | The lower endpoint of `Y` is `q` | 3 | 2 | -1 |
| escape | any free `z`: bring `z` up, then C1 on `z` | 2 | 1 or 3 | -1 or +1 |

C2's three flips are `pos(q)-1, pos(q), pos(r)-1` when the partner `r` of `q`
is above `q`, and `pos(q)-1, pos(r), pos(q)-1` when `r` is below. In both
sub-cases the top after the macro is a value that was adjacent on the stack to
`r` or `q`, i.e. arbitrary from the controller's point of view.

**Bad-join landing family (proved).** Let the stack be `[J][K_1 .. K_s][M'][Y][R]`
with `q` at the bottom end of `Y`, for any `0 <= s <= |M|` where `M = K_1..K_s M'`
is everything between `J` and `Y`. The three flips
"reverse through `K_s`", "reverse through `Y`", "reverse everything above `J`"
produce `[M'][Y][J][K_1 .. K_s][R]` with `q` adjacent to `j`. Proof: the first
flip gives `[rev K_s .. rev K_1][rev J][M'][Y][R]` with `j` at the bottom of
`rev J`; the second reverses that whole prefix together with `M'` and `Y`, giving
`[rev Y][rev M'][J][K_1 .. K_s][R]` with `j` back on top of `J`; the third
reverses `[rev Y][rev M']` into `[M'][Y]`, so `q` (bottom of `Y`) lands on `j`.
No orientation of any block changes, and with `s = |M|` the merged block `Y J`
is on top with `Y`'s far end as the top value. So after a bad join the controller
chooses which block of `M`, or the merged block itself, is on top.

## 2. The record needs less than Hunter's potential: the unit budget (proved)

Hunter proves `D <= nu - 2` for prefix+suffix. For a prefix-only *record* we do
not need `D <= nu - 2` for every state; we need `f(n) <= c n + O(1)` with
`c < 18/11`. Writing `n = S_0 + sum |X_i|` over the initial blocks,

```text
3n/2 - nu_0 = sum_i (3|X_i|/2 - 2) >= B_0 .
```

So every initial block carries one flip of slack that Hunter's potential does
not use. Combined with a `2B + O(1)` bound for the all-blocks phase (Cohen-Blum,
`2m - 2` for `m >= 10`, Discrete Applied Mathematics 61, 1995; or the
self-contained `2B` of `notebook/record-proof.md`, Theorem 2.1) and Hunter's
Lemma 2.2 (a single cyclic run is within 4 flips of the identity):

**Unit-budget lemma.** Let `B_1` count the blocks remaining once `S = 0`.
If the first phase reaches this state within `3F_0 + 3B_0 - 2B_1 + c` flips, then
`f(n) <= 3n/2 + c + O(1)`. In words: Phase 1 may spend three flips per free pair
and three per initial block, minus two per block it hands to Phase 2. Hunter's
own accounting spends `3F_0 - 2(B_1 - B_0)`, exactly `B_0` less.

**Threshold lemma.** If a strategy sorts every permutation in at most
`nu_0 - 2 + alpha F_0 + beta B_0 + c` flips, then
`f(n) <= (3 + alpha) n/2 + O(1)` when `alpha >= beta - 1`, and this beats the
record iff `alpha < 3/11`. Proof: `nu_0 + alpha F_0 + beta B_0 <= 3F_0 + alpha F_0
+ (2 + beta) B_0 <= (3 + alpha)(F_0 + B_0) <= (3 + alpha) n/2` using
`2 + beta <= 3 + alpha` and `2F_0 + 2B_0 <= n`; then `(3 + alpha)/2 < 18/11`
iff `alpha < 36/11 - 3 = 3/11`.

Consequence: a prefix-only strategy that pays one flip of debt on at most
`27%` of the free pairs, and at most one per initial block, is a new record
(`3/2 + 1/8 = 1.625 < 1.636` already at one escape per four pairs). The whole
question is the *rate* of forced debt, not its existence.

## 3. Where debt can come from at all (proved)

By the table, the only moves with negative net are the bad join and the isolated
escape; the only situation in which the controller cannot make a move of net
`>= 0` is a top block `J` whose top-end non-partner neighbour `q` is a bottom
end and whose bottom-end neighbour `q'` is not a top end (if `q'` is a top end,
"flip `J`, then C3" costs 2 for a drop of 2). Call such a top *blocked*. Every
unit of debt in any strategy built from these moves is charged to a blocked top.

**Closure lemma.** The class of states in which every free value is lone and
every block is pure is closed under C1, C2, C3, bad joins and escapes. Proof:
each move creates exactly one adjacency, between a value and its partner or
between two block ends; a partner join of two lone values makes a pure block; a
partner join of a lone value onto a block extends a pure block; block-block
joins merge pure blocks; no move creates a non-partner adjacency involving a
free value. In this class C1 and escapes always have drop exactly 1, so the
total debt of a game is exactly

```text
debt = (#escapes) + (#bad joins) - (#good joins C3) - (Phase-2 surplus).
```

Outside this class the controller sometimes has more: a free value attached
*below* a block gives an escape of net `+1` (bring it up, then C1: the block
stays attached, 2 flips, drop 3), and so does a value attached *above* a block
whose partner sits above the run. But a value attached above a block whose
partner sits below the run does not: the positioning flip reverses the run and
the C1 cut then destroys the attachment (`notebook/record-proof.md`,
Proposition 4.1, an explicit eight-value counterexample with debt 1). So
attachments are an opportunity, not a guaranteed surplus, and the reduction
of the general case to this class is not automatic. The lone-and-pure class is
still where the adversary's weapon lives, so a proof must win there first; it
must then either show the class dominates or carry attachments and cross pairs
through the charging scheme explicitly (the three-case escape rule in
the earlier pairing argument makes every attachment worth `+1` or `0`, never a loss).

**Landing lemma (proved).** An escape through the free pair `{a, b}` with `a`
above `b` on the stack has exactly two variants: bring `a` up and land it on `b`,
after which the unit directly above `b` is on top, *reversed*, and the new block
has `a` on top; or bring `b` up and land it on `a`, after which the unit that was
directly below `a` is on top in its *original* orientation, and the new block
has `b` on top. So an escape lets the controller choose the orientation of the
realised pair, and offers `2F` landings, each tied to a specific stack neighbour
of a free value.

## 4. Orientation is the adversary's only weapon (proved counting facts)

In the all-blocks phase each block has one top end and one bottom end, and each
end is the exterior neighbour of exactly one other block. Call a block *stuck*
if both its exterior values are bottom ends, *open* if both are top ends.

- Stuckness does not depend on the block's own orientation, only on its
  neighbours'. So a stuck block is blocked whenever it surfaces, in either
  orientation.
- `#stuck = #open`, hence `#stuck <= B/2`: the `B` bottom ends and `B` top ends
  are distributed over `2B` exterior slots, `2 #stuck + #mixed = B` and
  `2 #open + #mixed = B`.
- In the cyclic value order, encode each block by the status `T`/`B` of its
  near end in a fixed direction. A boundary is `(T,T)` (one-flip join from either
  side) exactly at a `B -> T` transition of this word and `(B,B)` (four flips
  from either side) exactly at a `T -> B` transition, so `#(T,T) = #(B,B)`.

*Correction (2026-10-18).* A `(B,B)` boundary costs two flips, not four, and a
stuck block is never blocked when it surfaces: reverse through the block on its
bottom side, then reverse everything above the stuck block
(`notebook/unit-game-reduction.md`, Proposition 4). A surfaced block is blocked
only when its bottom-side exterior is a free value. The chain accounting of
section 5 is superseded by that note's Corollaries 5 and 6.

A bad join changes no orientation (section 1), removes one stuck block, and
produces a stuck merged block iff the far exterior of `Y` is a bottom end. So
the adversary's stuck blocks are consumed one per bad join. New ones arise in
two ways: realising pairs in the right orientations, and *good joins*, whose
merged block inherits both far exteriors and is stuck whenever both are bottom
ends (`notebook/record-proof.md`, Proposition 3.1: `3 2 | 4 5 | 0 1 | 7 6`,
one good flip, stuck top). The good join's `+1` is the natural charge for the
blocked top it creates, but that charging is not yet proved injective. In the lone-and-pure
class the controller never chooses the orientation of a C1 realisation: the top
value lands on its partner. The adversary controls which value surfaces, hence
the orientation of every pair realised by C1. This is the whole game.

**Two-pair gadget (verified by hand).** From `[1][A][4][2][3][R]` (all values
lone in `A`, `R`): C1 on 1 lands it on 2 and brings 4 up; C1 on 4 lands it on 3
and brings `[2,1]` up with 3 the bottom end of `[4,3]`: a blocked top after two
neutral moves. The controller's best local answers all cost one unit (bad join,
escape, "flip then C2"). In this particular gadget the value 3 was attached
below `[1,2]` for one move, and the attached escape (bring 3 up, join it to 4:
2 flips, drop 3) would have paid `+1` instead; the adversary avoids that by
landing on a value not adjacent to the block. The gadget shows the rate the
adversary aims for: one unit of debt per two realised pairs, i.e. `alpha = 1/2`
against a naive controller, which is `7n/4`.

## 5. Chains, and what they cost (proved bounds, one identity cited)

A blocked top starts a chain in the direction of its top end:
`J -> Y_1 -> Y_2 -> ...` where each `Y_{i+1}` contains the far exterior of
`Y_i` and each join is bad while that exterior is a bottom end. The chain ends
at a good join (top end), at a free pair (C2), or by closing the cycle.

- One bad join with the merged block left on top (landing family, `s = |M|`)
  followed by a good join: 4 flips, drop 4. A chain of length 1 ending well is
  paid exactly.
- Doing every bad join of a chain with the merged block left on top costs
  `3r` for `r` joins, then 1 for the closing good join: `3r + 1` for a drop of
  `2r + 2`, debt `r - 1`. For `r = 2` this is the best we know: 7 flips, one
  unit of debt.
- The batching identity `P_r` (`THREE_HALVES.md`, verified through `r = 6` in
  any stack order) does `r` bad joins in `2r + 1` flips but leaves a spectator
  on top and the merged block with the *wrong* end up. Exposing the continuing
  end costs two more flips unless that spectator is empty, so a chain of length
  `r >= 3` ending in a good join costs at most `2r + 4` for a drop of `2r + 2`:
  at most two units per chain, independent of `r`.
- A chain ending at a free pair pays C2 (0) and keeps its debt; the repository's
  exhaustive strip model found this boundary can cost two units in adversarial
  placements (`2r + 5` for `2r + 3` of drop).

So in the lone-and-pure class the debt is at most twice the number of chains of
length `>= 2`, plus the chain-to-free-pair boundaries, plus O(1). Since each
chain of length `>= 2` consumes at least two stuck blocks and `#stuck <= B/2`,
the all-blocks phase alone has debt at most `B/2` under this accounting
(`5/2` per block), against Cohen-Blum's exact `2`. The gap is where
Cohen-Blum's argument, which we could not obtain, does something these moves do
not: see section 6, which shows the same `5/2` is a hard wall for engines.

## 6. Engines cannot do the all-blocks phase (proved)

The notebook's Route B keeps a growing block (an *engine*) at one end of the
stack. For a top engine `G`: a good join is "reverse through the cut above `Y`",
then "reverse through the bottom of `Y`", giving `[rev Y][G][M][R]`; a bad join
is the landing-family move with `s = |M|`, giving `[Y][G][M][R]`; a direction
switch is "reverse `G` alone". In all three, every block other than `G` and the
absorbed `Y` keeps its position order and its orientation.

**Rigidity theorem.** Under a top engine the status of every unabsorbed block's
ends never changes. Hence the cost is fixed by the initial word: 2 per block
whose near end (in the current direction) is a top end, 3 otherwise, plus 1 per
direction switch. In the other direction the roles of the two statuses swap.

**Lower bound.** On the alternating word `T B T B ...` every strategy for the
two-ended queue pays at least `5/2` per block minus O(1): after any good eat on
either end that end's next bit is bad, so eats from one end alternate 2, 3, and
switching ends costs 1 without changing this. So the top engine reaches at best
`5/2` per block, i.e. `5B/2` for a phase whose budget is `2B`.

The bottom engine is worse: it has no direction choice, and its absorption
toggles exactly the blocks between the absorbed block and the engine, which the
adversary controls by placement. Consequence for the repository's route: the
engine game is not the object that decides the theorem for the all-blocks phase;
we use Cohen–Blum there. Only ordinary joins that put the middle section
on top in reverse order can change the orientation word. The engine is
still applicable to the Phase 1 setting in which the
notebook used it, uncovered ladders, because there every move is a partner join.

## 7. What is open, as one number (open)

Let `alpha*` be the infimum over prefix-only strategies of the asymptotic worst
case debt per free pair, in the lone-and-pure class, with Phase 2 delegated to
Cohen-Blum. By the threshold lemma:

- `alpha* < 3/11`  =>  a new record `f(n) <= (3 + alpha*) n/2 + O(1)`;
- `alpha* = 0`     =>  `f(n) <= 3n/2 + O(1)`, Hunter's bound prefix-only;
- `alpha* >= 3/11` =>  this whole family of strategies (Hunter moves, escapes,
  chains, Cohen-Blum) cannot beat `18/11`, and a record needs different moves.

The two-pair gadget gives the adversary `1/2` against a controller that ignores
attachments; nothing so far bounds `alpha*` above by less than `1/2` for a
specific controller, and nothing bounds it below by more than `0`. The exhaustive
`n <= 12` data (running debt `<= 2` under optimal play) is consistent with any of
the three outcomes, because the gadgets need many pairs.

The one computation that would decide the direction, if it is ever run, is not
a permutation sweep: it is the exact min-max value of the abstract
lone-and-pure game (units in value order with `T`/`B` ends, a stack order, the
moves of section 1, the adversary choosing the initial arrangement) as a
function of the number of units. Its growth rate is `alpha*`. Everything else
in this file is proved without it.

## 8. What changes in the repository's picture

- Target corrected: the record does not need `D <= nu - 2` for all states. It
  needs debt `< 3/11` per free pair; initial blocks are already paid for.
- Route B's engine is the right tool for ladders and the wrong tool for the
  all-blocks phase (rigidity theorem). The "hand-off" difficulty of the notebook
  is one face of the orientation game of section 4.
- The adversary's arsenal is now one thing: the orientation of pairs realised by
  forced C1 moves. Singletons, denials and hidden material, which decided the
  `18/11` family, do not exist here (closure lemma).

## 9. Literature facts verified in this session (sources read, not recalled)

- Hunter, arXiv:2211.14678 (2022): `h(k) <= 3k/2 + 4` with prefix and suffix
  reversals. Lemma 2.1: deleting a letter never increases distance, so
  `h(k) <= h(k+1)`; the same argument gives `f(k) <= f(k+1)`. Lemma 2.2: one
  cyclic run is within 4 prefix flips of the identity. Section 4: the subgraph
  of the pancake graph on singleton-free states is *isomorphic to the burnt
  pancake graph* on `k/2` pancakes (partner pair = pancake, order of the pair =
  sign). Remark 4.1: the two greedy rules of thumb are not optimal: `(2,1,4,3)`
  needs 4 flips without breaking a block but 3 with one
  (`2143 -> 4123 -> 3214 -> 1234`), and greedy on `(4,1,2,3)` takes 4 where 2
  suffice. His stated reason `3/2` is a barrier: every potential proof to date
  is locally greedy, and below `3/2` one needs either a non-greedy strategy or a
  better burnt-pancake bound.
- Cohen and Blum, Discrete Applied Mathematics 61 (1995) 105-120:
  `3n/2 <= g(n) <= 2n - 2` for burnt pancakes, upper bound for `n >= 10`; the
  algorithm is a 2-approximation; they conjectured `-I_n` is hardest.
- Cibulka, Theoretical Computer Science 412 (2011) 822-834: `g(16) = 26`, so
  `g(n) <= 2n - 6` for `n >= 16`; disproved the Cohen-Blum conjecture
  (`J_15`, `Y_15` need 25 flips, `-I_15` needs 24); `g(-I_n) >= 3n/2 + 1`;
  average case `7n/4` flips are necessary on average for burnt stacks.
- Heydari and Sudborough 1997 plus the fortuitous-sequence paper
  (arXiv:1601.06278, v2 2025): `g(-I_n) = 3n/2 + 1` (ceiling) for all
  `n >= 23`; arXiv:2601.09447 (2026) gives `floor((3n+3)/2)` for `n = 1 mod 4`.
- Consequence for this route: by Hunter's isomorphism the all-blocks phase *is*
  burnt-pancake sorting, so its worst case lies between `3B/2 - O(1)` and `2B`
  (Theorem 2.1 of `record-proof.md`, tight for that algorithm). Any general
  burnt bound `(2 - eps) m` transfers immediately to `(3 - eps) n/2` once
  Phase 1 is settled; that is the only other door below `3/2`, and nobody has
  opened it since 1995.

## 10. Dead ends from this session, with the exact failure point

1. **`Psi = 2B + [top block stuck]`** for the all-blocks phase. One-flip joins
   pay (`-2 + Delta tau <= -1`). A bad join pays iff, using the landing family,
   some block between `J` and `Y`, or the merged block, is non-stuck; it fails
   exactly when every block between them is stuck and `Y`'s far exterior is a
   bottom end. The two-flip join (flip `J`, then join at its bottom end) pays
   iff the block directly above the target, arriving reversed, is non-stuck,
   which the controller cannot influence. Theorem 2.1 avoids both by choosing
   the target by *label* (largest positive atom) rather than by what is on top.
2. **`Psi = 2B + #stuck` (global count).** Not flip-robust: one prefix flip
   toggles the end statuses of every block in the prefix and hence the
   stuckness of all their value-neighbours; the change can be `Theta(B)`.
   General rule: only terms about the top block and about stack-adjacent pairs
   of units change by `O(1)` per flip.
3. **Greedy on the word `(++--)^m`** (bad join when stuck, else the cheapest
   join). The `2m` stuck blocks are consumed one per bad join and none are
   created; the word becomes `(+-)^m`, in which every block has a one-flip join
   in exactly one orientation; an adversarial stack order then makes greedy pay
   2 for most remaining joins: up to `10m - 2` against the budget `8m - 2`.
   Label-driven choice (Theorem 2.1) does not have this problem.
4. **Suffix simulation.** A suffix reversal costs three prefix flips (flip all,
   flip the complement, flip all), so Hunter's Case 4 done this way costs 4 for a
   drop of 2, worse than the three-flip bad join.
5. **The two claims corrected by PR 72** (sections 3 and 4 above): stuck blocks
   also arise from good joins; attached values pay `+1` or `0` only if handled
   by the three-case rule in the earlier pairing argument, and a naive two-flip
   escape can lose one.

## 11. Bottom-engine facts (for completeness; the engine is for ladders only)

With the engine `W` at the bottom and `[A][X][C][W]` above it, absorbing `X`
is "flip through the bottom of `X`, then flip everything above `W`", giving
`[rev C][A][X][W]`: 2 flips if `X`'s bottom end is the neighbour of `W`'s top
end, 3 if its top end is (insert "flip `|X|`" in between). Exactly the blocks
between `X` and `W` are toggled; blocks above `X` keep orientation and order.
The adversary controls which parities arrive, and the engine has no direction
choice. In a singleton sea the engine alternates `+1` (partner join) and `-2`
(non-partner singleton, 2 flips for no drop): `-1` per pair, `-n/2` in total.
Absorbing an unformed pair costs 4 in every variant tried (bring one letter and
place it, then the other; or form the pair at the top and then place it),
against a budget of 3. So the engine is correct only where every move is a
partner join, which is the uncovered ladder of the earlier notebook.

## 12. Small open items worth one sitting each

- Exhibit an attachment-free blocked-top gadget in a singleton sea, or prove
  that every forced blocked top passes through an attached state (which the
  three-case escape rule then exploits). The two-pair gadget of section 4 is
  not attachment-free; a three-pair one must be planned around the C1
  reversals.
- Decide whether the good-join-to-stuck-block charge (PR 72, Proposition 3.1)
  is injective and survives later merges. If yes, stuck blocks created by joins
  are prepaid and only realisation-created ones remain.
- The Phase-1 analogue of "the largest positive atom": a label-driven rule for
  which free pair to realise next, independent of what is on top.
