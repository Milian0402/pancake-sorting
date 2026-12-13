# Record proof: proved reductions and the remaining obstruction

**Status.** No new upper bound is claimed here. This note proves a self-contained
prefix-only bound for the all-block phase, corrects two accounting claims in
`notebook/unit-budget-and-orientation-game.md`, and states the exact Phase-1
theorem still needed for a record.

The target remains a strategy whose extra Phase-1 debt is

```text
alpha F_0 + B_0 + O(1),     alpha < 3/11.
```

Nothing below proves such a value of `alpha`.

## 1. Setup

Values are `0,...,n-1` on the target cycle. Partners are

```text
(0,1), (2,3), ..., (n-2,n-1).
```

A run is a maximal stack interval of target-adjacent values. A value is free
when its partner is in another run. Write `F` for the number of free partner
pairs and `B` for the number of blocks, with Hunter potential

```text
nu = 3F + 2B.
```

A terminal is one cyclic target run. It is within four ordinary prefix
reversals of the identity by Hunter's cited Lemma 2.2.

A reversal used below never cuts the core of an existing block. A sequence of
whole blocks can therefore be contracted to signed atoms. Reversing a prefix
of atoms reverses their order and toggles every sign.

## 2. The all-block phase needs at most `2B` flips

This section gives the mechanism requested in Plan A without using
Cohen-Blum as a black box. Cohen-Blum's `2B-2` theorem is sharper by a constant
for sufficiently large `B`; the constant is irrelevant to the record
coefficient.

### 2.1 Signed encoding

Assume `F=0` and there are `m=B` maximal blocks. Cut the target cycle at any
boundary between two blocks and label the blocks `1,...,m` in target order.
Write `+i` when block `i` is oriented in that direction and `-i` otherwise.

For a signed word `W=(w_1,...,w_t)`, write

```text
bar(W) = (-w_t,...,-w_1).
```

A prefix reversal replaces `UV` by `bar(U)V`. The adjacent pairs

```text
(+i, +(i+1))       and       (-(i+1), -i)
```

are target-compatible bonds. Once a bond is created, its two atoms are one
larger block and may be contracted. Every later atom-level reversal lifts to
a physical prefix reversal at a block boundary.

We may also keep a correctly oriented target suffix frozen at the bottom.
The unfrozen atoms are relabelled `1,...,r` in their target order.

### 2.2 Three two-flip reductions

Let the active signed word contain `r` atoms.

**Reduction I: freeze the largest positive atom.** If `+r` occurs in

```text
A, +r, B,
```

reverse through `+r`, then reverse the entire active word:

```text
A, +r, B
 -> -r, bar(A), B
 -> bar(B), A, +r.
```

The atom `+r` is now immediately above the already frozen suffix, if one
exists, and is frozen with it. The active size falls from `r` to `r-1`.

**Reduction II: create a bond from a positive atom.** Let `+k` be the largest
positive label and suppose `k<r`. Then `k+1` is negative.

If `+k` is above `-(k+1)`, write the word as

```text
A, +k, B, -(k+1), C.
```

Reverse through `-(k+1)`, then reverse the prefix ending immediately before
`-k`:

```text
A, +k, B, -(k+1), C
 -> +(k+1), bar(B), -k, bar(A), C
 -> B, -(k+1), -k, bar(A), C.
```

If `-(k+1)` is above `+k`, write

```text
A, -(k+1), B, +k, C.
```

Reverse through `+k`, then reverse the prefix ending immediately before
`+(k+1)`:

```text
A, -(k+1), B, +k, C
 -> -k, bar(B), +(k+1), bar(A), C
 -> B, +k, +(k+1), bar(A), C.
```

In either order a bond is created in two flips. Contract it, so the active
size again falls by one.

**Reduction III: create a bond in a nonexceptional all-negative word.** Suppose
all signs are negative, but the word is not

```text
-1,-2,...,-r.
```

Then some `i` has `-(i+1)` above `-i`. Write

```text
A, -(i+1), B, -i, C.
```

Reverse through `-(i+1)`, then reverse the prefix ending immediately before
`-i`:

```text
A, -(i+1), B, -i, C
 -> +(i+1), bar(A), B, -i, C
 -> bar(B), A, -(i+1), -i, C.
```

This also creates and contracts a bond in two flips.

### 2.3 The exceptional all-negative word

The only state to which none of the three reductions applies is

```text
-rising(r) := (-1,-2,...,-r).
```

For `r>=2`, repeatedly use the pair of active-prefix flips

```text
F_r, F_(r-1).
```

After `t` pairs, induction gives

```text
(-(t+1),...,-r,1,...,t).
```

After `r` pairs the active word is `(1,...,r)`. Thus the exceptional word is
sorted in `2r` flips. For `r=1`, one reversal of that whole block changes
`-1` to `+1`.

### Theorem 2.1: all-block consolidation

Every Hunter state with `F=0` and `B=m` reaches one cyclic target run in at
most `2m` ordinary prefix reversals, without splitting an existing block.

**Proof.** Apply Reductions I, II, and III whenever possible. Each costs two
flips and lowers the number of active atoms by one. If the process reaches the
exceptional all-negative word on `r` active atoms after `m-r` reductions, its
total cost is at most

```text
2(m-r) + 2r = 2m.
```

If it reaches one active atom instead, the final orientation costs at most one
additional flip, giving `2(m-1)+1<2m`. All atom-level cuts are block-boundary
cuts, so the signed calculation lifts to the original stack. The final signed
identity, together with the frozen suffix, is one target run. QED.

### Corollary 2.2: Phase 2 has only constant debt

At `F=0`, Hunter's potential is `2B`. Theorem 2.1 spends at most `2B`, so the
all-block phase costs its full potential, up to the harmless two-unit terminal
residue. In particular, no linear Phase-2 loss has to be charged to free
pairs.

### Concrete replays

The following are signed whole-block replays. A listed cut is the number of
atoms in these unit-length examples; for physical blocks it is replaced by the
sum of their lengths.

| purpose | start | cuts | result |
| --- | --- | --- | --- |
| positive above successor | `(-1,2,-4,-3)` | `4,2` | `(-4,-3,-2,1)` |
| successor above positive | `(-1,-3,-4,2)` | `4,2` | `(-4,2,3,1)` |
| all-negative inversion | `(-2,-4,-1,-3)` | `1,2` | `(4,-2,-1,-3)` |
| freeze largest | `(-1,3,-2)` | `2,3` | `(2,-1,3)` |

The exceptional `r=4` trace is

```text
(-1,-2,-3,-4)
(-2,-3,-4,1)
(-3,-4,1,2)
(-4,1,2,3)
(1,2,3,4),
```

where each displayed transition is `F_4,F_3`. A tiny independent replay of
this identity was also run for `2<=r<=12`; no state search was performed.

**Exhaustive replay (review, 2026-09-03).** `src/check_all_block_phase.py`
implements the three reductions and the exceptional word literally on signed
pancakes, recomputing maximal runs after every flip, and runs them on every
signed stack of `m <= 7` pancakes (645,120 at `m = 7`). Every stack reaches
the identity, no flip ever cuts inside a run, and the maximum is exactly `2m`
at every `m` (attained, e.g., by `+1, -2, +3, -4, +5, -6, -7`), so the bound is
tight for this algorithm. One remark on the cyclic setting: an incidental
target adjacency between the atoms containing `n-1` and `0` is not a bond of
the signed model; the flip count is unaffected, and choosing the labelling cut
at a genuine boundary between Hunter blocks makes `m = B` at the start.

## 3. A good join can create a stuck block

The earlier notebook says that new stuck blocks arise only when free pairs are
realised. That statement is false.

### Proposition 3.1

A one-flip good join can merge two nonstuck blocks into a stuck block.

**Proof.** Take four consecutive target blocks `W,X,Y,Z`, with orientations

```text
W:+,   X:-,   Y:+,   Z:-.
```

The `X|Y` target boundary presents the top end of `X` to the top end of `Y`,
so it is a good join. The far exterior of `X` is the right end of `W`, which
is a bottom end because `W` is positive. The far exterior of `Y` is the left
end of `Z`, which is a bottom end because `Z` is negative. After `X` and `Y`
merge, both exterior values of the merged block are therefore bottom ends.
The merged block is stuck. QED.

A concrete ordinary stack, with the four blocks equal to the partner pairs, is

```text
3 2 | 4 5 | 0 1 | 7 6.
```

Flipping the first two values gives

```text
2 3 4 5 | 0 1 | 7 6.
```

The good join merges `[2,3]` and `[4,5]`. Its two exterior target values are
`1` and `6`, and each is the bottom end of its own block. Thus the new top
block is already stuck.

### Consequence

The equality `#stuck=#open` remains correct as a static identity, but it is not
a consumable-stock argument. Good joins can replenish the stuck population.
Any charging proof must track the creation event. The good join supplies one
unit of surplus, so a possible dynamic charge is from a newly created stuck
block to the exact good join that created it, but injectivity and survival
through later joins still have to be proved.

## 4. An attached value does not automatically give a profitable escape

The earlier notebook also says that outside the lone-and-pure class an attached
free value always gives a two-flip escape of drop three. The favorable
one-flip C1 statement is orientation-sensitive: it applies when the partner is
on the side of the attached run preserved by the C1 cut. The preliminary
positioning flip of an escape can reverse that side.

### Proposition 4.1: explicit counterexample

Let

```text
pi = (7,5,1,2,3,0,4,6).
```

The run `[1,2,3]` contains the block `[2,3]`, so the free value `1` is attached.
The Hunter counts are

```text
S(pi)=6,   B(pi)=1,   nu(pi)=11.
```

Escape through the pair `{0,1}` by bringing `0` up and then applying C1:

```text
(7,5,1,2,3,0,4,6)
 --F_6--> (0,3,2,1,5,7,4,6)
 --F_3--> (2,3,0,1,5,7,4,6).
```

The final counts are `S=4`, `B=2`, and `nu=10`. The two flips drop the
potential by only one, so the escape has debt one, not surplus one.

The other orientation of the same escape behaves identically:

```text
(7,5,1,2,3,0,4,6)
 --F_3--> (1,5,7,2,3,0,4,6)
 --F_5--> (3,2,7,5,1,0,4,6),
```

again ending with `S=4`, `B=2`, and `nu=10`.

No block core is cut in either replay.

### Consequence

The lone-and-pure class may still be the hardest class, but that has not been
proved by the claimed escape reduction. A record theorem for lone-and-pure
states does not by itself imply a theorem for arbitrary Hunter states.
Attached and cross-paired runs require a separate all-state reduction with
complete accounting.

## 5. What can be proved for a cross-paired run

There is nevertheless a useful exact conversion.

### Lemma 5.1: cross pair to attachment

Suppose `[x,y]` is a cross-paired run, read top to bottom, and let `y'` be the
partner of `y`. One prefix reversal bringing the whole run to the top gives a
state of the form

```text
y, x, V, y', R.
```

Reversing the prefix immediately before `y'` gives

```text
bar(V), x, y, y', R.
```

Thus the partner pair `{y,y'}` is realised and, unless an incidental merge has
already covered it, `x` is attached to the new block. Existing block cores are
not split.

**Proof.** If the original prefix above `[x,y]` is `P`, reversing through `y`
gives `y,x,bar(P),...`; every other value, including `y'`, is below the new top.
Write the material between `x` and `y'` as `V`. Reversing `y,x,V` gives
`bar(V),x,y`, immediately above `y'`. The displayed adjacencies are exactly the
old cross adjacency `x|y` and the new partner adjacency `y|y'`. QED.

For example,

```text
(5,1,2,7,3,0,4,6)
 --F_3--> (2,1,5,7,3,0,4,6)
 --F_4--> (7,5,1,2,3,0,4,6).
```

The cost is two and the potential drops from `12` to `11`. This is a one-unit
debt conversion, not a paid normalization. Proposition 4.1 shows why merely
following it by an attached escape does not close the accounting.

## 6. Exact reduction of the record target

Theorem 2.1 removes Cohen-Blum from the logical dependency of the asymptotic
argument.

### Theorem 6.1: Phase-1 criterion

Assume there is an arbitrary-state prefix-only strategy which reaches `F=0`
with `B_1` blocks after at most

```text
nu_0 - 2B_1 + alpha F_0 + B_0 + c
```

flips, where `alpha>=0` and `c` is absolute. Then

```text
f(n) <= (3+alpha)n/2 + O(1).
```

In particular, any `alpha<3/11` beats `18/11`.

**Proof.** Theorem 2.1 finishes the all-block state in at most `2B_1` flips,
and the one-run terminal costs at most four more. Hence the total is at most

```text
nu_0 + alpha F_0 + B_0 + c + 4.
```

Since every free pair and every block contains at least two values,

```text
F_0+B_0 <= n/2.
```

Also `nu_0=3F_0+2B_0`, so

```text
nu_0 + alpha F_0 + B_0
 = (3+alpha)F_0 + 3B_0
 <= (3+alpha)(F_0+B_0)
 <= (3+alpha)n/2.
```

Finally `(3+alpha)/2<18/11` is equivalent to `alpha<3/11`. QED.

This criterion is exactly the requested theorem with Phase 2 now proved
internally. It does not solve Phase 1.

## 7. What remains unproved

The record is reduced to two independent obligations.

1. **Lone-and-pure scheduling.** Give an explicit controller whose blocked-top
   debt is charged to earned good-join surplus, groups of sufficiently many
   original free pairs, or original blocks, with rate `alpha<3/11`. Static
   stuck-block counting is insufficient because Proposition 3.1 permits
   regeneration.

   *Update (2026-10-18):* `notebook/unit-game-reduction.md`, Proposition 4,
   joins a stuck top in two moves, so stuck blocks cost nothing. A loss can be
   forced only at a half-free top (bottom end on one side, free value on the
   other, no well-oriented block pair anywhere). `notebook/half-free-tops.md`
   then credits attachments in the potential, so a half-free top costs nothing
   and every forced loss is an attachment resolved in the wrong orientation;
   its section 6 states the remaining lemma.

2. **Arbitrary-state extension.** Prove that attached and cross-paired runs can
   be incorporated without a linear loss. Proposition 4.1 rules out the
   proposed blanket reduction. Any use of a block created during normalization
   must retain its provenance; it cannot be counted again as an initial-block
   credit.

   *Update (2026-10-18):* discharged by `notebook/unit-game-reduction.md`,
   Theorem 1. Treating attached and cross-paired values as free units costs
   nothing, so obligation 1, stated for every unit configuration, is the
   whole remaining problem.

The known crossing two-pair handoff and the two six-flip relay identities remain
valid local macros. What is missing is arbitrary-size coverage, especially for
nested and separated pair layouts and for the orientation-sensitive attachment
interface.

No value of `alpha` is obtained here. No statement below the published
`18n/11+O(1)` bound should be inferred.

## 8. Claim and replay ledger

**Proved here**

- the explicit all-block strategy and its `2B` bound;
- the good-join creation of a stuck block;
- the attached-escape counterexample;
- the cross-pair-to-attachment identity;
- the Phase-1 reduction theorem.

**Imported**

- Hunter's paired cyclic definitions and terminal lemma;
- the exact local C1-C4 word identities already proved in
  `notebook/unit-budget-and-orientation-game.md`;
- the crossing handoff and six-flip relay identities in the existing notebooks.

**Still conjectural**

- any global charging scheme with `alpha<3/11`;
- the claim that lone-and-pure states dominate arbitrary states;
- a composable mixed-strip theorem.

The only computation used for this note was a tiny replay of the displayed
signed exceptional word for `2<=r<=12`. It checked a derived identity and did
not enumerate permutations or game states.
