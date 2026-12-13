# Two-pair handoff and the mixed-strip theorem

2026-08-19. Pure mathematics.
No new general upper bound is claimed in this note.

## Verdict first

The guarded-continuation program has a concrete local atom which was missing
from the earlier abstract formulation.

Suppose the top of the stack is a block `A`. At the end of `A` opposite the
Hunter Case-4 obstruction, let the next target neighbour be a free pancake
`q`, with free partner `q'`. Suppose a second free partner pair `x,y` occurs in
the interleaved order

```text
A  Z  x  q  y  q'  R,
```

where `Z` is an arbitrary sequence of whole maximal runs and the bottom end of
`A` is target-adjacent to `q`. Then four prefix reversals form both free pairs,
attach `q,q'` to `A`, and leave the second new pair on top. The cost is exactly
the drop of Hunter's potential

```text
nu = (3/2) S + 2 B.
```

This is not merely a cheap merge. It is a **handoff**: the active top role is
transferred from `A` to the newly formed pair `x,y`. It therefore implements,
with physical cuts, the delivery-point change which the scalar guarded-density
statement had left abstract.

The maneuver suggests a stronger global target. Collapse every current Hunter
block to one signed atomic interval, and retain every free partner pair as two
unsigned singleton atoms. If there are `q` blocks and `p` free pairs, the
remaining potential above a one-block terminal is

```text
2q + 3p - 2.
```

The exact theorem which would close prefix-only `3/2` is now:

> **Mixed-strip consolidation theorem.** If `p >= 1` and one block is on top,
> every order and orientation of `q` target-interval blocks and `p` split free
> partner pairs can be consolidated, without splitting a block, in at most
> `2q + 3p - 2` prefix reversals. For `p = 0`, the required bound is
> `2q + O(1)`.

This theorem subsumes the discharge lemma. It does not count Case-3 and
free-pair-boundary events after choosing a local strategy. It asserts directly
that all block intervals and free pairs can be assembled within the total
potential budget. The two-pair handoff is its smallest nonlocal case.

The mixed-strip theorem is not proved below. The note proves the handoff
identity, proves that the mixed-strip theorem implies a prefix-only `3/2`
bound, and identifies the exact remaining combinatorial obstruction.

## 1. Notation

A bar denotes reversal of a word. Thus if

```text
A = a_1 a_2 ... a_k,
```

then

```text
bar(A) = a_k ... a_2 a_1.
```

A word such as `Z` may contain any number of whole maximal runs. A reversal is
allowed to move and reverse all of `Z`, but no cut may lie inside one of its
blocks.

For a word `W`, write `|W|` for its number of physical pancakes. The two free
partner pairs are

```text
X = x y,
Q = q q'.
```

The orientation assumptions are:

1. `x,y` are target partners;
2. `q,q'` are target partners;
3. the bottom endpoint of `A` is target-adjacent to `q`, with the orientation
   for which `A q` is one target-consecutive run.

No target relation involving `Z` is used.

## 2. The four-flip handoff lemma

### Lemma

From every stack beginning

```text
A  Z  x  q  y  q'  R
```

under the assumptions above, the four prefix lengths

```text
|A|,
|A| + |Z| + 1,
|A| + |Z| + 2,
|A| + |Z| + 3
```

produce

```text
bar(X)  bar(Z)  A Q  R.
```

Both `X` and `AQ` are blocks, every pre-existing block is unbroken, and the
new block `bar(X)` is on top.

### Proof by word algebra

Start from

```text
A Z x q y q' R.
```

The first reversal changes only the orientation of the top block:

```text
bar(A) Z x q y q' R.
```

The second reversal ends immediately after `x`:

```text
x bar(Z) A q y q' R.
```

The old bottom endpoint of `A` now meets `q`. By assumption they are target
adjacent, so `Aq` is one block.

The third reversal ends immediately after `q`:

```text
q bar(A) Z x y q' R.
```

The junction created by this reversal is `x|y`, so the second free pair has
become the block `X=xy`. The already formed run `Aq` is merely reversed and is
not split.

The fourth reversal ends immediately after `y`, equivalently after the new
block `X`:

```text
bar(X) bar(Z) A q q' R.
```

The new junction is `q|q'`, so `Q=qq'` is formed and extends `A`. This is the
claimed final word.

All four cuts occur at the displayed boundaries. The only new junctions used
are `A|q`, `x|y`, and `q|q'`; all other material is transported as a whole.
QED.

## 3. Exact potential accounting

Before the maneuver, `x,y,q,q'` are four singleton classes. `A` is one block;
`Z` contributes the same classes before and after. At the end:

- the four singletons have disappeared;
- `X` is one new block;
- `Q` has extended `A`, so the block containing `A` remains one block.

Hence

```text
Delta S = -4,
Delta B = +1.
```

The potential drop is

```text
(3/2)*4 - 2 = 4,
```

exactly the four physical reversals. The maneuver has no hidden credit and no
branch averaging.

The identity is stable under arbitrary lengths of `A`, arbitrary whole-run
content in `Z`, and arbitrary suffix `R`. It is therefore n-uniform once the
four displayed boundaries and the three target relations are certified.

## 4. Why this is a Case-4 bypass

Hunter's local rule fixes the target neighbour of the top endpoint. In the
hard case, that neighbour is the far end of another block, and a prefix-only
implementation pays an extra reversal.

The handoff uses the other endpoint of the top block. One reversal turns that
endpoint into the delivery endpoint. The next three reversals do two jobs:

1. they attach the free continuation pair to the old block;
2. they leave a different newly formed pair on top.

Thus the strategy does not pay to restore the old active block. It changes
which block is active. This is the first explicit physical realization of the
"player owns the delivery point" idea in the repository.

The maneuver applies precisely when the two free pairs interleave in stack
order. In chord language, the continuation pair `Q` crosses the handoff pair
`X`. A proof that crossing handoffs occur with sufficient density would already
weaken the discharge requirement. The mixed-strip theorem below asks for the
stronger global statement and avoids committing to one local event census.

## 5. The mixed-strip model

Contract every Hunter block to one signed atom carrying its target interval and
orientation. For every free partner pair, retain its two individual unsigned
atoms. These atoms partition the target cycle into:

```text
q signed interval atoms,
p split partner-pair units.
```

A legal strip reversal reverses a prefix of atoms and toggles the orientation
of every signed interval in that prefix. It may never cut a signed interval.
When two target-consecutive atoms meet with compatible orientation they may be
contracted.

The desired terminal is one target-cycle Hamiltonian path. Its cyclic rotation
and global reversal are irrelevant, exactly as in Hunter's terminal reduction.

### Conjectured sharp bound

With one block on top and `p >= 1`, define

```text
M(q,p) = 2q + 3p - 2.
```

The mixed-strip theorem asserts that every such strip has distance at most
`M(q,p)` from a one-block terminal.

The coefficients are forced by the physical tasks:

- a pre-existing signed block carries two units;
- a split free pair carries three units;
- the terminal block retains two units.

For `p=0`, the known signed-strip obstruction permits a constant extra unit;
`2q+O(1)` is sufficient for the asymptotic theorem.

The handoff lemma is the smallest mixed move with one old block and two free
pairs. It spends

```text
4 = [2 + 3 + 3 - 2] - 2,
```

locally because it does not finish the whole strip: it exact-pays the removal
of two free pairs while preserving the number of active block components up to
one new handoff block.

## 6. Conditional prefix-only 3/2 theorem

### Theorem

Assume the mixed-strip consolidation theorem and an all-block bound

```text
D(q,0) <= 2q + C_0
```

for an absolute constant `C_0`. Then ordinary prefix-only pancake sorting
satisfies

```text
f(n) <= (3/2)n + O(1).
```

### Proof

Take an even stack and its Hunter decomposition. Let

```text
S = 2p,
B = q.
```

The free classes occur in partner pairs, so `p` is integral.

If a block is already on top and `p >= 1`, apply the mixed-strip theorem. The
number of reversals needed to reach one cyclic block is at most

```text
2q + 3p - 2
  = 2B + (3/2)S - 2
  = nu(initial) - 2.
```

If the top pancake is free, Hunter Case 1 uses one reversal to form its partner
pair as a new block. The new counts are

```text
(q',p') = (q+1,p-1).
```

When `p' >= 1`, the total cost is at most

```text
1 + [2(q+1) + 3(p-1) - 2]
  = 2q + 3p - 2.
```

When `p'=0`, invoke the all-block bound instead. This changes only the additive
constant.

Finally, if `p=0` initially, invoke the all-block bound directly. In every
case,

```text
flips to one cyclic block <= (3/2)S + 2B + O(1).
```

Since every block contains at least two pancakes,

```text
S + 2B <= n,
```

and therefore

```text
(3/2)S + 2B <= (3/2)n.
```

A one-cycle block is converted to the identity by the standard constant number
of final prefix reversals. Odd `n` is handled by the standard one-element
lifting. QED.

This deduction is exact. The only unproved asymptotic input is the mixed-strip
consolidation theorem, plus the already isolated all-block constant-overhead
bound.

## 7. Relation to the earlier discharge lemma

The event-count discharge asks for two units of Case-3 surplus per worst
free-pair boundary. That formulation depends on one particular greedy stream.
The mixed-strip theorem is strategy-first instead:

```text
all remaining block intervals and free pairs
        -> one target chain
within their total nu budget.
```

Any proof of the mixed-strip theorem automatically supplies a valid global
charging scheme by assigning each reversal to the two-unit block or three-unit
free-pair budget consumed by the complete construction. No injection between
preselected local event types is then required.

Conversely, the two worst free-pair-boundary witnesses show why a proof cannot
simply concatenate one-boundary macros. The missing saving is genuinely
cross-boundary. The handoff lemma exhibits the first exact cross-boundary
saving.

## 8. Hostile-referee limits

The following statements are not proved here.

1. **Interleaving is not universal.** A continuation pair need not cross another
   free pair. Nested and separated pair layouts require additional macros.
2. **One handoff is not density.** Repeating the four-flip identity requires
   the new top pair to expose a useful target continuation in the next state.
3. **Arbitrary mixed strips remain open.** Small examples and the exact
   no-splitting finite checks motivate `2q+3p-2`; they do not establish it for
   unbounded `q,p`.
4. **Contractions must be tracked.** A symbolic strip proof must show every
   displayed target adjacency is compatible after all preceding reversals.
5. **The top-block hypothesis is load-bearing.** Starting from an arbitrary top
   atom may cost an extra constant. The conditional theorem handles a free top
   separately, but no linear number of re-anchoring costs may be hidden.

A referee should reject any claim of `3/2` until the mixed-strip theorem has an
explicit inductive construction or a finite family of parameterized macros
covering every signed order and pair nesting pattern.

## 9. Next mathematical attack

The right induction parameter is not the number of local bad joins. It is the
number of split free-pair units in the entire strip.

The first target is the two-boundary statement:

> A target interval consisting of arbitrary signed blocks and bounded on both
> target sides by split free pairs can be absorbed within the sum of its block
> and pair budgets, with one boundary pair handing the top role to the other.

Every target-cycle strip with at least two free pairs decomposes into block
intervals between consecutive free-pair units. A two-boundary lemma with a
stable exit interface is therefore the natural inductive cell. The one-free-
pair case may carry a constant exceptional debt and is harmless
asymptotically.

The proof search should now generate and kill word identities for the three
relative stack patterns of the two boundary pairs:

```text
crossing,
nested,
separated.
```

The crossing cell is the four-flip handoff proved above. A complete nested and
separated pair of identities, composable through arbitrary block intervals,
would prove the mixed-strip theorem and therefore the prefix-only `3/2` bound.
