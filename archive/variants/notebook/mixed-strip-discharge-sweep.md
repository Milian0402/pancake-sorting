# Mixed-strip discharge sweep: the compensation lemma

Branch `agent/mixed-strip-discharge`, 2026-08-20. Pure mathematics, with only
tiny finite hand-check scripts. No new pancake bound is claimed in this note.

## Verdict first

The mixed-strip route does not reduce to either of the two simpler statements I
first hoped for.

1. A two-free-pair cell cannot be priced independently of arbitrary spectator
   material. A tiny exact seven-object check gives a cell needing seven flips
   against the proposed local budget six.
2. One cannot always form all `p` free partner pairs in `p+1` flips before
   sorting the blocks. Already at `(q,p)=(3,2)`, the stack-order word

   ```text
   B0  a  B1  a'  b  B2  b'
   ```

   needs four, not three, prefix reversals merely to make `aa'` and `bb'`
   simultaneously adjacent when the three `B` objects are indivisible.

The second failure contains the useful structure. One shortest pairing sequence
is

```text
2, 3, 4, 5,
```

and its final block word is

```text
-B2  -B1  +B0  P_a  P_b.
```

Thus the extra pairing flip has not vanished: it has manufactured the correct
block-block adjacency `B2|B1`, reducing the later all-block work by at least the
same amount. The right statement is therefore not a bound on the pairing phase
alone. It is a conservation law between pairing overrun and the state handed to
the all-block finisher.

The complete `3/2` route now reduces to the following statement.

> **Pairing-overrun compensation lemma.** There is a prefix-only, never-split
> strategy which forms all free partner pairs and, if `w` is the number of
> nonmerging reversals used during that phase while `g` is the number of
> permanent non-pair target joins created during it, satisfies
>
> ```text
> w <= g + O(1).
> ```

This is equivalent in strength to the mixed-strip theorem but is substantially
more concrete. Every unit of excess setup must be visible as an actual target
join in the state delivered to the already proved all-block phase.

My present odds are about 35% that the lemma is true as stated, 55% that it is
true after one finite top-orientation mode is added, and below 10% that the
original event-density injection is the cleanest proof.

## 1. Exact ledger

Start with

```text
q = number of existing blocks,
p = number of split free partner pairs.
```

During a pair-forming phase, classify the permanent target joins as follows.

- Exactly `p` joins are the internal partner joins.
- Let `a` be the number of joins attaching a newly formed pair to an existing
  block.
- Let `m` be the number of other permanent block-block target joins.
- Let `w` be the number of reversals which create no permanent target join.

The phase therefore uses

```text
F_pair = p + a + m + w
```

reversals. Afterward every free pair is a block. The number of blocks handed to
the all-block finisher is

```text
q' = q + p - a - m.
```

Using the standing all-block theorem in the form

```text
F_block <= 2q' + O(1),
```

the total is

```text
F_total
 <= p + a + m + w + 2(q+p-a-m) + O(1)
  = 2q + 3p + [w-a-m] + O(1).
```

Hence `w <= a+m+O(1)` gives

```text
F_total <= 2q + 3p + O(1)
         = 2B + (3/2)S + O(1).
```

Since `S+2B<=n`, this proves

```text
f(n) <= (3/2)n + O(1).
```

There is no hidden potential argument in this reduction. `a+m` counts physical
adjacencies which remain present when the pair phase ends.

## 2. Why the earlier reductions fail

### 2.1 A spectator-independent two-boundary cell is false

The attractive local statement was:

> A target interval consisting of one existing block between two split boundary
> pairs always collapses within six reversals, independently of spectator
> placement.

In the atomic signed-strip model, add two unsigned spectators. Exact backward
search over the `7!` arrangements gives distance seven from

```text
A-  s  R1  L0  s  R0  L1
```

to the cell goal. The proposed six-flip local budget therefore cannot ignore
what the surrounding material is. This does not refute the global mixed-strip
theorem, because real spectators carry their own pair or block budget. It kills
only the attempted proof by independently priced cells.

### 2.2 Pair-first in `p+1` flips is false

For the word

```text
B0  a  B1  a'  b  B2  b',
```

an exact pairing-only search finds no sequence of length three and the sequence

```text
2, 3, 4, 5
```

works. The important output is not just the lower bound. Replaying the four
reversals leaves

```text
-B2  -B1  +B0  P_a  P_b,
```

so the overrun creates a permanent target join among the old blocks. Charging
that overrun to the later all-block cost is exact.

The counterexample therefore kills

```text
pairing cost <= p+1
```

but supports

```text
pairing overrun <= permanent non-pair joins + O(1).
```

## 3. Local atoms in the compensation ledger

Write

```text
D = w - a - m.
```

The target is `D=O(1)` over the entire pair-forming phase.

### Free top

If a free pancake is on top, one reversal lands it next to its partner. This is
one partner join and no waste:

```text
Delta D = 0.
```

### Hunter Case 2

The three-reversal maneuver forms one partner pair and attaches it to the active
block. It has two permanent joins and one nonmerging reversal:

```text
p-join = 1,
a = 1,
w = 1,
Delta D = 0.
```

### Four-flip crossing handoff

The established handoff forms two partner pairs and attaches one to the active
block. It has three permanent joins in four reversals:

```text
p-joins = 2,
a = 1,
w = 1,
Delta D = 0.
```

This is why the handoff is the correct nonlocal atom. It changes the top block
without increasing the compensation debt.

### Good block join

A one-reversal block-block join has

```text
m = 1,
w = 0,
Delta D = -1.
```

It creates one unit of surplus.

### Batched bad chain

A chain of `r` bad joins costs `2r+1`. It creates `r` permanent non-pair joins
and uses `r+1` nonmerging reversals, so

```text
Delta D = +1.
```

The batching theorem is exactly the assertion that the debt is one per maximal
chain, not one per join.

Consequently the entire proof obligation is now combinatorial:

> Schedule the pair phase so that all but `O(1)` maximal bad chains either end in
> a good join or enter a zero-debt handoff.

That is the discharge lemma with the quantities made physical.

## 4. The surviving structural dichotomy

Ignore blocks temporarily and draw each free partner pair as a chord over the
stack order of the free endpoints.

- A crossing chord pair is the natural entry to the four-flip handoff.
- If no crossing exists, the matching is noncrossing and has an innermost pair.
  Between the endpoints of that pair lie only whole blocks.

For an innermost pair, a two-reversal word identity forms the pair without
splitting those blocks:

```text
A P x Z x' R
 -> x bar(P) bar(A) Z x' R
 -> bar(Z) A P x x' R.
```

This operation alone has one unit of compensation debt. Its useful feature is
that, when `Z` is nonempty, it exposes a block from `Z` on top. The next move is
therefore forced into the block chase, where a good join or a crossing handoff
can repay the unit. Repeating the innermost-pair identity without tracking that
exposed block would be the same unsound independent-cell argument killed above.

The likely proof is an induction on the chord matching with a one-bit debt mode:

```text
mode 0: no outstanding innermost-pair setup,
mode 1: one exposed block owes one productive join before another setup.
```

Crossing handoffs preserve mode 0. An innermost-pair extraction changes mode 0
to mode 1. A good join clears mode 1. The only remaining case is a mode-1 block
whose two target chases both terminate at noncrossing free-pair boundaries.
That is now the single local configuration requiring a new word identity.

## 5. Precise remaining lemma

A complete proof follows from the next statement.

### One-debt noncrossing lemma

Consider a mixed strip with a block on top and a noncrossing matching of the
remaining free endpoints. Mark at most one exposed top block as owing one unit.
There is a never-split sequence which does one of the following:

1. creates a permanent non-pair target join and clears the mark;
2. executes a zero-debt two-pair handoff and strictly reduces the number of free
   pairs;
3. forms an innermost pair, strictly reduces the number of free pairs, and sets
   the mark when none was present;
4. reaches the all-block phase with at most one mark remaining.

No transition may set a second mark. If this lemma holds, `D<=1` throughout,
so the pairing-overrun compensation lemma follows with constant one.

The unresolved branch is exactly transition 3 attempted while the mark is
already set. Every broader density statement and every raw matching potential
has been removed from the target.

## 6. Hostile-referee tests

Any proposed proof must answer all of these.

1. **Generic spectators cannot be discarded.** The seven-flip cell witness
   shows that deletion can manufacture a false local saving.
2. **A formed pair is not automatically progress enough.** A two-flip
   innermost extraction creates one pair but also one unit of debt.
3. **The exposed block must be tracked by occurrence and orientation.** A scalar
   promise that some block is available is insufficient after a prefix
   reversal.
4. **Crossing is a word-order condition.** Target adjacency of the two pairs
   does not imply the four-flip handoff pattern in stack order.
5. **At most one debt mark is essential.** Allowing one mark per nested pair
   merely hides linear debt in the controller state.
6. **All joins used for compensation must survive.** A later reversal may move
   and reverse a joined block, but may not split it.

## 7. Current conclusion

This sweep does not prove `3/2`. It removes two false shortcuts and gives a
single, auditable remaining statement:

```text
pairing wastes - permanent non-pair joins <= O(1).
```

The next mathematical task is not another census. It is to derive or refute the
mode-1/noncrossing word identity described above. A proof closes the world-record
route. A repeatable counterfamily with two simultaneous debt marks kills this
form of the route.