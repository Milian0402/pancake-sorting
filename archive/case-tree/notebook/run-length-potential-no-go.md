# Additive run-length potentials do not break the P1/P2 wall

2026-08-18. Pure mathematics. No solver run and no
new upper bound are claimed.

## Verdict first

A tempting escape from `18/11` is to stop assigning every nonsingleton run the
same potential. Repeated P2 consolidation makes blocks longer, so perhaps a
potential depending on run length could make later consolidations earn surplus
and break the apparent P2 self-loop.

For the natural additive class, that idea fails for a clean reason.

Let `w(l)` be the potential assigned to a maximal cyclic run of length `l`, and
let the total potential be

```text
Phi = sum over runs R of w(|R|).
```

Normalize one physical flip to cost one and write `a = w(1)`. Assume `w` is
bounded below, as required for telescoping to give an `a*n + O(1)` upper bound.
Suppose the controller must cover the following two concrete, never-break
families:

1. a P1 realization which combines five singleton runs into one length-5 run
   in six flips;
2. for arbitrarily large `L` in the recurrence `L -> 3L+1`, a P2 realization
   which combines one singleton and three length-`L` runs into one
   length-`3L+1` run in six flips.

Then necessarily

```text
a >= 18/11.
```

At equality, the fixed point is exactly the published block weight
`w(L)=24/11`. Thus the linear P1/P2 pin is not merely an artifact of treating
all blocks alike. It is the fixed-point obstruction of repeated ternary P2
consolidation.

This theorem does not rule out length-aware algorithms. It rules out using an
additive run-length potential to certify the unchanged P1/P2 recurrence below
the record. A successful length-aware route must prevent the self-similar P2
family, change its physical cost, or use nonadditive positional interactions.

## 1. Why run length looked promising

The current potential distinguishes only singleton and nonsingleton runs:

```text
Phi = A*S + B*Bcount.
```

A block of length 2 and a block of length 200 both receive weight `B`. The
archive-derived succession graph consequently allows P2 to self-succeed
without remembering that its output block is larger than its inputs.

An additive length potential replaces the two weights by a function

```text
w : positive integers -> real numbers,
w(1) = a.
```

A never-break merge of lengths `p` and `q` has exact potential drop

```text
d(p,q) = w(p) + w(q) - w(p+q).
```

Prefix reversals which do not split runs preserve every run length, so there is
no hidden soundness issue. Concave choices such as `sqrt(l)` appear attractive:
large block-block merges can have much larger drop than small ones while the
initial envelope remains linear in `n`.

The obstruction below shows why this cannot rescue the existing critical
recurrence.

## 2. The two required inequalities

### P1 inequality

On the pure five-singleton realization, six flips transform

```text
1 + 1 + 1 + 1 + 1  ->  5.
```

The potential drop must pay six flips:

```text
5a - w(5) >= 6.
```

Equivalently,

```text
w(5) <= 5a - 6.                         (P1)
```

### P2 inequality

On a pure ternary P2 realization, six flips transform

```text
1 + L + L + L  ->  3L + 1.
```

Therefore

```text
a + 3w(L) - w(3L+1) >= 6,
```

or

```text
w(3L+1) <= 3w(L) + a - 6.               (P2-L)
```

The equal-length specialization is deliberately adversarial. A universal
symbolic macro whose three block interiors are elastic must cover it. If the
actual option compiler proves that some P2 precondition forbids this
instantiation, that is an escape from the theorem and must be checked rather
than assumed.

## 3. Fixed-point proof of the barrier

Define

```text
q = (6-a)/2.
```

This is the fixed point of the P2 affine map because

```text
3q + a - 6 = q.
```

Let

```text
L_0 = 5,
L_{k+1} = 3L_k + 1.
```

Repeated application of `(P2-L)` gives

```text
w(L_{k+1}) - q <= 3 [w(L_k) - q].       (1)
```

If `w(5) < q`, then iteration yields

```text
w(L_k) - q <= 3^k [w(5)-q] -> -infinity.
```

This contradicts the assumption that `w` is bounded below. Hence

```text
w(5) >= q = (6-a)/2.                    (2)
```

Combine `(2)` with the P1 upper bound:

```text
(6-a)/2 <= 5a - 6.
```

Multiplying by two and rearranging,

```text
6 - a <= 10a - 12,
18 <= 11a,
a >= 18/11.
```

QED.

### Equality case

At `a=18/11`,

```text
q = (6-18/11)/2 = 24/11.
```

P1 forces `w(5)<=24/11`, boundedness under P2 forces
`w(5)>=24/11`, and equality is obtained by the constant block potential

```text
w(1) = 18/11,
w(L) = 24/11 for every L >= 2.
```

This is exactly the published two-weight potential after normalizing flip cost
to one. The familiar algebra

```text
5a - b >= 6,
a + 2b >= 6
```

is the constant-function projection of the same fixed-point argument.

## 4. Why bounded-below is the right hypothesis

For an upper-bound proof, telescoping gives a term of the form

```text
Phi(start) - Phi(final).
```

The initial all-singleton potential is `a*n`. To conclude

```text
flips <= a*n + O(1),
```

`Phi(final)=w(n)` must be bounded below by an `n`-independent constant. Allowing
`w(L_k)` to run to `-infinity` along the P2 recurrence creates an unbounded
positive terminal correction and destroys the claimed coefficient.

Nonnegativity of `w` is stronger than necessary. The proof needs only a uniform
lower bound, so shifting the entire potential by a constant or allowing a small
negative terminal weight does not evade it.

## 5. Archive-instantiation obligation

The theorem is exact once the two concrete families exist. The audit already
establishes the relevant count vectors and elastic block semantics, but the
following should be machine-extracted before citing this as a theorem about the
specific 2009 options rather than about their natural pure realizations:

1. one P1 leaf whose affected component is exactly five singleton runs merged
   into one run;
2. one working-set-4 P2 leaf whose affected component is one singleton and
   three blocks merged into one;
3. a strong-matching witness showing its three anonymous block interiors may be
   assigned equal arbitrary length `L` and the exit length is `3L+1`;
4. closure of that exit under the same P2 entry shape for the recursively
   defined lengths `L_k`.

`data/champion_analysis.md` reports P1 working sets of 7-8 objects and P2
working sets down to 4, so the pure P2 family is strongly suggested. It is not
silently promoted to a verified archive fact here. The option verifier, not a
hand reading, should discharge these four items.

If item 4 fails, the failure itself is valuable: it identifies concrete length
or attachment information that destroys the apparent P2 self-loop and may be
exactly the missing record-breaking state.

## 6. Hostile attempts to evade the theorem

### 6.1 Make `w` concave

Concavity helps individual large merges but does not alter the recurrence.
Once P1 pushes `w(5)` below the P2 fixed point, three-way consolidation
amplifies that deficit by a factor of three at every scale. Square-root,
logarithmic, and piecewise-concave choices all become unbounded below on the
`L_k` sequence if they satisfy both six-flip inequalities below `18/11`.

### 6.2 Add a linear length term

Writing

```text
w(L) = lambda*L + v(L)
```

does not help. Total length is conserved by every merge, so the linear term
cancels from every transition inequality. It only changes the common initial
and final baseline. The obstruction applies to `v` unchanged.

### 6.3 Use finitely many length buckets

A finite bucket potential is still an additive `w(L)`. The recurrence visits
infinitely many lengths. Either some bucket recurs, reproducing a constant
P2-style fixed point, or the bucket weights descend without a uniform lower
bound. Finitely many thresholds do not evade the proof.

### 6.4 Add bounded controller modes

A finite mode-dependent potential `w_m(L)` can in principle rotate through
modes. Taking one full recurrent mode cycle yields an affine inequality with
multiplier `3^r`, where `r` is the number of P2 consolidations in the cycle.
If the same P1 upper bound is revisited, the fixed-point obstruction returns.
A mode can help only if it prevents recurrent P2 closure, changes the macro, or
forces compensating positive-surplus actions. Merely relabeling the same
recurrence is bounded-credit bookkeeping.

### 6.5 Let the potential be nonadditive

This is a genuine escape. Terms coupling neighboring blocks, orientations,
attachments, or ancestry are not functions `sum w(length)`. They may detect
that three P2 inputs cannot all be independently “cheap.” Such terms face the
same strong-matching and hidden-void soundness obligations which killed the
concrete cocked-pair count, but they are not covered by this no-go theorem.

### 6.6 Change the algorithm

Also a genuine escape. Saving one flip on P2, routing around its equal-length
recurrence, or forcing more P1 harvests changes the inequalities and can beat
the fixed point. The global restart-harvest route in
`global-restart-harvest-reduction.md` is precisely of this form.

## 7. General affine-recurrence lemma

The proof is not special to the numbers three and five.

Suppose a seed macro forces

```text
w(L_0) <= U(a),
```

and a recurrent consolidation forces

```text
w(rL+t) <= r*w(L) - D(a)
```

for an integer `r>1`. The affine fixed point is

```text
q(a) = D(a)/(r-1).
```

If the recurrence can be iterated indefinitely and `w` is bounded below, then

```text
w(L_0) >= q(a).
```

Therefore any coefficient must satisfy

```text
U(a) >= q(a).
```

For P1/P2,

```text
r=3,
t=1,
D(a)=6-a,
U(a)=5a-6,
```

which gives `11a>=18`.

This is a useful automatic referee test for future “track block size” ideas:
identify a seed upper bound, identify an iterated arity-`r` merge, and compare
the seed with the recurrence fixed point before implementing a solver.

## 8. Surviving routes

The no-go narrows rather than closes the mathematical campaign.

1. **Prove the P2 self-recurrence false under finer attachment or ancestry.**
   The archive forgets lengths and much positional history. Failure of the
   equal-block recursive witness would be a real structural opening.
2. **Replace P2.** Any recurrent P2-class controller with five or fewer flips,
   or with an additional singleton elimination at six flips, breaks the fixed
   point immediately.
3. **Harvest more P1 before P2.** The restart ledger shows that three P1 gains
   per P2 already reach `13/8`, while six P1 gains sharing one anchor beat the
   record without using P2 in the batch.
4. **Use nonadditive interaction information.** A sound attachment-aware
   relation may distinguish three independently cheap input blocks from one
   recursively produced output block.
5. **Allow block breaking with exact debt.** The theorem assumes never-break
   macros. A split-aware controller changes both the run recurrence and the
   potential ledger, at substantial verification cost.

## 9. Current judgment

The length idea was worth attacking because it targeted the most obvious
information discarded by the published recurrence. The fixed-point theorem
kills its simplest and broadest version cleanly.

The positive residue is sharper than “lengths do not help.” Lengths can help
only if they prove that the P2 output is not an admissible P2 input of the same
kind. That converts a vague feature proposal into one concrete audit:

> instantiate a pure P2 option on equal block lengths, propagate its exact
> attachment and orientation exit, and decide whether the same option can fire
> recursively.

A clean recursive witness strengthens the barrier theorem. A failed witness
identifies the missing state bit that the macro library should retain. Either
outcome advances the record campaign.