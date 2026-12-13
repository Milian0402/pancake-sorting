# The persistent-block recurrence barrier

2026-08-18. Pure mathematics and design. No solver
run and no new bound are claimed.

## Verdict first

The decisive question behind length-aware reweighting is simpler than the
ternary equal-block experiment in `run-length-potential-no-go.md`.

Suppose a concrete controller can repeat the binding `2P1+P2` behavior around
one persistent block:

```text
one block of length L + 11 singleton runs
    -> one block of length L+11
```

in 18 flips, returning to the same finite entry mode and leaving spectators in
an equivalent interface. If this family exists for unbounded `L`, then no
bounded-below additive run-length potential, no finite mode refinement, and no
mere reweighting of that controller can prove a coefficient below `18/11`.

The proof is one telescoping line. More generally, a repeatable stock-block
macro which absorbs `k` singletons in `f` flips pins the singleton coefficient
at `f/k`.

Therefore the highest-value mathematical audit of the 2009 macro library is:

> Does an actual, strong-matching `2P1+P2` stock-block recurrence exist for
> arbitrarily long persistent blocks, or is its apparent self-loop created by
> anonymized gaps and forgotten attachment/orientation information?

A positive answer strengthens the barrier and says the physical controller
must change. A negative answer identifies exactly the state information that
can break the record. The archive-level succession over-approximation does not
decide it.

## 1. General stock-block theorem

Let `w_m(l)` be the potential assigned to a distinguished run of length `l` in
one of finitely many controller modes `m`. Let a singleton carry potential
`a`. Assume every `w_m` is bounded below by one common constant. Other
spectator contributions may be present, provided a recurrent macro returns
them to an equivalent state so they telescope.

Suppose there is an infinite sequence of admissible controller instances
indexed by `i`, where instance `i`:

- starts in mode `m_i` with a distinguished block of length `L_i`;
- consumes exactly `k` singleton runs;
- uses at most `f` physical flips;
- ends in mode `m_{i+1}` with a distinguished block of length
  `L_{i+1}=L_i+k`;
- restores every other unbounded resource to an equivalent recurrent
  interface.

For the macro to pay its flips, its transition inequality must include

```text
k*a + w_{m_i}(L_i) - w_{m_{i+1}}(L_i+k) >= f.      (1)
```

Sum `(1)` for `i=0,...,r-1`:

```text
r*k*a + w_{m_0}(L_0) - w_{m_r}(L_0+r*k) >= r*f.   (2)
```

The final potential is bounded below, while the initial term is fixed.
Divide by `r` and let `r` grow:

```text
k*a >= f,
a >= f/k.
```

QED.

The theorem does not require `w` to be concave, monotone, computable, or even
the same function in every finite mode. It uses only bounded-below telescoping
and genuine recurrence.

### Critical specialization

For the published binding composite,

```text
k = 11,
f = 18.
```

A persistent-block recurrence therefore forces

```text
a >= 18/11.
```

At `13/8`, each recurrence would create a deficit

```text
18 - 11*(13/8) = 1/8
```

in normalized flip units. A length potential could pay finitely many such
cycles by decreasing with block length, but not linearly many without becoming
unbounded below. This is the infinite-state form of the one-unit `13/8`
deficit found in the finite P1/P2 algebra.

## 2. Why this is stronger than an additive-length calculation

The theorem survives several apparent escapes.

### Arbitrary length function

The stock potential need not be constant on blocks. It may oscillate, use
length buckets, logarithms, square roots, or a table learned from exact data.
Only the endpoints of the repeated controller matter. If every cycle grows the
same persistent block by `k`, all intermediate length terms telescope.

### Finite controller memory

A finite mode can rotate through orientation, parity, or phase labels. Summing
through the actual mode sequence still leaves only the first and last terms.
If modes recur, the usual cycle proof is immediate; even without choosing a
period, a common lower bound suffices in `(2)`.

### Complicated internal macros

The controller may branch, use P1 and P2 options in different orders, or carry
large internal debt. If every adversarial branch returns to the stock interface
with the stated `k` and `f`, the macro-substitution lemma contracts it and the
same inequality follows. Internal credits cannot manufacture average energy.

### Extra bounded features

Any bounded attachment flag, cocked bit, or phase credit is absorbed into the
finite mode and disappears after division by `r`. To evade the theorem, the
feature must either prevent recurrence or represent an unbounded resource whose
terminal contribution remains bounded below. Merely increasing a counter every
cycle makes the final correction unbounded and cannot prove the claimed
coefficient.

### Nonadditive spectator potential

A nonadditive term can help only if the spectators or their relations change
nontrivially across cycles. If the macro restores them up to canonical
isomorphism, that term telescopes too. The theorem is therefore about a
recurrent interface, not specifically about `sum w(length)`.

## 3. What must be verified for the 2009 controller

The archive-derived succession graph admits P1 and P2 self-loops, but that graph
is an intentionally broad over-approximation: 86 percent of leaf finals are
gap-topped and almost all recurrent positional information is lost. It does not
prove a persistent concrete family.

A valid recurrence witness needs all of the following.

1. **Concrete option composition.** Choose specific P1/P1/P2 option DAGs and
   compose them with every internal adversarial branch retained.
2. **One distinguished stock block.** Identify an input block occurrence whose
   two outer endpoints and orientation survive as the outer endpoints of the
   output block.
3. **Affine length update.** Prove that assigning the stock block length `L`
   makes the output stock length exactly `L+11`; all other affected lengths are
   bounded constants or return to their original roles.
4. **Entry-shape recurrence.** After canonical renaming, attachment
   classification, and top-anchor restoration, the output entails the same
   option entry pattern for every sufficiently large `L`.
5. **Adversarial closure.** Every hidden-gap, coincidence, and unexpected-merge
   branch either stays in the recurrent family at no better cost or exits with
   enough verified surplus. One favorable symbolic path is insufficient.
6. **No hidden split.** Every physical cut is a maximal-run boundary for every
   matching realization.
7. **Finite logical rank.** Locate, observe, anonymize, pack, and unpack actions
   terminate independently of flip accounting.

If all seven pass, the unchanged stock controller is genuinely pinned at
`18/11`, regardless of block-length reweighting.

## 4. Three possible outcomes of the recurrence audit

### Outcome A: exact recurrence closes

Then the 2009 P1/P2 controller has a real mean-cost cycle, not merely an
abstract one. The consequences are strong:

- additive length potentials are dead;
- finite orientation/parity labels which return each cycle are dead;
- reweighting old macros cannot win;
- the record attack must introduce an alternative action on the recurrent
  interface or save a physical flip inside the cycle.

The shortest target remains `K=11,H=5` from
`global-restart-harvest-reduction.md`: replace the 18-flip stock cycle by a
17-flip controller or otherwise earn one additional classical saving.

### Outcome B: recurrence fails because of one finite state bit

Examples include:

- the stock block exits with the wrong exposed endpoint;
- one attachment changes from direct to positive-gap;
- a parity mode alternates and the second mode lacks P2;
- a named endpoint needed by the next entry was irreversibly anonymized;
- the top anchor cannot be restored without another flip.

This is the best plausible outcome. The failed entailment itself supplies the
minimal language enrichment. The outer game should retain that bit and ask
whether the true critical SCC loses the zero-mean cycle.

### Outcome C: recurrence needs an unbounded positional fact

For example, the next entry may depend on the exact location of the growing
stock block or the exact length of a gap. Then a finite-state parity fix is not
enough. The campaign returns to the compilation theorem: either use a
semilinear positional language or abandon the old controller for a global
harvest strategy.

## 5. Relation to the six-harvest route

The persistent-stock theorem explains why “just change the potential” is less
promising than sharing physical positioning work.

The binding stock cycle has

```text
K = 11 singleton eliminations,
H = 4 classical savings,
J = 11H - 4K = 0.
```

No bounded potential can turn `J=0` into positive recurrent surplus if the
physical cycle really repeats. One must change the sequence so that

```text
H >= 5
```

on the 11-singleton cycle, or route into a different batch such as six P1
harvests plus one shared anchor, where

```text
K = 30,
H = 11,
J = 1.
```

This is why the macro-option library is not merely an optimization. It must
expose and alter the true recurrence, not summarize the same 18 flips under a
new score.

## 6. Hostile referee checks

### The archive self-loop is not the witness

A final state beginning with an anonymous gap matching many initial heads does
not identify one concrete persistent block or preserve its attachment. The
leaf-succession census deliberately admits every possibility the archive does
not exclude. It is useful for proving that reweighting the archive alone is
pinned, not for proving physical recurrence.

### A finite sample of lengths is not enough

Showing recurrence at `L=2,3,...,20` does not activate the theorem. The compiler
must derive an affine symbolic length transformation or a semilinear induction
covering unbounded `L`. Otherwise length dependence may still break later.

### One branch is not enough

The strategy chooses the composite controller before the adversary selects
refinement outcomes. Every branch in its option DAG must satisfy the recurrent
or surplus contract. A single hand-selected P1/P1/P2 trace is probability
theater.

### A decreasing stock potential is not a solution

For a coefficient `a<18/11`, inequality `(1)` forces the stock potential down
by a positive amount per cycle. If the proposed proof says this decrease is
“stored progress,” inspect the terminal term. Unless the recurrence eventually
stops for a structural reason, the potential becomes unbounded below and the
claimed `O(1)` correction is false.

### Block ancestry is not free

An ancestry level increasing each cycle is an unbounded mode. It can evade a
finite-mode cycle syntactically, but its potential must remain bounded below and
its final contribution must be controlled. Summing `(1)` still applies to the
actual ancestry sequence. An ancestry label helps only if it disables or
cheapens a future P2 action.

## 7. Concrete next artifact

The macro-library work should emit one small, independently checkable object
before attempting broad option search:

```text
persistent_stock_recurrence.json
```

containing:

- the selected P1, P1, and P2 option identifiers;
- the branch-local embedding of the distinguished stock block;
- symbolic affine lengths on every affected run;
- the exact 18 physical flips and every side exit;
- the final-to-initial entailment map;
- either a recurrence proof or the first failed obligation.

The verifier should understand affine expressions `L+c`, not arbitrary
Presburger arithmetic at first. That is sufficient to decide the hypothesized
`L -> L+11` family.

No coefficient solver is required. This is a semantic yes/no test which can be
run after the current heavy lanes finish.

## 8. Current judgment

The stock recurrence is now the sharpest pure-mathematics fork I see.

- If it closes, thinking alone will not reweight the old algorithm past the
  record; a physical macro change is necessary.
- If it fails for a bounded reason, that reason is probably the smallest useful
  state enrichment discovered so far.
- If it fails for an unbounded positional reason, the general cap-4
  compilation problem remains the bottleneck.

Subjective odds, not measured probabilities:

- some concrete `2P1+P2` stock recurrence exists: 55%;
- it survives every strong-matching branch exactly as an option cycle: 30%;
- it fails on one finite attachment/orientation bit that can be retained: 35%;
- a verified failure directly yields a below-record controller: 15%.

The key point is not the percentages. The next question is binary, semantic,
and small enough to verify:

> Does the 18-flip critical composite really map `L` to `L+11` and back to its
> own entry interface?