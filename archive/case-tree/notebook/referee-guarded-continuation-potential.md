# Hostile referee report: guarded continuation potential

2026-08-18. This note attacks
`notebook/guarded-continuation-potential.md` before the idea is allowed to alter
`PLAN.md` or support any numerical claim.

No computation and no new pancake bound are reported.

## Verdict

The arithmetic reduction is correct after one important repair: continuation
savings must be dense in the **initial singleton population**, not in the total
number of unresolved joins. The stronger total-run statement is false on the
anti-oriented domino ladder.

The raw maximum-matching and maximum-path-cover potentials are dead. They count
endpoint compatibilities without proving that their prefix cuts can coexist.
One reversal can change the orientation status of linearly many counted
relations.

The guarded replacement is mathematically coherent but currently close to a
restatement of the desired controller. Its useful content is the isolation of
two nontrivial obligations:

1. **custody preservation:** one saved restart must survive every earlier
   prefix reversal until it is spent;
2. **singleton density:** a finite n-uniform family of such preserved units
   must exceed density `4/11` on every large input.

Neither is proved. The present result is a sharpened theorem target and a clean
kill of the unguarded potential, not a candidate upper bound.

Subjective odds:

- the exact guarded-density lemma as written: about 10%;
- some finite guarded batch with positive record surplus: about 25%;
- two historical S4 options plus at most one repair closing `13/8`: 10-15%;
- the unguarded matching/path-cover scheme: below 1%.

## 1. The coefficient calculation survives

For `s` singleton runs and `b` nonsingleton runs, never-break play has

```text
M = s+b-1,
F = 2M-H,
```

where `H` is the physical saving relative to the classical two-flips-per-merge
completion. If a controller guarantees

```text
H >= delta*s-O(1),
```

then

```text
F <= (2-delta)*s+2b+O(1)
  <= (2-delta)*n+O(1).
```

Thus `delta>4/11` beats `18/11`. This part is exact and independent of any
potential language.

The guarded forest is therefore sufficient if every labelled unit really
contributes one branchwise physical saving. There is no hidden double counting
in the final coefficient calculation.

## 2. First correction: total-run density is false

An earlier formulation demanded a guarded unit density greater than `4/11`
against every unresolved merge. The domino ladder refutes this.

For `k` anti-oriented dominoes,

```text
s=0,
b=k,
M=k-1,
F=2k-3,
H=1.
```

Any theorem requiring `Theta(k)` continuation savings from this family is
false. The family is nevertheless cheap per pancake because its `k` existing
blocks contain `2k` pancakes. The classical `2b` charge already fits every
target coefficient at least one.

The singleton-weighted formulation fixes the arithmetic. It also narrows the
meaning of a continuation unit: a charge contributing to the asymptotic gain
must own a distinct singleton which the maneuver concretely consumes. A
block-only orientation windfall cannot be counted toward the density.

## 3. The raw matching potential is not Lipschitz

The proposed raw potential had the form

```text
A*S+B*Bcount-lambda*C,
```

where `C` was a maximum matching or path cover of future endpoint attachments.
The intended local argument implicitly treated `Delta C` as bounded when one
prefix reversal changes one physical junction.

That implication is false. A prefix reversal reverses every block in its
prefix. A symbolic stack can contain `k` disjoint blocks whose currently
exposed ends each support one distinct target relation. One prefix containing
all of them changes every exposed end, destroying all `k` graph edges while
leaving `S` and `B` unchanged.

This kills a per-flip potential inequality for every fixed positive `lambda`.
A bounded credit cannot absorb a loss proportional to `k` on a recurrent
family.

The attack applies directly to endpoint matching. A sophisticated
position-aware matching might refuse to count those edges. At that point it is
already implementing the guarded schedule rather than rescuing the raw idea.

## 4. Matching does not encode action compatibility

Even when two continuation edges use disjoint endpoint values, their physical
prefixes can cross in the relevant sense:

- the deeper cut reverses a block owned by the shallower witness;
- the shallow cut moves the deeper witness's anchor through a gap;
- an accidental merge consumes an endpoint needed by the other witness;
- canonical renaming hides that the two exits require incompatible ancestry.

A graph matching certifies only resource disjointness at one instant. It does
not certify closure under the noncommuting prefix-reversal action.

A path cover has the same flaw. The statement “edge `u->v` is locally
available after one merge” does not imply that a different path can be
executed without reversing the block which exposes `u`.

Therefore any theorem based solely on the cardinality of an instantaneous
matching is unsound.

## 5. Guardedness may be tautological

The guarded definition requires a finite contingent maneuver, every outcome,
unique custody, and an execution order preserving all remaining maneuvers.
Given those hypotheses, the sum of the savings is collectible by definition.

This is legitimate as a certificate format. It is not yet a structural theorem
about pancake stacks. The mathematical burden has moved into the existence and
density of the forest.

A paper cannot present

```text
Gamma(pi) = maximum collectible savings
```

and then assume `Gamma(pi)>=delta*s`. The latter inequality is almost the
original upper-bound problem. The definition earns value only if a small,
explicit family of templates and a short coverage argument prove it.

The current note does identify the correct shape of that argument, but it does
not supply it.

## 6. Full-information selection is an n-uniformity risk

A sorting algorithm may inspect the complete permutation for free. It can
therefore choose an optimal family of physical maneuvers. An asymptotic proof
still needs an n-uniform description of that choice.

Potential failures include:

- the maximizing family depends on exact gap lengths;
- its cut depths are internal to anonymous material;
- it uses undeclared cyclic distances or the remaining value pool;
- two stacks with the same proposed finite interface need incompatible first
  actions;
- the number of distinct template shapes grows with `n`.

The cap-4 compilation notes already show that finite live information does not
automatically imply a finite certificate. The guarded scheme inherits every
one of those normal-form obligations.

A valid density lemma must name the finite dispatch language and the finite or
parameterized maneuver family. An existential optimum over concrete stacks is
not enough.

## 7. Branchwise savings must use the worst outcome

For a maneuver `W`, the note writes

```text
h(W)=2*m(W)-f(W).
```

This is sound only when `m(W)` and `f(W)` are lower and upper bounds,
respectively, on every adversarial branch. A historical leaf trajectory is one
branch, not the option.

When replayed under richer context, the same script can encounter:

- accidental merges;
- empty gaps;
- coincidence with a spectator endpoint;
- early spanning closure;
- a top reveal of a singleton or a block;
- loss of a later cut anchor.

An extra merge is not automatically beneficial because it may invalidate the
rest of the script. The option must either continue under a verified embedding
or exit immediately with its actual vector.

The safe label is

```text
h(W) = min over exits [2*m_exit-f_exit].
```

No P1 or S4 option has yet been expanded in this guarded sense. Their archive
vectors motivate the target but do not instantiate it.

## 8. Singleton custody needs a conservation rule

Assigning each saving unit to a consumed singleton prevents obvious density
double counting. It creates a new obligation: the controller must prove that
the singleton remains distinct until the charged maneuver consumes it.

A prior merge can absorb it accidentally. A refinement can discover that it
was already attached inside a block. A coincidence branch can identify two
symbolic singleton roles with one concrete object. A forget action can erase
its identity without changing the concrete stack.

Therefore custody must be an injective map from live charge labels to concrete
singleton maximal runs in every matching reality. Every transition must update
that map. A charge is deleted if its singleton is absorbed by a different
maneuver.

Without this map, the same concrete singleton can finance two nominal
continuations across different branches.

## 9. Endpoint custody is more fragile than vertex disjointness

Two charges can own different endpoint values but still depend on the same
block orientation. Reversing the block swaps both physical sides. An
anonymous-end representation can also make two printed states appear equal
while their hidden endpoint occurrences have exchanged roles.

The independent verifier must track endpoint **occurrences**, including token
position and side, not just named values. A custody transfer after a merge must
record which outer endpoint of the new block descends from which input
occurrence.

This is exactly the kind of ancestry information the published leaf boundary
often discards. Preserving it may increase the state cap or destroy the hoped
for recurrence.

## 10. P1 passes arithmetic, not semantics

P1 has

```text
M=4,
F=6,
H=2,
K=5 singleton eliminations.
```

Its density `2/5` is favorable. To use it as two guarded units, one must still
show:

1. two distinct consumed singleton custodians;
2. two physical restart savings relative to a common classical comparison;
3. an endpoint map preserving any unit intended to cross the option boundary;
4. full branch closure under strong matching;
5. a stable exit accepted by the next maneuver.

The archive verifies the six-flip path under its fine leaf precondition. It does
not yet verify the richer guarded exit. P1 is evidence, not a constructed unit.

## 11. P2 remains the binding adversary

P2 has `H=0`. No guarded relabelling changes that physical fact. The record
cycle

```text
2*P1+P2
```

has exactly four savings over eleven singleton eliminations.

A successful construction must do at least one of:

- replace P2 with a maneuver having positive `H`;
- carry one P1 saving through the P2 boundary without paying its usual repair;
- prove the apparent P2 self-recurrence impossible once custody is retained;
- route every critical cycle through a different positive-surplus option.

The guarded terminology does not make any of these true. It only states what a
witness would need to preserve.

## 12. S4 is the sharpest concrete test

An S4 trajectory has

```text
M=4,
F=6,
H=2,
K=4.
```

Two such rounds and one repair give `H=3` on `K=8`, hence `13/8`.

This makes the first useful artifact very small:

```text
one guarded S4 option
one second guarded S4 option
zero or one verified repair
one exact return map to the entry interface.
```

The pair must close against every exit of the first option, not merely one
compatible archived leaf. If the minimum adversarial repair mean exceeds one
per two S4 rounds, this route is dead at that interface.

No such pair is currently exhibited.

## 13. The six guarded blocks are unresolved, not passed

The potential note lists the six length-seven guarded blocks. Listing them is
not a hand verification. For each one, a density proof must provide either:

- a guarded forest with enough singleton-owned savings;
- a bounded exceptional opening which reaches such a forest;
- or a finite terminal discharge.

A separate bounded opening for every repeated gadget is not `O(1)` and cannot
be hidden. If the gadgets can be concatenated while forcing one opening cost
per copy, they may refute the proposed density.

Until explicit maneuver traces and custody maps are written, the gadget gate is
open.

## 14. Block breaking is outside the theorem

The ledger `M=s+b-1` assumes never-break play. A cut through a block can
increase the run count and add split debt. The guarded language currently
forbids such cuts.

This is a defensible restriction for the first theorem, but it must be stated.
A future construction using block breaking needs a new ledger which charges the
created runs. It cannot keep equation (1) unchanged.

## 15. Line, cycle, and induction remain separate

The reveal framework often works cyclically and finishes with a bounded
rotation correction. The published 2009 proof is a line proof and contains one
starred induction deletion.

A guarded option imported from the archive cannot treat the star as a physical
zero-flip singleton consumption. The root controller must either:

- remain in the cyclic framework with a checked terminal correction; or
- type the induction rule with strict size decrease and a reconstruction
  proof.

The guarded-density theorem is independent of this choice, but a complete
upper bound is not.

## 16. Exact falsifiers

The current route should be killed or narrowed if any of the following is
proved.

1. A repeatable singleton-rich family has maximum collectible guarded savings
   density at most `4/11`.
2. Every S4-compatible interface has adversarial repair mean greater than
   `1/2` per round.
3. Retaining endpoint custody destroys finite n-uniformity or requires a cap
   growing with `n`.
4. Two strong-matching realities with the same proposed guarded state require
   different first physical actions.
5. A charge can be voided by an unrelated required prefix reversal at positive
   density.
6. The six guarded blocks concatenate into a family requiring linear opening
   debt.
7. Any claimed P1 or S4 unit loses its branchwise positive `h` under complete
   option semantics.

A finite small-n failure is also decisive for a fixed template, though not for
the whole research direction.

## 17. What may be claimed now

Safe claims:

- the restart ledger reduces a record improvement to singleton savings density
  above `4/11`;
- raw endpoint matching and path cover lack the preservation property needed
  for a potential;
- guarded continuation forests are a sound certificate format when fully
  expanded;
- the smallest concrete target is a two-S4 controller with at most one repair;
- one precise preservation-and-density lemma remains.

Unsafe claims:

- that the guarded-density lemma is true;
- that P1 already supplies two reusable guarded units;
- that the six gadgets pass;
- that a maximum matching approximates `Gamma` within any constant factor;
- that `13/8` or any coefficient below `18/11` has been proved.

## 18. Recommended next notebook artifact

The next entry should contain one explicit option, not another potential
variant. It should choose one ordinary S4 leaf and record:

```text
entry pattern
six physical cuts by stable roles
all strong-matching outcomes
singleton custody map
endpoint ancestry map
branchwise (Delta S, Delta B, F, H)
stable exits
zero-action rank
```

Then attempt a second S4 option from every exit, with and without one
whole-stack repair. The first failed entailment is the result. A closed
adversarial pair would be the first concrete evidence that the guarded
potential is more than a reformulation.