# The reveal game: a closed proof object for cyclic pancake bounds

This document defines the observation-game architecture that replaces both the
divergent recursive case tree and the whole-token compound-transition language.
It is the repository's answer to the recorded no-go results: the bounded
whole-token corpus is trapped because that macro language cannot express the
classic Gates-Papadimitriou move at all.

## Why the whole-token language had to fail

Every efficient pancake strategy since 1979 relies on one primitive: flip the
prefix that drops the current top element onto a known target-cycle neighbor,
then look at the element this reveals on top, and chase it. The reveal is the
point. The whole-token transition language requires every macro to end
top-anchored on a tracked run, so after each merge it must spend extra flips
re-anchoring instead of reading the revealed top. Sustained, that language pays
at best one absorption per two flips, which is below the rate every interesting
target needs. The 32-case trapped components at `13/8` are a symptom of that
rate ceiling, not of the target being false.

The fix is not a deeper macro search. It is a proof object in which revealing
is a first-class move with adversarially chosen outcomes.

## The game

Fix positive integers `A`, `B`, `c` with `B <= 2A`. The concrete potential of
a permutation is

```text
Phi = A * (number of singleton cyclic runs) + B * (number of longer runs),
```

so `Phi <= A * n`, and a closed game at flip cost `c` proves
`f(n) <= (A/c) n + O(1)`.

**States** are exactly the canonical cyclic cases of `cyclic_cases.py`:
top-anchored token sequences (tracked runs with endpoint ids, anonymous
possibly-empty gaps), a declared-edge forest of target-cycle adjacencies, and
the spanning `cycle` marker for endgames. No new attributes are added.

**Strong matching.** A state matches a concrete stack when tokens map in order
to disjoint contiguous cyclic runs, the first token starts at the stack top,
declared edges hold as value adjacencies, and additionally **every object
boundary is non-extending**: the two concretely adjacent elements on either
side of any token-token, token-gap, or gap-token boundary are not neighbors on
the target cycle. Roots and every materialization below preserve this
invariant, because fresh tokens always denote maximal runs and every flip
junction is observed before the successor state forms.

Strong matching is what makes the potential accounting exact. A prefix flip at
an object boundary severs one boundary (non-extending, so no hidden run is
split and the concrete potential cannot secretly rise) and creates exactly one
new junction (old top element against the element below the cut). Every other
interface survives with the same element pair. Therefore the concrete potential
change of a flip equals the declared merge drops of that flip's outcome branch,
exactly, in every matching reality.

**Actions** at a stable state:

1. `flip j` for each object boundary `j`, at cost `c`. The outcome set is the
   product of two forced observations:
   - *Junction*: the old top endpoint `u` meets the object below the cut.
     Against a token endpoint `w` with a declared edge `u-w`, the merge is
     forced and deterministic. Against a token endpoint with free capacity and
     no declared edge, the adversary chooses merge (edge added, tokens
     collapse) or no-merge. Against a gap, the adversary chooses no-extension,
     or extension into a fresh maximal singleton or block at the gap top,
     collapsing into `u`'s run. Merges that would close a non-spanning cycle
     are impossible in `C_n` and are forced no-merge. A spanning closure
     forces every gap empty and produces the `cycle` state.
   - *Reveal*: if the flip leaves a gap on top, the adversary resolves the top
     of the stack: the gap is empty (cascade to the next object), or the top
     of the gap is a fresh maximal singleton or block, with no declared edges.
     Because a materialized run's lower boundary can concretely touch the next
     object, the resolution recurses on that boundary the same way as a
     junction, so that every branch restores strong matching.
2. `observe u` for a free tracked endpoint `u`, at cost 0: the existing
   expansion disjunction of `cyclic_cases._expand_at`, whose coverage argument
   is unchanged: the missing neighbor of `u` is a tracked endpoint with free
   capacity, or the endpoint of a fresh maximal untracked run inside one of
   the gaps.
3. `forget t` for a non-top token `t`, at cost 0: the token's segment becomes
   gap. Sound because it only widens the matched reality set and dissolves
   only its own boundaries; it is what keeps the state space finite.

**Clean accounting.** Certificate arithmetic uses an integer scale `s` (64 in
the retained certificates). A flip costs `c*s`. Observations and forgets cost
zero because they are symbolic bookkeeping, not physical prefix reversals.
The scaled potential drops are

```text
(2A - B)*s  singleton + singleton
A*s         singleton + block
B*s         block + block.
```

For an outcome edge `x -> y`, let `D(x,y)` be its declared drop and let
`C(x,y)` be `c*s` for a flip and zero otherwise. The certificate carries a
nonnegative integer credit `q` satisfying

```text
D(x,y) - C(x,y) + q(x) - q(y) >= 0.
```

The credit is bounded debt, not an extra potential term that grows with `n`.
Both roots therefore have only an additive effect on the final bound.

Two branches of one action can land in the same abstract successor with
different concrete drops (a block that extends into a gap looks the same as
one that did not, because interior length is untracked). The game keeps the
worse drop, which is what the adversarial maximum would select anyway.
Declared drops are therefore exact lower bounds on the concrete potential
change: never overstatements, occasionally understatements. Soundness needs
only the lower-bound direction.

**Sinks and caps.** The only sinks are single-token gapless states: whether or
not the wrap edge was declared, such a state means the whole stack is one
cyclic run, which is a rotation of the identity or its reverse and finishes in
at most four concrete flips. Its credit is at least `4*c*s`, which reserves
the cost of that terminal correction. A token cap keeps the state space
finite: states above the cap admit only forgets, and since the top token can
never be forgotten, the cap must leave room for the revealed top, the current
chase target, and the structure being grown.

**Certificate.** A clean certificate at `(A, B, c)` is a finite set of unique
canonical states containing both roots and closed under the chosen policy's
outcome sets; one chosen action per non-sink state; and integer credits
`q >= 0` with

```text
D - C + q[source] - q[target] >= 0        for every outcome, and
q[sink] >= 4*c*s.
```

Telescoping to a sink gives

```text
c*s*flips_to_sink <= s*(Phi(start) - Phi(sink)) + q(root) - q(sink).
```

Adding at most four terminal flips and using `q(sink) >= 4*c*s` cancels the
reserved terminal credit. Since `Phi(start) <= A*n`, the result is
`total flips <= (A/c)n + O(1)`.

**Termination.** Clean accounting needs a separate termination argument
because observations and forgets cost zero. Their drops are also zero, so the
credit inequality makes `q` nonincreasing on every zero-flip edge. Strict
credit decreases can occur only finitely often within a contiguous zero-flip
segment because credits are nonnegative integers. The verifier then checks
that the subgraph of zero-flip edges with `q(source) == q(target)` is acyclic.
A zero-flip segment therefore cannot stall forever, and the telescoping bound
permits only finitely many flips, so every play reaches a sink.

The compiled clean solver searches with a bounded stall component that resets
on flips. That component helps it find a terminating policy, but it is not a
trusted part of the proof. The independent verifier derives the zero-flip
subgraph from the emitted policy and checks the acyclicity condition directly.

**Historical micro-cost mode.** Older certificates charged eight scaled units
for every observation and forget. Positive bookkeeping costs made termination
follow from the credit inequalities alone, but they also rejected legitimate
break-even flip policies. Those results and commands are retained as research
history in `REVEAL_GAME_RESULTS.md`. They are not the semantics of the clean
headline certificates and must be verified without `--clean`.

## Relation to the published proofs

Gates-Papadimitriou and the published `18/11` proof are exactly policies for
this game with small hand-chosen state abstractions: their case analyses are
the outcome branches of the chase, their amortized "modes" are the bounded
credits, and their hard chains are the cycles that pin the feasible ratio. The
game formulation lets a machine search the same design space with more tracked
structure than a hand analysis can carry, and emits a certificate that is
checkable without trusting the search.

## What this does and does not prove

A feasible certificate at `(A, B, c)`, once independently verified and
model-checked, proves `f(n) <= (A/c) n + O(1)` for all `n`, unconditionally:
root coverage, observation exhaustiveness, and accounting exactness are part
of the fixed semantics above, not per-run obligations. An infeasible result at
given caps (token bound, credit bound) is only a bounded no-go for that
abstraction size, exactly like the recorded whole-token no-go.

Verification layers, in repository discipline:

1. `verify_reveal_game.py`: independent replay of every outcome set, weight,
   credit inequality, closure, zero-flip acyclicity, and envelope arithmetic,
   sharing only the case language with the generator.
2. `model_check_reveal_policy.py`: runs the certified policy against every
   concrete permutation for small `n`, maintaining the matching witness,
   asserting each observed reality lands in the declared outcome set, and
   asserting the flip count against `(A n + q_root)/c + 4`.

## Reproduce the retained clean certificates

The independent symbolic replay commands are:

```bash
PYTHONPATH=src python3 src/verify_reveal_game.py \
  data/reveal_certificates/clean_7_9_4_cap4.tsv \
  --singleton 7 --block 9 --flip-cost 4 --clean
PYTHONPATH=src python3 src/verify_reveal_game.py \
  data/reveal_certificates/clean_12_16_7_cap4.tsv \
  --singleton 12 --block 16 --flip-cost 7 --clean
PYTHONPATH=src python3 src/verify_reveal_game.py \
  data/reveal_certificates/clean_5_7_3_cap4.tsv \
  --singleton 5 --block 7 --flip-cost 3 --clean
```

The concrete checks below play each policy against every permutation for
`4 <= n <= 8`:

```bash
PYTHONPATH=src python3 src/model_check_reveal_policy.py \
  data/reveal_certificates/clean_7_9_4_cap4.tsv \
  --singleton 7 --block 9 --flip-cost 4 --min-n 4 --max-n 8 --clean
PYTHONPATH=src python3 src/model_check_reveal_policy.py \
  data/reveal_certificates/clean_12_16_7_cap4.tsv \
  --singleton 12 --block 16 --flip-cost 7 --min-n 4 --max-n 8 --clean
PYTHONPATH=src python3 src/model_check_reveal_policy.py \
  data/reveal_certificates/clean_5_7_3_cap4.tsv \
  --singleton 5 --block 7 --flip-cost 3 --min-n 4 --max-n 8 --clean
```
