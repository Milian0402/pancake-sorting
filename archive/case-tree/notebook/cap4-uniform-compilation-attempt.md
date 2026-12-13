# Cap-4 positional information versus an n-uniform certificate

2026-08-18. Pure mathematics and design only. No
solver run is reported here.

## Verdict first

The unconditional compilation theorem is false as stated.

A cap on the number of known runs does not by itself turn an exact-position
strategy into an n-uniform reveal-game certificate. The capped minimax model in
`restart-rate-attack.md` deliberately gives the strategy two powers that the
strong-matching certificate language does not automatically have:

1. it may choose a cut by exact slot number, including a cut through anonymous
   material whose object boundary has not been certified;
2. it may condition later choices on exact gap lengths and exact positions,
   even when those quantities disappear under every finite n-uniform gap
   quotient.

The first difference is a soundness obstruction, not merely an implementation
inconvenience. A blind cut can split a hidden maximal run. The finite-horizon
4/3 feasibility did not charge the resulting potential increase. Therefore it
cannot be imported as a certificate edge at the same weight.

A useful conditional theorem does survive. A cap-K exact-position controller
compiles at the same weights into an n-uniform certificate of transient token
cap at most K+2 if all of the following hold:

- every flip is at a certified boundary of maximal runs;
- the chosen action depends only on a finite attachment-aware quotient, not on
  exact gap length;
- every parked promise is represented by actual positional attachment plus
  declared target-cycle edges, never by a scalar `C` credit;
- the policy beats the full memoryless abstract outcome set, not only the
  globally consistent concrete continuations seen in the finite experiment;
- zero-flip actions carry a separate terminating rank.

The proposed language below is sufficient for that theorem. What is not proved
is that the cap-4 policy measured in the restart notebook satisfies the
hypotheses. In particular, no normal-form proof presently removes its possible
blind positioning cuts. The direct black-box route is therefore killed; the
policy-specific compilation route remains open.

Subjective odds, stated plainly:

- current cap-4 finite-horizon strategy compiles essentially unchanged: 20%;
- an attachment-aware cap-6 or cap-7 language eventually closes some ratio
  below 18/11: 35%;
- the measured 4/3 coefficient itself survives all n-uniform obligations: 10%.

These are judgments, not statistical estimates.

## 1. The two games are not the same object

The exact-position capped game stores an n-slot word. A slot is either a known
value or anonymous. A flip `d` is allowed unless the boundary at `d` is visibly
inside a known run. Consequently, if one or both sides of the cut are
anonymous, the strategy may use the cut without proving that it is an object
boundary in every compatible permutation.

The reveal game has a stronger invariant. Every token denotes an entire
maximal cyclic run. Every represented interface is non-extending. A legal flip
is made at an interface between represented objects. This is why its potential
accounting is exact: the flip never splits a hidden run, and only the new
landing junction can change the run potential.

The restart notebook was explicit that its positive directions do not
transfer. The following calculation identifies the precise missing charge.

### Blind-cut split lemma

Let

```text
Phi = A S + B L,
```

where `S` is the number of singleton maximal runs and `L` is the number of
longer maximal runs. Suppose a prefix cut passes through one hidden longer
run. The old run is replaced by two runs before any new landing merge is
counted. The possible increases of `Phi` are

```text
length 2 split as 1+1:       2A - B
length >=3 split as 1+long:  A
length >=4 split long+long:  B.
```

Thus a sound abstraction that permits an uncertified cut must debit at least

```text
Gamma(A,B) = max(2A-B, A, B)
```

before crediting the landing junction.

Proof: prefix reversal preserves every adjacency strictly inside the prefix
and strictly below it. The adjacency crossing the cut is destroyed. If it was
an internal adjacency of a maximal run, that one run becomes the two run
pieces listed above. No other old run changes class. The three formulas are
then immediate from `Phi`.

The obstruction is real at the abstraction level. Take a symbolic state with
tracked material above and below one unresolved anonymous region. Fix an exact
slot cut inside that region. For sufficiently large n there are two compatible
completions with the same tracked values and declared relations:

- in one completion the cut lies between nonadjacent maximal runs;
- in another it lies inside a target-cycle run of length at least four.

The exact-position partial state does not distinguish them. A certificate edge
that prices only the first completion is unsound for the second. Charging
`Gamma` repairs soundness, but it is not rate preserving. If blind cuts occur
at positive density, their missing charge is linear in n.

This alone refutes the theorem

> every cap-4 positional strategy with bounded measured deficit compiles at the
> same weights into a bounded-token certificate.

The cap constrains known runs. It does not certify the unobserved cut sites.

## 2. Two further nontransfer obstructions

### 2.1 Exact gap length can select incompatible actions

An n-uniform state necessarily identifies infinitely many exact gap lengths.
An exact controller may choose different cuts according to the distance or
parity of a tracked target. A generic finite quotient then contains two
concrete states for which the controller requests incompatible physical cuts.
There is no single action to attach to the quotient state.

This is not cured by adding a bounded credit. Credits price transitions; they
do not resolve the missing common action.

A policy-specific compiler therefore needs a **common-action test**:
for every proposed abstract state, all exact states mapped to it must select the
same target-relative operation, or operations whose full outcome sets and
weights are identical after quotienting.

### 2.2 A fixed permutation is weaker than memoryless resplicing

A concrete sorting policy faces one permutation. A finite abstraction that
forgets values may let the adversary choose one compatible hidden completion
now and an incompatible completion later. That over-approximation is sound for
an upper bound, but it can introduce cycles that no fixed permutation realizes.

The restart experiment found consistent adversarial lines in its measured
horizon, which is encouraging, but it is not a general rectangularity theorem.
A compilation proof must show one of two things:

- the retained endpoint and positional facts force enough history coherence;
  or
- the strategy and its credits beat the stronger independently re-choosable
  outcome set anyway.

Only the second is needed for correctness, and it is exactly what the finite
energy certificate verifies. Finite-horizon concrete feasibility does not
supply it for free.

## 3. Certificate language that can express the surviving route

The semantic language should be a conservative refinement of the reveal game,
not a new potential.

### 3.1 Base run tokens

A stable state consists of at most K tracked maximal runs, positive gaps, a
target-edge forest, and a finite controller mode.

Run tokens are

```text
S(a)       singleton with named value a
B(a,b)     longer run with both oriented ends named
B(a,x)     longer run with only its top-oriented end named
B(x,b)     longer run with only its bottom-oriented end named
B(x,x)     longer run with neither end named.
```

Every occurrence of `x` is independent. It denotes the concrete endpoint at
that token position and side, but exposes no value identity and carries no
declared target edge.

This is the sound part of endpoint anonymization already developed in PR #8.
A later observation may rematerialize that particular occurrence. Reversing a
`B(x,x)` token remains a real operation even though the printed token is
symmetric, because the two hidden concrete endpoints exchange roles.

### 3.2 Exact attachment, not a possibly-empty underscore

The coarse underscore used in the published tree is enough for elastic
coverage, but it is not enough to certify a parked successor. Stable states
should distinguish

```text
adjacent tokens:  no hidden maximal run between them
G+:                one or more hidden maximal runs.
```

There is no need to store the number of hidden runs. Materializing a run inside
`G+` has finitely many positional classes:

```text
only run in the gap
attached to the upper boundary, positive remainder below
attached to the lower boundary, positive remainder above
strictly interior, positive remainder on both sides.
```

At a stack end the absent side is omitted. These four classes are the finite
attachment dimension that the forward audit found necessary in the 2009 tree.
They preserve exactly the fact a parking chain needs: which tracked run becomes
the new top after a target is fired.

### 3.3 Target graph and endpoint capacities

Declared target-cycle edges join named endpoint occurrences. Block interiors
are implicit target paths. The named graph remains a degree-two forest until a
verified spanning closure.

A block endpoint has one free target-neighbor slot. A singleton has two. An
anonymization that removes a name must delete every incident declared edge. If
a controller mode claims a parked or cocked relation using that edge, the mode
must be invalidated in the same transition. Keeping the role while deleting the
edge would recreate the concrete-C unsoundness from the charging referee.

There is no useful third state in which an endpoint is unnamed but its only
edge is kept for free. For a block endpoint, the retained edge itself is all
the structurally relevant identity. Calling the endpoint anonymous would only
rename the same tracked graph vertex.

### 3.4 Derived parked and cocked forms

`parked` and `cocked` are admissible as derived syntax, not as a potential
column.

A cocked form records a bounded base-state pattern:

- an oriented active endpoint;
- a tracked target run at a certified cut boundary;
- a declared target edge between the landing endpoint and the exposed target
  endpoint.

A parked-successor form additionally records the attachment class of the run
immediately above the current target and the named endpoint that reversal will
expose at the top. Any promised next target must also be represented by a
tracked run and a declared target edge.

A convenient implementation may pack two or three consecutive run tokens and
these role labels into a composite token such as

```text
P2[run, run; role, parity]
P3[run, run, run; role, parity].
```

This is syntax sugar only. The independent verifier expands the composite into
its physical runs and separators before deriving any action or potential drop.
Its potential is the sum of the physical run potentials. A cut entering the
composite is legal only after expansion or through an explicitly verified
internal-cut rule. Consequently, composite packing can reduce search-state
symmetry but cannot counterfeit a smaller physical token budget or a new
credit source.

This point matters because the abstract `C` count was already proved vacuous:
any bounded state feature is absorbable into the ordinary energy credits.
The new information is the declared relation and attachment itself.

### 3.5 Controller modes and credits

Finite modes may encode facts such as

```text
ready
one merge credit banked
two merge credits banked
restart permitted
must forget before next flip.
```

They are control states, not extra potential. At uniform 4/3 accounting, a
merge flip has weight `+1` in the normalization `4 merges - 3 flips`, while a
restart has weight `-3`. A tight recurrent pattern is therefore one restart
paid by three merges. A four-level credit phase can express that recurrence if
the physical transitions really force it.

At typed pancake weights the verifier uses the actual drops
`2A-B`, `A`, and `B`; it must not replace them by a uniform merge count.
The energy credits then decide whether the phase story is true.

Zero-flip observe, anonymize, forget, pack, and unpack operations require a
separate strict rank or an acyclic zero-action subgraph. They are not paid from
the flip potential.

## 4. Strong matching for the refined language

A concrete stack matches a semantic state when all of the following hold.

1. Every run token maps to one entire maximal cyclic run, with the displayed
   orientation and named endpoints.
2. Token images are disjoint and occur in the displayed stack order.
3. A direct token-token separator means the two maximal runs are positionally
   consecutive. `G+` means a nonempty sequence of untracked maximal runs.
4. Every declared target edge is a true target-cycle adjacency.
5. Every represented positional interface is non-extending. In particular,
   consecutive represented runs do not secretly form one larger run.
6. Every derived parked/cocked role is recomputable from items 1 through 5.
   Roles add no matching realities of their own.
7. Every anonymous endpoint occurrence is tied to its token position and side,
   but no equality or target edge involving its hidden value is assumed.

This is stronger than the slot model and slightly finer than the current
possibly-empty-gap reveal language. It is still n-uniform: for fixed token cap
and finite mode set, only finitely many canonical states exist.

## 5. Actions and the K+2 transient-cap lemma

The allowed semantic actions are:

- observe a missing target neighbor of a named free endpoint;
- rematerialize a specified anonymous endpoint occurrence when an observation
  identifies it;
- anonymize one unused named block end;
- forget a non-top tracked run;
- flip at a certified represented run boundary, including the boundary just
  above a tracked target;
- flip the whole stack;
- pack or unpack a bounded derived composite.

A flip inside `G+` at an unspecified internal slot is absent. That is the exact
operation that caused the blind-cut obstruction.

### Transient-cap lemma

Suppose a semantic state before a physical flip has at most K tracked maximal
runs. Restoring strong matching after one certified-boundary flip requires at
most K+2 tracked runs before cleanup.

Reason: only two previously untracked maximal runs can become semantically
necessary in one reveal-game flip.

1. At the landing junction, if the old top endpoint meets a positive gap, one
   fresh run at that gap boundary may be materialized and absorbed.
2. After reversal, if a positive gap reaches the top, one fresh top run may be
   materialized.

Every other tracked run is an image of an old token. Coincidence and extension
branches reduce rather than increase the count. A zero-flip cleanup can then
anonymize or forget back to the controller's K live runs before the next
physical flip.

Thus a boundary-safe cap-4 positional controller has a plausible cap-6
semantic realization. This explains why caps 6 and 7 are the correct
compilation test. It does not prove that the controller is boundary-safe or
length-oblivious.

## 6. Conditional compilation theorem

### Theorem

Fix K, finite controller modes M, and weights `(A,B,c)`. Let `P_n` be a family
of exact-position sorting controllers. Assume:

1. **Bounded live runs.** Before every physical flip, `P_n` designates at most
   K maximal runs as live.
2. **Boundary safety.** Every physical flip is the whole-stack flip or cuts at
   the boundary of a designated maximal run in every concrete state consistent
   with the controller's information.
3. **Finite congruence.** The chosen action and controller update depend only
   on the canonical refined state described above, including attachment class
   and mode, never on exact n, exact gap length, or hidden value names.
4. **Abstract robustness.** For every canonical state, the update is valid
   against the full independently re-choosable outcome set generated by strong
   matching, not only against one globally fixed completion.
5. **Bounded energy.** There is an n-independent nonnegative credit on the
   finite canonical states satisfying every typed transition inequality.
6. **Termination.** Zero-flip transitions strictly decrease a finite rank.

Then the controller compiles into an n-uniform clean-accounting reveal-game
certificate with transient physical-run cap at most K+2 and the same
coefficient `A/c`.

### Proof

By bounded live runs and the transient-cap lemma, every successor has at most
K+2 tracked runs before cleanup. Canonical endpoint renaming, finitely many run
shapes, finitely many attachment separators, a degree-two graph on boundedly
many endpoint occurrences, and finite M give a finite state set independent of
n.

Boundary safety and strong matching imply that a flip splits no old maximal
run. Every old interface except the landing junction survives with the same
concrete endpoint pair. Resolving the landing junction and the new top through
the finite outcome rules therefore restores strong matching and gives a lower
bound, in fact an exact branch value before conservative deduplication, for the
concrete potential drop.

Finite congruence supplies one chosen semantic action per abstract state.
Abstract robustness supplies all adversarial successors. The assumed credit
satisfies

```text
drop - c * flips + q(source) - q(target) >= 0
```

on every physical branch. The zero-flip rank excludes infinite logical play.
Telescoping the inequalities along any matching concrete execution bounds flip
cost by the initial run potential plus the root credit and terminal correction.
Since `Phi(start) <= A n`, the resulting bound is

```text
f(n) <= (A/c) n + O(1).
```

No step depends on n. QED.

The theorem is intentionally conditional at exactly the two places the restart
experiment does not settle: finite congruence and abstract robustness.

## 7. Attempt to prove the needed normal form

The natural hope was:

> Any cap-4 strategy sustaining one restart per three merges can be modified,
> without worsening its rate, so every restart cut is at a tracked run
> boundary and every choice is attachment-local.

Merging flips already have a candidate normal form. To guarantee a merge, the
strategy must know the target run and its exposed endpoint, so cutting just
above that target is representable without knowing the number of objects above
it.

The problem is the positioning flip. A blind cut through anonymous material can
reverse one selected portion of hidden material without reversing the rest.
Snapping it to the upper or lower boundary of the whole anonymous gap changes
which hidden blocks are toggled. The anti-oriented domino ladder shows that
exactly this parity can decide whether the next target is live or dead. There
is no monotone exchange argument saying that reversing less or more hidden
material is harmless.

A minimal obstruction pattern is

```text
active tracked run | hidden region H1 | hidden region H2 | tracked target.
```

A cut between H1 and H2 toggles H1 but not H2. The two certified outer cuts
toggle neither or both. If H1 contains the parked orientation witness and H2
contains the next target, the three operations need not have the same future
merge set. This is the same collateral-parity mechanism isolated in both
referee notebooks.

Therefore the normal-form proof fails at its key exchange step. It may still be
true for the particular optimal cap-4 policy, but it is not a consequence of
its rate or cap.

## 8. What a policy-specific compilation audit must prove

The exact cap-4 strategy should not be described as compiled until a retained
policy object passes all of the following tests.

1. **Cut audit.** Classify every chosen flip as whole-stack, immediately above
   a known run, immediately below a known run, or internal to anonymous
   material. One internal-anonymous cut is enough to block the rate-preserving
   compiler unless its split penalty is explicitly paid.
2. **Common-action quotient.** Group exact states by the proposed run,
   attachment, edge, and mode abstraction. Every group must have one common
   target-relative action.
3. **Length pumping.** For each positive gap in each recurrent state, insert
   one additional hostile maximal run. The same action and successor class
   must remain valid. This is the direct test that exact gap length is absent.
4. **History resplicing.** Allow every abstract outcome independently at each
   revisit. Credits must remain bounded. A line being realizable by one fixed
   permutation is insufficient for a certificate, though it is a useful
   model-check control.
5. **Typed accounting.** Replay `2A-B`, `A`, and `B` drops. A statement about
   flips per merge is not a pancake coefficient unless concessions and run
   types close under these weights.
6. **Cap audit.** Count physical runs after both junction materialization and
   top reveal, before cleanup. Derived packed tokens do not reduce this count.
7. **Zero-action rank.** Prove acyclicity after observe, anonymize, forget,
   pack, and unpack are all included.
8. **Three layers.** Searcher, independent abstract verifier, and concrete
   small-n replay must agree. The concrete layer must additionally attempt
   hidden-run completions at every formerly blind cut.

No finite-horizon value table substitutes for these obligations.

## 9. Practical conclusion for the campaign

The direct theorem has produced one clean kill and one narrower survivor.

Killed:

```text
cap-4 positional feasibility
    => automatically the same n-uniform bounded-credit certificate.
```

Survives:

```text
boundary-safe, attachment-local cap-4 finite controller
    + full abstract energy certificate
    => n-uniform certificate at transient cap <= 6.
```

The proposed language is not exotic. It is the current reveal game plus three
strict refinements:

- positive versus empty attachment;
- endpoint anonymization with role invalidation;
- bounded parked/cocked composites that expand to ordinary runs.

The decisive mathematical question is no longer whether four known runs contain
enough information in principle. The restart notebook already gives positive
finite evidence for that. It is whether a below-record controller can avoid
using exact cut depth inside anonymous material and can survive the stronger
memoryless outcome closure. Until those two facts are proved or a three-layer
certificate closes, the 4/3 strategy remains evidence, not an upper bound.
