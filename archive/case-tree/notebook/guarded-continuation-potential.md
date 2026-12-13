# Guarded continuation potential: the surviving nonadditive route

2026-08-18. Pure mathematics and design only. No solver run and no new upper bound are claimed.

## Verdict first

The most plausible potential which is genuinely outside the exhausted
`a*S + b*B` family is not a raw orientation count, a cocked-pair count, or a
maximum matching of target-adjacent endpoints. Those quantities count
*possible* future savings without proving that the corresponding prefix cuts
can all be scheduled.

The surviving object is a **guarded continuation forest**: a set of verified
restart-saving maneuvers with unique endpoint custody and a prefix-compatible
execution order. Let `Gamma(pi)` be the maximum number of certified restart
savings in such a forest for a reduced stack `pi`. The corresponding phase
potential is

```text
Phi(pi) = 2*S(pi) + 2*B(pi) - Gamma(pi).
```

This prices something the historical potentials do not price: already
scheduled future work. It avoids the bounded-feature vacuity lemma because
`Gamma` can be linear in the number of singleton runs. It also avoids the
concrete-cockedness soundness failure because every unit of `Gamma` is backed by
an explicit finite maneuver whose cuts and outcomes are part of the
certificate.

No theorem below proves a positive density of such units. The work reduces a
record improvement to one precise structural lemma:

> There are constants `epsilon > 0` and `K` such that every reduced pancake
> stack with `s` singleton maximal runs admits an n-uniform guarded
> continuation controller which realizes at least
>
> ```text
> (4/11 + epsilon)*s - K
> ```
>
> physical restart savings before the classical finish.

That lemma would imply

```text
f(n) <= (18/11 - epsilon)*n + O(1).
```

The important correction is that the density is measured against **singleton
runs**, not all unresolved joins. The anti-oriented domino ladder has no
singletons and forces almost two flips per merge; any theorem demanding a
linear saving from every block-rich state is false.

My current subjective odds are approximately 10% for the lemma in the form
recorded here, and 25% that a stricter custody definition yields some positive
`epsilon` after a finite exceptional family is split off.

## 1. The physical ledger

Write a reduced stack as `s` singleton maximal cyclic runs and `b`
nonsingleton maximal cyclic runs. In never-break play, every merging prefix
reversal reduces the run count by exactly one and every other prefix reversal
preserves it. A complete sort therefore has

```text
M = s + b - 1
```

merging flips. If `R` is the number of nonmerging flips and `F=M+R`, define
classical savings

```text
H = 2*M - F = M - R.
```

Equivalently,

```text
F = 2*(s+b-1) - H.                    (1)
```

This is the correct accounting coordinate for continuation structure. A
verified continuation which removes one positioning or repair flip increases
`H` by one. No abstract credit can counterfeit it.

Suppose a controller guarantees

```text
H >= delta*s - C
```

for a constant `C` independent of `n`. Since every block contains at least two
pancakes,

```text
s + 2b <= n.
```

For `0 <= delta <= 1`, equation (1) gives

```text
F <= (2-delta)*s + 2b + O(1)
  <= (2-delta)*(s+2b) + O(1)
  <= (2-delta)*n + O(1).              (2)
```

Thus the record threshold is

```text
delta_record = 2 - 18/11 = 4/11.
```

The targets `13/8`, `8/5`, and `3/2` correspond respectively to savings
densities `3/8`, `2/5`, and `1/2` from singleton runs.

This ledger explains why the right nonadditive potential need not reward the
domino ladder. Existing blocks are already affordable at two flips per merge
because they represent at least two pancakes each. The coefficient is won or
lost on how efficiently the strategy harvests the singleton population.

## 2. The candidate which first looked promising

A natural attempt is to build a directed graph of future attachments.
Vertices are oriented run endpoints. A directed edge records that, after a
specified currently legal merge, the next revealed top endpoint can be landed
on a declared target-neighbor without a separate positioning flip. One then
tries one of the following state statistics:

```text
C_match = maximum number of endpoint-disjoint continuation edges;
C_path  = maximum number of vertices covered by directed continuation paths;
C_pack  = maximum number of pairwise disjoint two-merge, three-flip motifs.
```

The intended potential is

```text
Phi_raw = A*S + B*Bcount - lambda*C.
```

Creating a continuation lowers the potential and pays a positioning flip;
consuming it raises the potential and taxes the later cheap merge. Unlike a
bounded mode bit, `C` can be linear, so the vacuity lemma does not immediately
remove it.

This idea survives the first arithmetic check. P1 has four merges in six
flips, hence two classical savings. P2 has three merges in six flips, hence no
saving. A statistic which recognizes two continuations in P1 and none in P2
could distinguish the two binding maneuvers even when `S` and `B` alone are
pinned.

The failure is semantic rather than arithmetic: a matching is a simultaneous
set of compatible endpoint labels, not a schedule of compatible prefix
reversals.

## 3. Why matching and path cover are not certificates

### 3.1 Prefix reversals have collateral orientation

A prefix reversal reverses every block in the prefix. It therefore changes the
active endpoint of every such block, not only the two endpoints at the new
junction. A single legal flip can create or destroy linearly many local
endpoint compatibilities.

For a symbolic family, take pairwise value-disjoint blocks

```text
B_i = [a_i+1, a_i]
```

and singleton targets `x_i=a_i+2`, separated by filler values so that no
unintended target adjacency exists. A local endpoint graph can contain the
edge from the exposed end `a_i+1` to `x_i` for every `i`. Reversing one prefix
containing all `B_i` changes each exposed end to `a_i`, deleting every such
edge at once. The run counts are unchanged.

This is enough to kill any per-flip argument which assumes

```text
Delta C = O(1)
```

merely because one physical junction changes. The run potential is local at a
cut; an orientation-opportunity graph is not.

This family is a sound obstruction to the *raw endpoint count*. It is not yet
a theorem against every position-aware path cover, because a stronger cover
may refuse to count mutually unschedulable edges. That refusal is exactly the
guardedness introduced below.

### 3.2 Endpoint-disjoint does not mean prefix-compatible

Two candidate continuations can use disjoint endpoint values and still
conflict. Executing the deeper cut may reverse the shallower witness, swap its
near and far ends, or move its cut anchor through an elastic gap. Conversely,
executing the shallow witness first may consume the object which defined the
deeper cut.

The missing relation is not graph matching. It is a dependency order on
physical cut anchors under repeated reversals.

### 3.3 A maximum path cover can fall by a linear amount

Replacing matching by path cover does not solve the problem. A path edge says
that one merge can reveal the next useful endpoint. It does not say that a cut
needed by another path will not reverse an internal block of the first path.
The same prefix can intersect many paths. One physical reversal can therefore
break one edge on each path and reduce the cover by `Theta(n)`.

A bounded controller credit cannot absorb a positive-density loss of this
kind. Either the counted paths carry a preservation theorem or they are not
potential.

### 3.4 The domino ladder is the compulsory hostile test

For `k` anti-oriented dominoes, the recorded exact behavior is

```text
M = k-1,
F = 2k-3,
H = 1.
```

The ladder contains linearly many latent target relations, yet produces only
one saving relative to the classical two-flip baseline. Every deep fire
reverses the unresolved dominoes above it and re-poisons their orientation.
Any proposed continuation stock which assigns `Theta(k)` spendable units to
this state is false.

The corrected singleton-weighted theorem does not demand such units because
`s=0`. The ladder instead serves as the soundness test for custody and
preservation: a valid definition must not interpret latent block adjacencies as
independent saved restarts.

## 4. Guarded continuation certificates

The remedy is to count only continuation units which include their own
scheduling proof.

### 4.1 Stable states

A stable symbolic state is attachment-aware and strongly matched:

- every tracked token denotes one entire maximal cyclic run;
- every physical cut is the whole stack or a certified run boundary;
- direct attachment is distinguished from a positive gap;
- every target adjacency used by the controller is declared;
- every top reveal and accidental junction outcome is represented;
- zero-flip observations and refinements carry a separate finite rank.

This is the language already isolated by the cap-4 compilation and macro-option
referee notes. No blind cut through anonymous material is permitted.

### 4.2 One continuation unit

A continuation unit `W` consists of:

1. a strong-matching entry pattern;
2. a finite acyclic maneuver with complete adversarial outcomes;
3. branch-local cut anchors, not raw integer token positions;
4. a designated set of consumed singleton runs;
5. an integer saving

   ```text
   h(W) = 2*m(W) - f(W) >= 1,
   ```

   where `m(W)` is the run decrease and `f(W)` the physical flip count on
   every retained branch;
6. ordinary stable exits with exact endpoint and attachment maps.

A unit with `h(W)=q` may be split conceptually into `q` unit charges. Each unit
charge is assigned to one distinct singleton consumed by the maneuver. This
prevents a block-only orientation windfall from being counted toward the
singleton density in equation (2).

### 4.3 Endpoint custody

Each charged unit owns the endpoint occurrences and declared target edges which
make its saving possible. Two units may not independently own the same
occurrence. A child maneuver may transfer an endpoint to its parent, but that
transfer is explicit in the exit map.

If anonymization deletes a supporting endpoint name or edge, the unit is
voided immediately. No scalar promise survives the loss of its physical
witness.

### 4.4 Prefix compatibility

A finite family `C` of units is prefix-compatible when there is a dependency
DAG such that executing the units in postorder has the following property on
every adversarial branch:

- the next unit's entry pattern remains entailed;
- every cut anchor is still a certified boundary;
- every unexecuted unit retains its owned endpoints and declared edges, up to
  its recorded canonical map;
- no execution creates an unpriced split;
- the sum of realized savings is at least the sum of the unit labels.

This is the key strengthening over matching and path cover. The certificate is
not a set of tempting edges. It is a finite contingent schedule.

### 4.5 Guarded continuation rank

Define

```text
Gamma(pi) = maximum total h(W)
```

over all guarded prefix-compatible families available from `pi`. This is a
mathematical maximum, not yet an efficiently computable state feature.

The phase potential is

```text
Phi(pi) = 2*S(pi) + 2*B(pi) - Gamma(pi).
```

It should not be used by assuming a local Lipschitz bound on `Gamma`. Its role
is global: choose a maximizing certified family, execute that family, then use
the classical finish. Prefix compatibility guarantees that the selected
`Gamma` is actually collectible.

## 5. Sufficient theorem

### Guarded-density theorem

Assume constants `delta in [0,1]` and `K` such that every reduced pancake
stack `pi` with `s` singleton runs has a finite n-uniform guarded continuation
controller satisfying

```text
sum_W h(W) >= delta*s - K.             (3)
```

Assume all branches are never-break, all physical flips and outcomes are
independently verified, and all zero-flip actions terminate by a finite rank.
Then

```text
f(n) <= (2-delta)*n + O(1).
```

### Proof

Execute the certified family. If it performs `M_1` merges in `F_1` flips and
has total label `q`, prefix compatibility gives

```text
2*M_1 - F_1 >= q.
```

Finish the remaining runs by the classical at-most-two-flips-per-merge
procedure. Relative to using that procedure from the beginning, the family
has saved at least `q` flips. Hence

```text
F <= 2*(s+b-1) - q + O(1)
  <= 2*(s+b-1) - delta*s + K + O(1).
```

Equation (2) gives the result. QED.

### Record corollary

If equation (3) holds for

```text
delta = 4/11 + epsilon
```

with `epsilon>0`, then

```text
f(n) <= (18/11-epsilon)*n + O(1).
```

This is the exact place where the campaign currently stops.

## 6. Checks against the known walls

### P1

The audited P1 vector is

```text
(Delta B, Delta S, F) = (1,-5,6).
```

It performs four merges in six flips, so

```text
H = 8-6 = 2.
```

Its local singleton savings density is `2/5`, strictly above `4/11`. P1 is
therefore the positive atom a guarded certificate should recover. A complete
translation must exhibit two owned unit charges inside the six-flip option and
show their endpoint maps at the exit.

### P2

The audited P2 vector is

```text
(-2,-1,6).
```

It performs three merges in six flips, so `H=0`. No potential reweighting can
make the unchanged physical maneuver earn a continuation saving. A record
proof must either replace P2 or carry a unit through its boundary from earlier
work.

### The binding composite

The recurrent archive-level combination is

```text
2*P1 + P2:
K = 11 singleton eliminations,
M = 11 merges,
F = 18 flips,
H = 4.
```

Its density is exactly `4/11`. The guarded formulation makes the target
concrete: find one additional owned saving on a positive density of these
composites, or prove that the apparent P2 recurrence loses a required custody
bit.

### S4

The 184 archived S4 leaves have vector

```text
(0,-4,6).
```

Thus `M=4`, `H=2`, and local density `1/2`. Two S4 rounds plus one repair flip
have

```text
M=8,
F=13,
H=3,
H/K=3/8,
```

which proves `13/8` if the two rounds form a universally closed guarded
controller. In the present language, this asks for a cross-boundary custody map
which preserves one of the four local savings units through the reset.

### Domino ladder

The ladder has `s=0`, so the density theorem makes no claim. It nevertheless
kills any custody definition which counts every latent block relation. The
exact `H=1` behavior requires the guarded family to contain at most one net
collectible unit unless it also records the repair flips which cancel the
others.

### The six guarded blocks

The six Peczarski length-seven gadgets are:

```text
1,7,5,3,6,4,2,8
1,7,4,6,3,5,2,8
1,7,5,3,6,2,4,8
1,6,4,7,3,5,2,8
1,5,7,3,6,4,2,8
1,7,4,6,2,5,3,8
```

They are not a proof of failure for the guarded route. They are compulsory
entry tests. Their purpose is to prevent the density lemma from assuming that
every singleton immediately participates in a cheap continuation. A viable
proof may need a bounded opening maneuver or a finite exceptional mode before
the forest appears. Any opening cost must remain `O(1)` per entire sort or be
included in the branchwise savings ledger.

No hand inspection here establishes the needed forest on all six gadgets. They
remain explicit unresolved obligations.

## 7. The single missing lemma

The strongest useful form is:

### Singleton continuation-density lemma

There exist `epsilon>0`, `K`, a finite attachment-aware dispatch language, and
a finite family of parameterized guarded maneuver templates such that every
reduced stack with `s` singleton runs is dispatched to a prefix-compatible
continuation forest with

```text
sum h(W) >= (4/11+epsilon)*s - K.
```

Every template must satisfy:

1. exact strong-matching entry coverage;
2. certified-boundary cuts only;
3. complete accidental-merge, coincidence, empty-gap, and top-reveal outcomes;
4. unique singleton and endpoint custody;
5. a branchwise preservation map for every unexecuted unit;
6. a finite zero-action rank;
7. exact physical savings after full primitive expansion.

This is the statement a referee could accept. It is also where the idea may
die. Matching theory alone does not prove item 5, and the known collateral
orientation examples attack it directly.

A weaker but more realistic sufficient target is a finite batch controller:
find bounded `K_0,H_0` with

```text
11*H_0 - 4*K_0 > 0
```

which consumes at least `K_0` singleton runs and returns to its own guarded
interface on every branch. The S4 target `(K_0,H_0)=(8,3)` is the smallest
current candidate.

## 8. Current judgment

What has been killed:

- raw ready-pair counts;
- maximum endpoint matching without a schedule;
- maximum path cover without collateral-preservation proof;
- any density statement measured against all runs rather than singleton runs;
- any claim that bounded credits repair a linear opportunity loss.

What survives:

- a nonadditive continuation potential whose units are explicit maneuver
  certificates;
- the exact singleton-weighted coefficient theorem;
- P1 and S4 as positive local atoms;
- one precise missing preservation-and-density lemma.

Subjective odds, not measured probabilities:

- the unguarded matching/path-cover potential proves anything below `18/11`:
  below 1%;
- a finite guarded S4 controller reaches `13/8`: 10-15%;
- some guarded batch has positive record surplus: 25%;
- a global singleton continuation-density theorem exists in a compact
  human-readable form: 10%.

The next mathematical move is not to optimize coefficients. It is to formalize
one S4 or P1 option with endpoint custody, compose two copies, and identify the
first branch where prefix compatibility fails. A clean failure would name the
missing state bit. A closed pair would be the first genuinely new maneuver
family in the campaign.