# Near-record facet and the exact P2-density theorem

## Status

This note identifies the mathematics created by the updated target

```text
(A,B,C) = (1799,2395,1100),
```

where a macro with vector `(Delta B, Delta S, F)` pays when

```text
B*Delta B + A*Delta S + C*F <= 0.
```

It proves that the complete archived `18/11` controller enters a stable regime
with exactly 308 deficient leaf templates carrying 309 copies of one primitive
P2 defect. It also proves the exact cycle-density condition needed to amortize
those defects.

This is a reduction theorem, not a new upper bound. A universal result still
requires the exact successor graph, physical option replay, complete outcomes,
bounded credits, and termination.

## 1. The updated weights are one point on a single facet

For an integer `m>=1`, define

```text
A_m = 18m-1,
B_m = 24m-5,
C_m = 11m.
```

Then

```text
A_m/C_m = 18/11 - 1/(11m),
B_m - 5A_m + 6C_m = 0.
```

The second identity keeps the published P1 vector tight. Two previously used
weight triples are the same family:

```text
m=8:   (143,187,88) = 11*(13,17,8),
m=100: (1799,2395,1100).
```

Thus the change from `13/8` to `1799/1100` is not a change of proof geometry.
It changes the required frequency of one saved flip from one per eight P2
units to one per one hundred P2 units.

## 2. Exact slack transform

For a leaf vector, write

```text
N_18 = 24*Delta B + 18*Delta S + 11F
```

for the published score, so `N_18<=0`. Define the exposure

```text
R = -Delta S - 5*Delta B.
```

The score at the `m`th target is exactly

```text
N_m = m*N_18 + R.                                  (1)
```

Equivalently, if `L=-N_18` is published surplus, then target slack is

```text
-L_m_score = mL-R.                                 (2)
```

This identity is the correct coordinate system for all near-record weights.
It separates reusable published surplus `L` from the new obstruction `R`.

## 3. Stable near-record regime

Every ordinary archived transition is one of four verified forms. Its exposure
increment is:

| transition | `-Delta S-5 Delta B` |
|---|---:|
| flip only | 0 |
| singleton-singleton contraction | -3 |
| singleton-block contraction | 1 |
| block-block contraction | 5 |

Therefore a physical macro of `F` flips has

```text
R <= 5F.
```

The archive has `F<=12`, so `R<=60`. Every strict published leaf has
`N_18<=-1`; by (1),

```text
N_m <= -m+60.
```

Hence:

> For every `m>=60`, every strict-surplus physical leaf in the published tree
> still pays. The typed induction leaf also pays separately.

At `m=100`, every strict physical leaf has at least 40 units of target slack.
Consequently the deficient set is determined entirely by the 558 published
zero-slack leaves.

## 4. Exact deficient corpus

The independently retained tight-leaf census contains only four vectors:

| family | `(Delta B,Delta S,F)` | leaves | P2 units | score at every `m` |
|---|---:|---:|---:|---:|
| P1 | `(1,-5,6)` | 250 | 0 | 0 |
| P2 | `(-2,-1,6)` | 302 | 1 | 11 |
| P1+P2 | `(-1,-6,12)` | 5 | 1 | 11 |
| 2P2 | `(-4,-2,12)` | 1 | 2 | 22 |

Therefore, throughout the stable regime `m>=60`:

```text
failing leaf templates = 302+5+1 = 308,
P2 defect units        = 302+5+2 = 309.
```

The 250 P1 leaves remain exactly tight. Every other archived leaf pays.
The updated target does not require rediscovering a large and changing failure
corpus. It requires controlling one repeated P2 defect on a fixed corpus.

## 5. Why one saved flip per hundred P2 units is exact

A five-flip replacement with the same P2 progress has vector

```text
(-2,-1,5).
```

At target `m`, its score is

```text
11-11m = -11(m-1).
```

For `m=100` this is `-1089`, exactly the amount needed to pay 99 ordinary P2
scores of `+11`. Counting the improved P2 itself, one saved flip pays one block
of 100 P2 defect units.

The corresponding target-tight supercell is

```text
200 P1 cells + 100 P2 cells - one flip
    = (Delta B,Delta S,F)
    = (0,-1100,1799).
```

More generally,

```text
2m P1 cells + m P2 cells - one flip
    = (0,-11m,18m-1),
```

which directly yields `(18m-1)/(11m)`.

The retained seven-flip vector

```text
Q7 = (-1,-3,7)
```

has score `8-m`. At `m=100` it contributes 92 units of surplus, enough to pay
eight ordinary P2 defects with four units left.

## 6. Exact finite-controller theorem

Consider a finite recurrent mode graph. For an edge let:

- `D` be its number of P2 defect units;
- `F` be the number of saved flips relative to the tight P1/P2 baseline;
- `Q` be the number of Q7 options used.

Ignoring additional strict surplus, its score at `m=100` is

```text
11D - 1100F - 92Q.                                 (3)
```

The following are equivalent:

1. every directed cycle has nonpositive total score in (3);
2. there is a bounded integer credit `q` on modes such that every edge
   `u -> v` satisfies

   ```text
   score(u,v) + q(v) - q(u) <= 0;
   ```

3. the graph has no positive cycle under the edge score (3).

This is the standard difference-constraints theorem. Summing the edge
inequalities telescopes the credits, so only an additive constant remains.
Termination of zero-flip refinements is a separate rank obligation.

Without Q7 edges, the condition reduces exactly to

```text
D <= 100F
```

on every cycle. It is a cycle-density statement, not a requirement that every
P2 leaf have an immediately paying replacement.

## 7. Stronger cycle-ratio formulation

For any option edge retain the pair

```text
L = -N_18,
R = -Delta S - 5*Delta B.
```

On a cycle `C`, target slack is

```text
m*L(C)-R(C).
```

A finite controller supports the one-sided near-record search precisely after
the published controller remains feasible. The complete gates are:

- no cycle has `L(C)<0`;
- no cycle has `L(C)=0` and `R(C)>0`; and
- `m` is at least

  ```text
  m_* = max_C R(C)/L(C)
  ```

  over cycles with `L(C)>0` and `R(C)>0`.

The first gate matters: a negative-`L` cycle gets worse as `m` increases and is
not covered by the maximum positive ratio. More generally it would impose an
upper bound on `m`, but this pipeline rejects it because the candidate
controller must retain the already proved `18/11` baseline.

After that baseline gate, the correct optimization target is the maximum
recurrent cycle ratio. The weights should be derived from the controller's
exact `m_*`; they should not be selected first and followed by independent leaf
searches.

For the current target, the theorem to prove is simply

```text
m_* <= 100.
```

A cycle with ratio greater than 100 is an exact obstruction to the current
option set. A certificate with ratio below 100 automatically proves a stronger
coefficient on the same facet.

## 8. A rank-99 sufficient theorem

There is a particularly simple sufficient certificate when the improved edges
are five-flip P2 options. Call an edge **ready** when it carries exactly one P2
defect unit and saves one flip. All other deficient edges are **slow**.

Assume a finite mode controller has a rank

```text
r : modes -> {0,1,...,99}
```

such that every slow edge with `D` P2 defect units satisfies

```text
r(after) <= r(before)-D,
```

while a ready edge may reset the rank arbitrarily. Then every directed cycle
with `F` ready edges has

```text
D <= 100F.
```

Proof: cut the cycle immediately after each ready edge. Before the next ready
edge, the rank can fall by at most 99, so that segment contains at most 99 slow
defect units. The ready edge itself carries one defect unit. Summing the
segments gives at most 100 defects per saved flip. Equation (3) is therefore
nonpositive on every cycle. QED.

This converts the current target into a concrete structural lemma:

> Preserve enough attachment information that a five-flip ready P2 must occur
> before 100 slow P2 defect units can recur.

The controller may contain far more than 100 modes. Only the debt rank needs
height 99. Q7 and other strict-surplus options can weaken this requirement via
the full inequality `11D <= 1100F+92Q`.

## 9. The quotient is part of the theorem

The 308 leaf templates are a coverage corpus, not the correct recurrent state
space. A proof should quotient them into a much smaller attachment-aware mode
graph. That quotient is sound only if it is a controller congruence.

Let `pi` map full symbolic states to finite modes. For every mode, the selected
option must satisfy all of the following uniformly over the entire fibre:

1. the option's entry pattern is entailed, without choosing a hidden leaf;
2. every physical and zero-flip refinement outcome is represented;
3. every quotient edge score upper-bounds the corresponding concrete score;
4. every successor is mapped to its actual next mode; and
5. every zero-flip transition decreases a separate termination rank.

If these conditions hold, any bounded credit certificate on the quotient lifts
to the full symbolic controller: substitute the mode credit `q(pi(state))` into
each concrete edge inequality. The upper-bound property makes every concrete
inequality no harder than its quotient inequality, and the credits telescope.

This congruence condition is the protection against the failed context shortcut
where canonicalization discarded a leading positional gap. Two states may be
merged only after proving that the selected option and all adversarial
successors agree at the retained interface.

The likely minimal mode signature is not a leaf name. It is the information
needed to decide whether the next P2 is ready:

```text
raw versus anchored P2 exit,
identity and orientation of the run parked above the final singleton target,
attachment class of that target,
one unused target relation,
and the bounded controller phase.
```

The exact signature must be discovered from replayed outcomes rather than
assumed.

The attachment-renewal workspace now records the raw material for that test.
It assigns exact `(L,R)` coordinates to all 558 tight exits, preserves all
44,288 empty/positive gap interpretations, and enumerates three distinct
top-reveal outcomes for each of the 491 leading-gap exits. Its independent
verifier keeps the ratio gate closed. No workspace route becomes a quotient
edge merely because its final-line shape looks compatible with an entry.
The retained 352 first-two-role checks are regression data only. The bounded
all-role replacement keeps validated bonds atomic and checks every observed
anchor-preserving ordering. All reconstructed coordinates discharge, and the
constructed endpoint-role audit closes the multi-letter coverage schema. The
archived macro audit also lifts all 15,915 cuts to maximal-run boundaries. The
4,698 spectator-sensitive transitions expand into 67,136 junction branches;
near-target accounting immediately closes 16,326 merges and retains 15,307
carried merges across 3,701 transitions. Single-bond suffix replay closes
14,231 more and isolates 1,076 later-cut splits. Split erasure closes all of
them: 905 stop early, 150 return to paying leaves, and 21 return to the existing
P2-family deficit. A local bond-coupling proof also dominates arbitrary nested
merges by the archived macro score. The coverage side is now executable
downstream: 4,397 typed zero-flip edges resolve all single-letter and
joint-class cells without entering the induction leaf. The independently
derived nine-case classifier also gives all 1,540 top-reveal outcomes a sound
universal-root successor. Exact refined attachment-mode successors remain
open.

The intermediate nine-root-case quotient has now been exhausted. It expands
the 2,295 physical leaves into 18,264 sound target edges. More importantly,
two of its deficient P2 self-loops are visibly exact: `3-3a-o` and `3-3h-j`
both return case 3 to case 3 with `(L,R)=(0,11)`. Root case by itself cannot
carry the required credit. The next quotient must split those case-3
attachment situations or supply a paying replacement action.

Both exact loops now have such replacements. Cuts `(10,11)` for `3-3a-o` and
`(8,9)` for `3-3h-j` each give `(-1,0,2)`, so `(L,R)=(2,5)` and the target gain
is 195. The first-cut gap spectator cannot be split by the second cut and any
extra merge only adds credit. With those edges replaced, all 274 visibly exact
targets have maximum ratio 8 and independently verified candidate coefficient
`1079/660`. The full conservative graph still rejects on 18,006 hidden target
edges. That distinction is the current proof boundary.

## 10. What mathematics is next

The next object should have two layers.

### Layer A: exact deficient corpus

Use the 308 templates, retaining P2 multiplicity for the five `P1+P2` leaves
and the single `2P2` leaf, as exhaustive tests for an attachment-mode quotient.
Import:

1. the incumbent tight continuation;
2. every independently replayed five-flip P2 replacement;
3. the two retained seven-flip Q7 replacements;
4. compound return options that preserve learned attachment information; and
5. every adversarial successor, including coincidences and empty gaps.

### Layer B: quotient and ratio certificate

Construct the smallest verified controller congruence, then compute its exact
maximum cycle ratio `m_*`. The first acceptance gates are:

```text
no cycle with L<0,
no cycle with L=0<R,
m_* <= 100,
zero-flip graph ranked.
```

The first mathematical target is not a deeper isolated sort for `8-1b-p`, the
only retained depth-eight obstruction in the nine-row probe. It is its return
map:

> Every recurrent return through the unresolved interface must either reach a
> ready or Q7 edge before exceeding the target debt budget, accumulate other
> published surplus with `R/L<=100`, or enter a verified paying exit.

The search should emit one of two proof objects:

- a congruence, bounded credits, and a termination rank proving every cycle has
  ratio at most 100; or
- a concrete positive cycle proving that the current option language cannot
  establish the target.

This is smaller than replacing all 308 leaves independently, safer than merging
states by visual similarity, and stronger than fixed-size permutation evidence.

## 11. Reproduction

```sh
python3 src/verify_near_record_facet.py \
  data/published_18_11_certificate.txt.gz \
  --m 100 \
  --json-out /tmp/near_record_facet.json \
  --failing-out /tmp/near_record_failing_308.tsv

# Compile the coarsest sound complete quotient. It intentionally returns
# every physical macro to one universal root mode.
python3 src/compile_published_ratio_graph.py \
  --graph-out /tmp/published_ratio_graph.tsv \
  --summary-out /tmp/published_ratio_graph_summary.json

# Expected exit status: 2. The one-root graph contains a zero-surplus
# positive-exposure obstruction.
python3 src/verify_near_record_facet.py \
  --ratio-graph /tmp/published_ratio_graph.tsv \
  --json-out /tmp/near_record_ratio_proof.json

python3 src/verify_near_record_ratio_proof.py \
  /tmp/published_ratio_graph.tsv \
  /tmp/near_record_ratio_proof.json

# Compile the full attachment-refinement workspace and regenerate its
# 558 exits and 44,288 gap assignments independently.
PYTHONHASHSEED=0 python3 src/compile_attachment_controller.py \
  --bundle-out /tmp/attachment_controller.json
PYTHONHASHSEED=0 python3 src/verify_attachment_controller.py \
  /tmp/attachment_controller.json

python3 -m pytest -q \
  tests/test_attachment_controller.py \
  tests/test_published_ratio_graph.py \
  tests/test_near_record_facet.py \
  tests/test_near_record_ratio_proof.py \
  tests/test_published_certificate.py
```

The independent verifier accepts the obstruction. This rejects the one-root
quotient only. Replace the compiled graph with a complete attachment-aware
quotient to test a real refinement.
