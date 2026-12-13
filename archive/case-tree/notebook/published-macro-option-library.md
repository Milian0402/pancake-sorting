# The audited 2009 tree as a macro-option library

2026-08-18. Design only. No solver or verifier was
run for this entry.

## Verdict first

The proposed hybrid is sound and useful only after one correction to the raw
idea.

The 2,296 archived entries cannot be offered as 2,296 ordinary one-step game
actions from a coarse state. That would let the solver select a leaf using
hidden information and would discard off-script outcomes inside the sequence.
The safe object is a **verified option DAG**:

- a finite, fixed internal policy;
- zero-flip audited refinements where the adversary selects the matching cell;
- physical prefix flips derived through the base reveal semantics;
- every semantic outcome retained;
- branch-specific exits and accumulated transition vectors;
- exact composition of internal and outer energy credits.

At leaf-level granularity the archive supplies 2,295 physical sequence
templates and one separate induction rule. The unique `9-1c-p` star entry is
not a zero-flip physical macro and must never be exposed as one.

Once compiled, a length-10 to length-12 option can be consumed by the outer
solver as one action without trusting the summary. The independent verifier
expands it back to primitive actions and checks every branch. This gives the
search the intended effective depth while preserving the three-layer standard.

The design survives hostile mathematical review in this refined form. It is
infrastructure, not by itself a record improvement. The original P1/P2 critical
cycles remain available and pin 18/11 unless a new action changes every binding
cycle or the richer state prevents those self-successions.

Subjective odds:

- the option compiler can replay most or all 2,295 physical sequences under
  strong reveal semantics: 65%;
- the complete controller, including dispatch, surplus exits, and induction,
  reproduces 18/11 parity in the reveal framework: 55%;
- the old options alone beat 18/11: 5%;
- old options used as scaffolding for new reveal actions materially improve the
  chance of finding a below-record certificate: 30%.

These are judgments, not measured probabilities.

## 1. What the archive actually gives

The audited artifact gives three distinct kinds of evidence.

1. **Leaf sequence arithmetic.** There are 2,296 entries and 15,915 physical
   transitions. The longest sequence has 12 flips. Each ordinary entry records
   a symbolic initial state, a prescribed sequence of prefix reversals and
   local contractions, a final state, and

   ```text
   (Delta B, Delta S, F),
   ```

   where `Delta` means final count minus initial count and `F` is the number of
   flips.
2. **A finite dispatch tree.** The leaf names reconstruct 131 internal nodes.
   Their children are exhaustive positional and shape cells for located
   elements, including coincidence, fusion, and fine attachment classes.
3. **Non-leaf discharges.** Some successor classes are covered by verified
   surplus arithmetic rather than an explicit deeper table. The unique star
   branch invokes induction rather than a physical sequence.

These must remain distinct in the macro representation. A list of leaf costs
alone is not the published proof.

At arbitrary weights `(A,B,c)`, an ordinary archived path with vector
`(Delta B, Delta S, F)` has game weight

```text
w = -B * Delta B - A * Delta S - c * F.
```

This is potential drop minus flip cost. The archived 18/11 score check

```text
24 * Delta B + 18 * Delta S + 11 * F <= 0
```

is exactly `w >= 0` at `(A,B,c)=(18,24,11)`.

The reusable library must retain the vector, not only the scalar 18/11 score.
Otherwise it cannot be reweighted at 13/8, 8/5, or any other target.

## 2. Option semantics

### Definition

A macro option `O` from outer state `s` is a finite rooted directed acyclic
graph. Every internal node is one of:

- a fixed physical reveal-game action;
- a fixed audited zero-flip refinement;
- a deterministic bookkeeping node such as canonical renaming.

At a physical or refinement node, the option retains every adversarial outcome.
The option controller fixes the next action separately at each outcome node.
Leaves are labelled by outer exit states or by a separately typed induction
exit.

The option is one strategy choice at `s`: choose to run this fixed controller.
The adversary still selects every outcome inside it. The solver is not allowed
to choose a leaf.

For a root-to-leaf path `p`, let

```text
W(p) = sum of primitive edge weights on p.
```

For each ordinary outer exit `t`, define the summary weight

```text
bar_w_O(s,t) = min { W(p) : p exits at t }.
```

If several paths reach the same canonical exit, the adversary receives the
worst accumulated weight. This is the same conservative deduplication rule as
for primitive game actions.

A reusable option should also retain the nondominated path vectors. Write a
path as

```text
(gS, gB, F) = (-Delta S, -Delta B, flips).
```

One vector dominates another if it has at least as much singleton gain, at
least as much block gain, and no more flips. Only nondominated vectors need be
stored. Scalar minimization is then performed after `(A,B,c)` is chosen.

### Why a DAG, not an opaque macro

The archive sequence is deterministic only under its fully refined symbolic
precondition. When replayed against a richer source state, a scripted flip may
have additional semantic outcomes:

- an unexpected merge at the landing junction;
- a coincidence with an extra tracked endpoint;
- a gap becoming empty;
- a fresh top singleton or block;
- a spanning closure;
- a source spectator moving into a different attachment class.

An extra merge may be favorable arithmetically but can invalidate every later
scripted cut. It cannot be silently ignored. The option DAG continues the
archive script only on branches that match the next archived state. Every other
branch exits immediately to the outer game, unless a separately verified
suffix applies there.

This rule turns accidental structure into genuine optionality without assuming
that it is harmless.

## 3. Exact macro-credit composition

Treating ten flips as one edge is sound only if the hidden internal debt is
recoverable. The following lemma is the required condition.

### Macro substitution lemma

Let `O` be a finite option DAG rooted at `r`. Every primitive edge `e=(v,u)` has
weight `w(e)`. Every leaf `l` maps to an outer state `tau(l)` with outer credit
`q(tau(l))`.

The following are equivalent.

1. The summary inequalities hold:

   ```text
   bar_w_O(r,t) + q(r) - q(t) >= 0
   ```

   for every ordinary exit `t`.
2. The option can be expanded by assigning a nonnegative internal credit
   `Q(v)` so every primitive edge satisfies

   ```text
   w(v,u) + Q(v) - Q(u) >= 0,
   ```

   with `Q(l)=q(tau(l))` at ordinary leaves and `Q(r)<=q(r)`.

Proof, `2 => 1`: sum the primitive inequalities along any root-to-leaf path.
The internal credits telescope, giving

```text
W(p) + Q(r) - q(tau(l)) >= 0.
```

Use `Q(r)<=q(r)` and minimize over paths to the same exit.

Proof, `1 => 2`: for each internal node define

```text
Q(v) = max over paths p from v to a leaf l of
       [q(tau(l)) - W(p)].
```

Then extending any path from `u` by the edge `(v,u)` gives

```text
Q(v) >= Q(u) - w(v,u),
```

which is the primitive edge inequality. At the root, the summary inequalities
say `Q(r)<=q(r)`. Raising the root credit to `q(r)` only makes its outgoing
inequalities easier. QED.

This lemma is exact. It means the outer solver may use one summary edge while
the independent verifier reconstructs a valid credit at every hidden internal
node. No checker relaxation and no unpriced transient debt are needed.

For a zero-flip option, energy inequalities alone do not prove termination.
Such an option must strictly decrease the separate zero-action rank. Ordinary
published macros contain physical flips and are finite. Dispatch-only and
induction nodes need explicit rank treatment.

## 4. Entry conditions and embeddings

An option template is available only when its archived precondition is entailed
by the current outer state.

A sound entry embedding must prove all of the following.

1. **Injective endpoint placement.** Every archived letter maps to one concrete
   source endpoint occurrence. Distinct letters remain distinct.
2. **Target adjacency.** Every consecutive-letter or declared bond relation in
   the archive maps to a source block interior or a declared target edge.
3. **Oriented run shape.** Singleton, left block-end, right block-end, and fused
   anonymous-end forms map to source runs with the same exposed orientation.
4. **Positional order.** Archived objects occur in source order. An archived
   underscore maps to an elastic sequence of zero or more source objects only
   where the audited cell permits that elasticity.
5. **Fine attachment.** A direct attachment in the archived cell maps to direct
   positional attachment. A gapped placement may not be used to satisfy it.
6. **Cut addressability.** Every archived cut marker resolves to a certified
   source object boundary on every matching reality. A cut inside an elastic
   underscore invalidates the option.
7. **Spectator preservation.** Source tokens and edges not selected by the
   template remain present. Every scripted prefix reversal physically moves and
   reverses those spectators. They cannot be projected away.
8. **No hidden oracle.** If the source does not already entail a required leaf
   fact, the option must reach it through an exhaustive refinement node. The
   outer solver cannot select the leaf directly.

The embedding should be stored as a map to endpoint occurrences and stable
positional anchors, not as raw token indexes after canonicalization. Otherwise
a coincidence or an empty gap can renumber tokens and redirect a later cut.

The safest cut label is a branch-local boundary role such as

```text
immediately above mapped object J
immediately below mapped object B~C
whole stack.
```

The verifier resolves that role after each preceding transition.

## 5. Compiling one archived sequence

For an ordinary leaf `L`, compilation proceeds conceptually as follows.

### Step 1: translate the precondition

Use the audited leaf parser and tree reconstruction to produce an entry pattern
in the attachment-aware reveal language. The generator may reuse the audit's
translation, but the independent macro verifier must derive the entry meaning
from the archive separately.

### Step 2: instantiate an entry embedding

Match the entry pattern into an outer state. Carry every extra source token,
gap, and target edge as spectator structure.

### Step 3: replay each prescribed cut semantically

At scripted step `i`:

1. resolve the cut role to a certified boundary in every current branch;
2. derive the complete primitive reveal-game outcome set;
3. compute branch-specific typed drop and one flip of cost;
4. compare each branch with the next archived symbolic state under the current
   embedding.

Branches matching the archive continue to step `i+1`. All other branches
become ordinary outer exits unless a separately verified continuation is
selected.

The archive's own local replacement check remains a control. It is not the
semantic outcome generator.

### Step 4: restore an outer stable state

At the final scripted state, resolve any top gap, restore strong matching, carry
spectators, canonicalize, and emit every exit with its accumulated vector.
The option is invalid if a branch ends without a top anchor or with an
unresolved cut identity.

### Step 5: summarize and prove internal credits

Compute branch minima or nondominated vectors per canonical exit. The
independent verifier expands the option and reconstructs `Q(v)` by the macro
substitution lemma.

This precomputation is the source of the effective search depth. The outer
solver sees one option. The verifier still sees all ten to twelve flips.

## 6. Compiling the 131-node dispatch controller

The leaf preconditions are not available for free. The reconstructed dispatch
tree supplies a finite controller that obtains them.

A dispatch node is a zero-flip **refine** action whose outcomes are the audited
fine cells for the located element or elements. The adversary selects the cell
matching the concrete stack. A child may:

- place an element in one of the positional gaps;
- classify it as singleton, left block-end, or right block-end;
- fuse it to an existing anonymous block end;
- identify it with an already tracked occurrence and collapse a gap;
- route to a verified surplus-successor discharge.

The complete grid, coincidence legality, attachment dimension, elastic gap
witnesses, and subtree witnesses are already audited. The macro verifier still
needs to translate each cell into the reveal strong-matching language and check
that the child outcomes form an exhaustive partition of the parent matching
set.

A native `refine:node_id` action is sound in an upper-bound proof. Pancake
sorting strategies know the input permutation; logical inspection costs no
flips. Its use is safe because the solver chooses the controller before the
adversary chooses the branch. It would be unsafe to expose each child as a
separate strategy action.

Where a dispatch node is exactly an existing reveal-game endpoint observation,
the compiler may lower it to that primitive. Where it is a more compound
finite case split, the action remains library-scoped and is checked against the
audited grid.

The zero-action rank can be the remaining dispatch depth. The reconstructed tree
has finite depth, so no refine cycle exists.

### Surplus successors

The published controller does not breadth-expand every successor. Deficient
successors route into the deep `(x-1)`, `(x-3)`, `(x-8)`, and `(x-9)` families.
Surplus successors are discharged by verified arithmetic.

A complete root option must represent those branches explicitly as arithmetic
exits with their exact transition vectors and successor states. It must not
pretend that the 2,296 leaf names alone are an exhaustive outcome list.

## 7. The star branch is not a macro action

`9-1c-p` is the unique star entry. The archive records

```text
F = 0,
Delta S = -1,
Delta B = 0.
```

The star is a recursive induction deletion. It is not a physical transition
that removes a singleton from a fixed-n stack for free.

The library therefore has

```text
2,295 physical sequence templates
1 typed induction rule.
```

The induction rule may be enabled only after a dedicated verifier checks:

1. a concrete reduction from every matching n-stack to the declared smaller
   instance;
2. strict decrease of the induction size;
3. a lifting argument from a sort of the smaller instance to a sort of the
   original instance with the declared overhead;
4. compatibility of its potential vector with the outer induction inequality.

Until that verifier exists, root options reaching the star branch are
incomplete and cannot prove full 18/11 coverage. Treating the star score as an
ordinary zero-flip edge would create a free linear potential source.

## 8. Hybrid use, not merely historical replay

The library should expose three levels of option.

### 8.1 Full leaf options

Run one archived sequence from its fully refined leaf precondition to its
ordinary exits. These provide the advertised effective depth.

### 8.2 Controller options

Enter at an audited internal node, run its fixed refinement subtree, then run
the selected leaf sequence. These prevent hidden-information leaf selection and
can reproduce larger pieces of the 2009 strategy as one option.

### 8.3 Splice options

Every one of the 15,915 archived intermediate transitions is a possible splice
point.

- A prefix option lets the solver follow the champion for several flips and
  then leave for a new primitive action.
- A suffix option lets a newly discovered state rejoin a verified champion
  continuation.

The safe library does not need to expose every fragment initially. Start with
full leaves and only add prefixes or suffixes whose states lie in the exact
critical SCC returned by the clean cycle oracle. This keeps the hybrid focused
on the 558 tight leaves, especially the P1/P2 core.

A splice entry receives the same embedding and outcome treatment as a full
leaf. It cannot assume that arriving at a visually similar archived string
also recreates its hidden cut addresses or attachment facts.

## 9. Why the old library alone almost certainly cannot win

The audited tree's tight recurrence is not a search accident. Its P1 and P2
vectors satisfy

```text
P1: (Delta B, Delta S, F) = ( 1, -5, 6)
P2: (Delta B, Delta S, F) = (-2, -1, 6).
```

At general weights their tight-cycle conditions are

```text
5A - B >= 6c
A + 2B >= 6c.
```

Twice the first plus the second gives

```text
11A >= 18c.
```

If the macro library merely reconstructs the same self-successions, its exact
fixed-policy optimum is still 18/11. Atomicizing the paths cannot alter a cycle
sum. The macro substitution lemma guarantees that there is no hidden internal
credit trick.

A below-record result therefore needs at least one of:

- a new option replacing an edge on every binding recurrent cycle;
- richer exit state that proves the apparent P1/P2 self-loop cannot actually
  repeat;
- a splice where a primitive reveal action carries parked information across
  the old anonymous boundary;
- a different accounting feature that is concrete, unbounded in useful
  content, and independently verified. Bounded abstract features do not count,
  by the vacuity lemma.

The macro library's value is that the solver can reach and traverse the
champion-scale state region without rediscovering 6 to 12 flips of known work.
It makes the remaining local replacement problem visible at effective depth.

## 10. Required verification layers

The existing audit is prerequisite evidence. It does not replace any layer of
the new option pipeline.

### Layer 1: option generator and outer solver

- translate archived patterns;
- instantiate embeddings;
- expand each scripted flip through base semantics;
- emit branch-specific vectors and exits;
- summarize options;
- let the energy solver combine primitive and macro actions.

The generator may cache aggressively. Its output is not trusted.

### Layer 2: independent macro verifier

For every retained option, independently:

- parse the source archive bytes and pin their hash;
- rederive the entry pattern and cut roles;
- verify the source-state embedding;
- enumerate every primitive action outcome;
- check every on-script continuation and off-script exit;
- recompute every `(Delta S, Delta B, F)` vector;
- recompute per-exit minima or nondominated frontiers;
- reconstruct internal credits from the outer certificate;
- check dispatch partition coverage and rank;
- reject ordinary use of the star branch.

The verifier must not import the option generator's transition function.

### Layer 3: concrete option model checker

For all compatible permutations through the chosen small-n horizon:

- identify the actual dispatch branch;
- execute every physical prefix reversal;
- assert each concrete state belongs to the declared semantic outcome;
- recompute maximal runs and potential after every flip;
- assert the accumulated macro vector and final exit;
- assert the outer flip budget.

It should deliberately generate witnesses with empty elastic gaps, positive
gaps, fused endpoints, accidental merges, and extra spectators. These are the
cases an opaque archived replay does not test.

No option contributes to a record claim until all three layers close.

## 11. Hostile implementation contract

A retained option artifact should contain enough information to be verified
without rerunning search. At minimum:

```text
option id and source archive id
kind: physical, controller, splice, or induction
entry pattern and stable-anchor embedding schema
internal node list
one chosen primitive/refine action per internal node
all branch edges with primitive vector and tag
ordinary exits with canonical states
induction exits separately typed
per-exit nondominated vector frontier
source and generated artifact hashes.
```

The summary consumed by the solver is a projection of this artifact, not the
proof object itself.

Sequential canonicalization must preserve branch-local endpoint and cut
anchors. A raw integer token index is insufficient after coincidence, fusion,
or gap collapse.

The outer certificate should record the selected option ID and exit row just as
it records a primitive action and outcome. The independent verifier then
expands only the options reachable under the final policy, not the entire
library.

## 12. Go and kill gates

The macro-library design earns implementation only in the following order.

1. **Semantic leaf gate.** Compile a representative ordinary leaf containing
   gaps, a block-block contraction, and an off-script accidental merge. Every
   branch must replay independently.
2. **Credit-composition gate.** Forge one summary with insufficient internal
   credit and require the independent verifier to reject it. Then verify the
   correct summary through the substitution construction.
3. **Attachment gate.** The same coarse skeleton in attached and gapped
   realities must produce different branches where the audited fine cell says
   so.
4. **Star negative control.** An ordinary action encoded from `9-1c-p` must be
   rejected.
5. **Small subtree gate.** Compile one complete audited dispatch subtree,
   including coincidence and a surplus arithmetic exit.
6. **Parity gate.** Only after the above, attempt a full 18/11 controller
   replay. A failure is informative translation evidence, not permission to
   weaken matching.
7. **Hybrid gate.** Run the clean critical-cycle oracle on the verified option
   policy. Add primitive or splice alternatives only in its binding SCCs.
8. **Record gate.** A coefficient below 18/11 counts only after the ordinary
   independent verifier and concrete model checker expand every selected
   option.

## 13. Campaign conclusion

The safe macro hybrid can be summarized in one line:

```text
preverified finite contingent policies may be summarized as adversarial option
edges exactly when every internal branch and its energy debt remains
recoverable by expansion.
```

The 2009 archive is unusually suitable because its sequences are short, its
leaf arithmetic is pinned, its dispatch tree has been reconstructed, and its
coverage cells are audited. The remaining work is semantic translation into
strong matching, not rediscovery of the flip sequences.

The raw version, 2,296 actions with known scalar costs, is unsound. The refined
version, 2,295 physical option DAGs plus one separately verified induction rule,
is mathematically clean and should let the solver operate at champion-scale
effective depth without asking any checker to trust an opaque macro.
