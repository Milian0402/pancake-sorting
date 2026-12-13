# Fastest known general pancake-sorting route

## Current algorithm frontier

For ordinary pancake sorting with prefix reversals only, the fastest published
general upper bound remains

```text
f(n) <= 18n/11 + O(1).
```

Chitturi, Fahle, Meng and Sudborough obtained this bound in 2009 using a
Gates-Papadimitriou-style symbolic case controller. The repository stores the
authors' 2,296-case artifact and independently verifies its leaf arithmetic,
reconstructed leaf actions and a constructed endpoint-role coverage language.
The concrete nine-case root decision and universal exit redispatch are now
independently proved. Complete execution is still open at finer attachment
congruence, induction and termination. Coverage-route actions and carried
spectators have separate checked closures.

Two nearby results must not be conflated with this general algorithm:

- `15n/14 + O(1)` is the lower-bound scale. Amano attains it on the
  Heydari-Sudborough extremal family, not on every permutation.
- Hunter's `3n/2 + O(1)` theorem allows both prefix and suffix reversals. It is a
  different operation model.

The fastest *published general prefix-only* route is therefore still the
`18/11` controller. This repository independently verifies its leaf arithmetic,
structural reconstruction and constructed case split, not yet its complete
concrete execution. The
strongest research target is the issue #20 `15/14` potential, but its
arbitrary-state dispatch theorem is open.

## What was missing in this repository

Before this change, the repository had:

- a byte-exact parser and verifier for all 2,296 archived leaves;
- a reconstruction of the 131 internal dispatch nodes;
- a passing forward audit and a fail-closed, complete coverage audit; and
- extensive work on possible below-record replacements.

It did not expose those pieces as one machine-readable algorithm object. A
consumer had to infer which files jointly represented the fastest known
controller, and it was easy to make the unsound move of treating all 2,296
leaves as freely selectable actions.

`src/compile_published_controller.py` compiles the explicit archived leaves
and reconstructed dispatch ancestry into one structural bundle with:

```text
1 synthetic root
9 Gates-Papadimitriou root cases
131 reconstructed refinement nodes
2,295 physical macro leaves
1 typed induction leaf
15,915 physical prefix reversals
```

Each physical leaf retains:

- its complete symbolic state trajectory;
- every symbolic cut offset;
- `(Delta B, Delta S, flips)`;
- the scaled `18/11` surplus;
- its dispatch path and parent; and
- its physical-versus-induction type.

Each reconstructed internal node retains:

- the reconstructed parent skeleton;
- its exhaustive child list;
- letters logically observed at that node;
- coincidence children;
- fresh-name canonicalizations; and
- separately routed coincidence classes.

The compiler and the end-to-end coverage and forward audits now use the same
audited reconstruction routine. It restores fixed attachment context that the
greedy un-observation pass can strip even though it is not observed at that
node. The compiler has exact regression checks for the seven nodes where the
raw and audited reconstructions differ.

The historical proof also contains outcomes that are not explicit leaf
children: surplus-successor arithmetic, elastic grid discharges, witness
subsumption and recursive subtree coverage. The audit classifies the
single-letter obligations, but its legacy 352-cell product omits extra roles at
10 nodes. The replacement all-role audit checks 614 coordinates and 633
realizations, validates stable atomic bonds, emits 574 discharged routes and
retains no unresolved coordinates inside the reconstructed marginals. A
separate parent-derived census leaves 294 candidate marginal cells at 19 nodes,
under the old first-embedding matcher. Correct adjacency-aware backtracking now
discharges all 2,709 omitted parent-derived marginal cells. A conservative
support audit independently treats every concrete alias as distinct, allows
every known-role subset within one parent frame and closes all 2,670 resulting
coordinates, so the inferred ordinary support and alias restrictions are no
longer imported premises. A constructed maximal-run-endpoint operator then
validates all 128 observation nodes, 171 role templates and 155 components.
The missing historical generator remains unrecovered but is no longer required
for this controller's coverage theorem. The implicit routes now have 4,397
typed concrete controller edges.

The compiler reruns the archived leaf verifier before producing output and
fails if any of the fixed leaf or reconstruction censuses change.

## Transition-level splice catalog

The bundle exposes every one of the 15,915 verified physical transitions as a
separate record. A transition stores:

```text
transition ID
source and target symbolic states
symbolic cut offset
transition class
delta B and delta S
one-step 18/11 score
cumulative vector and score inside the macro
```

The one-step score numerator is

```text
24*DeltaB + 18*DeltaS + 11.
```

A positive cumulative score is temporary macro debt. It cannot be used as an
independent action unless a verified suffix or an explicitly reconstructed
internal credit discharges it. The compiler records each leaf's maximum prefix
deficit and checks that all primitive rows telescope exactly to the certified
leaf vector and final nonpositive score.

This catalog is the most useful interface for a below-record search. It allows
new actions to splice into verified prefixes and suffixes without pretending
that every intermediate state is already paying.

`src/extract_published_splice_frontier.py` narrows the catalog to every one of
the 558 zero-slack macros and its 3,384 primitive boundaries. Besides the 250
P1 and 302 P2 leaves, this includes five twelve-flip P1+P2 leaves and one
twelve-flip 2P2 leaf. Each row contains its exact source and target symbolic
state and a typed continuation:

- 2,826 boundaries continue through a verified suffix in the same leaf;
- 558 macro exits have an explicit sound successor in the universal root mode;
  their finer attachment-aware successors remain open.

The splice catalog leaves those fine-grained successors null rather than
guessing attachment state. Separately, `src/compile_published_ratio_graph.py`
provides the coarsest sound completion: every physical macro returns to one
universal root mode. It emits 2,295 exact outcome edges. The ratio analyzer and
independent verifier find a zero-surplus P2 self-loop with positive exposure,
so this one-mode quotient cannot prove any improvement on the near-record
facet. A finer quotient may remove the loop only by retaining and verifying
the attachment information that makes the repeated outcome impossible.

Keeping the nine root cases as separate modes is also insufficient. The
complete root-case quotient has 18,264 edges, of which 276 have exact visible
targets. Two P2 leaves, `3-3a-o` and `3-3h-j`, are exact case-3 self-loops with
zero published surplus and exposure 11. The exact analyzer and independent
verifiers reject this graph without using an anonymous-gap target. The next
state split must distinguish finer attachment information or replace these
actions.

Those two exact loops are now replaced. Each source has a two-flip whole-run
macro that removes one block, with `(L,R)=(2,5)` and near-record gain 195.
Spectator carry is proved because the second cut contains the whole uncertain
gap exposed by the first. On the 274 edges whose target root case is visibly
exact, the repaired graph has maximum ratio 8 and a verified candidate
coefficient `1079/660`. The full graph still contains 18,006 conservative
hidden-target edges and fails, so this coefficient is not yet a bound.

## Why this is the relevant algorithmic substrate

The case artifact is not a flat macro table. Selecting a leaf directly would
use hidden information. The actual algorithm first performs one of the nine
root classifications, follows a finite zero-cost observation tree, and only
then executes the corresponding physical macro. The adversarial branch, not the
algorithm, determines the matching child.

The root decision is no longer imported as an unchecked label. Its endpoint
role partition is encoded twice and is total and unique on arbitrary
nonterminal stacks; an exhaustive regression agrees on 409,104 permutations
through size nine and reaches every case.

The compiled explicit skeleton preserves this quantifier order:

```text
choose controller
    -> inspect the known permutation
    -> follow the uniquely matching audited branch
    -> execute its fixed physical prefix-reversal script
```

The unique `9-1c-p` star leaf is kept as a typed induction rule. It is never
exported as a zero-flip physical action.

## Usage

Compile a compact summary:

```sh
python3 src/compile_published_controller.py
```

Write the complete structural bundle and a compact summary:

```sh
python3 src/compile_published_controller.py \
  --bundle-out /tmp/published_18_11_controller.json \
  --summary-out /tmp/published_18_11_summary.json
```

Verify through the focused tests:

```sh
python3 -m pytest -q tests/test_published_controller_compiler.py
```

Extract every tight boundary:

```sh
python3 src/extract_published_splice_frontier.py \
  --tsv-out /tmp/published_18_11_tight_splices.tsv
```

Compile the conservative recurrent graph:

```sh
python3 src/compile_published_ratio_graph.py \
  --graph-out /tmp/published_ratio_graph.tsv
```

Compile the stronger nine-root-case graph:

```sh
python3 src/compile_root_case_ratio_graph.py \
  --graph-out /tmp/root_case_ratio_graph.tsv
python3 src/verify_root_case_ratio_graph.py \
  /tmp/root_case_ratio_graph.tsv
```

Compile the repaired graph and exact frontier:

```sh
python3 src/compile_repaired_root_case_ratio_graph.py \
  --graph-out /tmp/repaired_root_case_graph.tsv \
  --exact-subgraph-out /tmp/repaired_exact_frontier.tsv
python3 src/verify_repaired_root_case_ratio_graph.py \
  /tmp/repaired_root_case_graph.tsv /tmp/repaired_exact_frontier.tsv
```

The full JSON is intentionally generated rather than committed. It contains the
complete 25,099-line symbolic trajectory corpus and can be reproduced exactly
from the SHA-pinned compressed certificate.

## What this does not yet implement

This compiler produces the explicit leaf-and-dispatch skeleton and the
attachment workspace turns every implicit coverage discharge into an action
edge. It is not yet a CLI that accepts an arbitrary concrete permutation and
sorts it to completion.

A complete runtime and improved bound still require three independently checked
components:

1. Refine the sound universal root into modes whose actions and successors
   agree, avoiding the verified one-mode P2 recurrence.
2. Verify the `9-1c-p` induction reduction and iterate exits under a
   well-founded rank until one cyclic run remains.
3. Run and independently verify the exact cycle-ratio certificate.

The removed cut-lifting item is now checked: all 15,915 archived symbolic cuts
lift to positive concrete prefix lengths at maximal-run boundaries. The remaining
spectator item is exact, with 4,698 hidden or anonymous new junctions.
Those expand to 67,136 endpoint branches. Near-record accounting closes every
no-junction/nonmerge branch and 16,326 immediate merge redispatches; the live
spectator workload is 15,307 carried merges across 3,701 transitions.
Single-bond suffix replay closes 14,231 of those. The exact split-repair corpus
is 1,076 branches, 913 signatures across 607 transitions. A bond-erasure
coupling closes every split and arbitrary nested accidental merges at the
physical-action and score level. Every tight exit can soundly redispatch to the
universal root, while exact refined attachment-mode successors remain open.

Those obligations are recorded directly in every compiled bundle. Until they
are closed, the result is a compiled controller skeleton with verified leaf
arithmetic, not a complete action DAG or production sorter.

## Research consequence

The compiled skeleton provides a clean interface for the next record attack.
New actions can be spliced before or after any of the 15,915 verified
transitions while preserving the original fallback leaf arithmetic. In
particular, experiments can target the complete tight frontier without
rebuilding or weakening the published proof:

```text
P1 = (Delta B, Delta S, F) = ( 1, -5, 6)
P2 = (Delta B, Delta S, F) = (-2, -1, 6)
P1+P2                         (-1, -6, 12)
2P2                           (-4, -2, 12)
```

Any below-`18/11` controller must alter every binding recurrence containing
these vectors, retain more state so the recurrence no longer closes, or replace
the accounting with a sound global feature.

## References

- B. Chitturi, W. Fahle, Z. Meng and L. Sudborough,
  *An (18/11)n Upper Bound for Sorting By Prefix Reversals*, Theoretical
  Computer Science 410 (2009), 3372-3390.
- Z. Hunter, *The pancake problem with restricted prefix reversals*, arXiv
  2211.14678, revised March 2026.
- K. Amano, *(15/14)n Flips are (Almost) Sufficient to Sort Heydari and
  Sudborough's Pancake Stack*, IEICE Transactions E108.D(3), 2025.
