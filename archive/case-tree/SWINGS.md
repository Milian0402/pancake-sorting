# Swings: hunting a new human-style trick past 18/11

> **Correction, 2026-08-23:** the leaf-search `holds` verdicts used throughout
> the 60-vs-192 discussion were incomplete. The depth-limited DFS could discard
> a shallower revisit after first seeing the same state on a longer path, and it
> treated its state cap as proof. The corrected search found 14 more
> replacements and reports the other bounded runs as `resource_limit`.
> References below to 192 immune or proven-unswappable leaves are historical,
> not current theorems.

Standing goal: one genuinely novel idea per session, developed hard, killed
fast against the measurement machinery. Ping only on survivors.

## Swing 1 — the 60-vs-192 separator (2026-08-18)

**Idea:** the 60 crackable and 192 immune record-defense cases might differ
by a clean structural predicate; a separator could seed class-dependent
accounting or a targeted trick.

**Development:** feature extraction over all 252. The gross separator is the
known ceiling effect. The sharp comparison — ceiling-alive cracked (47) vs
exhausted-at-ceiling held (61) — shows near-identical size/mix but the held
cases carry more anonymous block-ends (2.8 vs 2.3) and more gaps (7.0 vs
6.5): crackability tracks *visibility*. Blocks with named ends give
sequences merge handles; anonymous ends cannot be targeted at all in their
calculus.

**Meaning:** anonymous ends are not structureless, they are *unnamed* — in
any concrete permutation those ends have values. The move that names them
plus the disjunction over the named value's neighbor is exactly the
champions' expansion-by-breadth. The separator therefore explains, at the
level of mechanism, why surgery is the remaining road: the immune cases are
immune because their structure is hidden, and naming hidden structure IS
surgery.

**Verdict:** informative miss. No shortcut around surgery; the map gains a
mechanism-level explanation of the immunity. Queue continues.

## Swing 2 — the two-frame game (2026-08-18)

**Idea:** track the stack jointly with its full reversal; a one-flip
frame-switch conjugates prefix work into suffix work, importing Hunter's
2-flip Case-4 economics into prefix-only if switch costs amortize.

**Development (hand mechanics, honest):** a full-stack flip does conjugate
the active site to the other end — but it simultaneously reverses every
block's reading orientation. Chasing the wrong-end configuration
[F][M][W:far-end][T] through the switch: W's far end becomes near, but F
(now at the far site) presents ITS far end; bringing W to the new top and
dropping it lands on F's wrong face. Total cost through the switch: 1 + 1 +
1 = 3 flips and the junction is still wrong-ended. The obstruction is
exactly Hunter's closing observation: the involution "swaps the sites while
flipping every orientation" — the orientation flip cancels the site swap's
benefit identically, in every configuration. Frame-switching can never
cheapen a wrong-end merge below the 3-flip resolution already measured.

**Verdict:** clean kill by proof, no compute needed. The two-frame trick is
not a loophole in the Case-4 wall; it is the Case-4 wall viewed from the
other side. The wall's symmetry is now understood one level deeper: any
future trick must break the orientation coupling itself, not relocate the
active site.

## Swing 3 — the 192 as lower-bound gadgets (2026-08-18)

**Idea:** immunity proofs are universally quantified over sequences, and a
merging flip always drops the potential by at least 8, so "no sequence pays
rate 8" might mean "every sequence wastes" — turning the record's defense
into waste-forcing gadgets and attacking the 1997 lower-bound record.

**Test:** concrete instantiation of an immune case, exhaustive search over
ALL cuts (interior included): max adjacency gain equals the flip count at
every depth tested — waste-free lines exist throughout.

**Kill mechanism, understood:** the immunity lives entirely inside the
boundary-cut calculus; interior cuts reach the anonymous filler, and any
two cycle-adjacent values anywhere in the stack merge at rate one. The 192
constrain tracked letters only, never the sea of filler — so they add
nothing to the true lower-bound craft (which is precisely the art of
building filler with no cheap adjacencies, the guarded-blocks program).

**Verdict:** killed by measurement. The immunity theorems are proof-system
facts, not positional facts — sharper understanding of what we actually
proved, no lower-bound shortcut.

## Swing 4 — burnt-potential LP refit (2026-08-18, IN PROGRESS)

**Idea:** Cibulka's 7-feature burnt potential has hand-picked weights and
has never been optimized; better weights could improve the burnt
lower-bound constant (publishable), and the framework study feeds the
burnt upper-bound flank (which wins the unburnt record via f <= g).

**Session 1 result:** first implementation of the features does NOT
reproduce his max |dv| = 4/3 (got 2), so my feature definitions deviate
from the paper's exact ones — the tantalizing 1.60 sampled coefficient at
alternative weights is therefore unsound until features match exactly.
Honest status: implementation fidelity first, optimization second. The
local PDF holds the exact definitions; next session reimplements from it,
requires exact 4/3 reproduction as the validation gate, then optimizes
with exhaustive (not sampled) delta computation.

**Verdict:** in progress — gated on exact reproduction.

### Swing 4, session 2 note (2026-08-17)

See [Cibulka’s paper](https://arxiv.org/abs/0901.3119). Pages 10-19
hold the average-case algorithms and computational results; the v(C)
potential and the 4/3 lemma (Theorem 1's machinery) sit in the early
sections (pages ~3-9). Next session: extract exact definitions from those
pages, then the validation gate (reproduce 4/3 exhaustively) before any
optimization.

### Swing 4, session 3 (2026-08-17)

Exact definitions extracted from the paper (v(C), all ten features, Lemma
2's delta bound). Faithful implementation attempt 2: gate still fails by a
sign-convention ambiguity in the burnt-side notation (v(I_5) off by exactly
the o-term's 1/3; max dv = 5/3 vs 4/3 with a concrete counterexample
recorded). The underline/overline convention for "burnt side up" in o/l/ll
admits four readings; next session mechanically tests all four against
both gates (v(I_n) = n + 2/3 AND exhaustive max dv = 4/3) - the paper's
own arithmetic disambiguates. Then optimization on the validated
implementation.

### Swing 4, session 4 (2026-08-17)

Convention enumeration: exactly one combination reproduces v(I_5) = 17/3
(free-top +1, bottom +1, standard adjacency), but its exhaustive max dv is
2, not 4/3 - the residual error is in a feature subtlety, not sign
conventions. Archived counterexample: C = (-2,-1,4,3,5), 3-flip, dv = 5/3
under the session-3 variant. Next session: trace that flip's ten
delta-values by hand against the paper's Observation 3 (which enumerates
the only possible delta combinations) - the violated delta pinpoints the
misimplemented feature directly. Gate remains closed until then;
optimization deferred.

### Swing 4 verdict (2026-08-17): VALIDATED, then killed as an optimality result

The clan-aware free test closes the gates: v(I_5) = 17/3 exactly and
exhaustive max dv = 4/3 - the implementation now reproduces Cibulka's
machinery perfectly. The optimization verdict: the grid optimum is exactly
3/2, achieved by his own hand-picked weights (and others), beaten by none.
His 1997-era coefficients were already optimal within his feature family -
a small clean optimality theorem (worth a note), not an improvement. The
burnt lower-bound flank via re-weighting is closed; improving it needs new
FEATURES, which is a different swing.

## Swing 5 — orientation-coupling breakers (session 1, 2026-08-17)

**Idea (a), sacrificial steering:** orient blocks favorably while they pass
the top so later chain-merges are right-ended; test whether optimal play
exploits this by comparing exhaustive consolidation minima across
orientation variants.

**Session 1: measurement design error, caught.** The probe placed
value-adjacent runs adjacently without separators, so configurations
merged trivially (the "hostile-all" case was literally the identity).
Wrong-end isolation requires junk-separated chains (the F3c representative
pattern). Redo next session with separated variants; the steering question
remains open and testable.

### Swing 5, session 2 (2026-08-17): STEERING IS REAL

Corrected measurement (junk-separated chains, all 8 orientation combos,
exhaustive minima): orientation is worth exactly 2 flips across a two-merge
chain (3 vs 5; 1.5 vs 2.5 flips per merge). The wrong-end premium is
recoverable by steering - optimal play exploits it. NOT yet a survivor:
the open half is whether sound bookkeeping can bank the savings (price
orientation at formation, pay at merge) - the unpaired record-zone LP with
steering menus decides it next session. Best signal of the swing campaign
so far.

### Swing 5, session 3 partial (2026-08-17)

Formation-cost measurement: steered formation costs +1 flip when the
needed orientation is non-natural (asc at depth 1, desc at depth 2 on the
probe rep); chain-merge saving is 2. Net: +1 flip saved per chain cycle
WHERE THE PARTNER IS VISIBLE at formation. Connects to swing 1: the immune
192 are precisely the anonymity-heavy cases, so banking's reach in the
record context is bounded by visibility - the LP (graded G-stock transition
system, unpaired weights: form 1f, form-steered 2f/+G, G-merge 1f/-G,
wrong-merge 3f, adversarial successors) will price it exactly. Next
session runs it.

### Swing 5, session 4 (2026-08-17): banking LP v1 invalid, hole caught

First banking LP produced 1.526 with gamma=0 and zero credits - the
satisfier-hunt exposed it instantly: the port dropped the adversarial
family-obligation structure (policy could form pairs forever, never facing
a merge). Invalid. The corrected system is iteration-4's validated
obligation machinery (adversarial family transitions) plus the G-stock,
with the measured steering menus. The corrected run was still pending.

### Swing 5 verdict (2026-08-17): KILLED, mechanism real but mis-aimed

Corrected banking LP (iteration-4 obligation structure + G-stock, measured
menus, full record-zone grid): infeasible below 2.0. Autopsy: steering
banks block-merge orientation, but the binding constraint is wrong-end
ABSORPTION (singleton into block), which has no chain analog to bank; the
adversary routes every absorption through the 3-flip variant and no gamma
credit reaches it. The 2.0 wall's true face is now precisely identified:
it is the absorption orientation, not the merge orientation. Any future
swing must cheapen wrong-end absorptions specifically - or the wall
stands.

## Swing 6 — absorption-wall attacks (2026-08-17)

**Measurement win:** exhaustive minima show wrong-end singleton absorption
costs 2 flips, not the 3 the earlier LPs assumed (block-block far-merges do
cost 3; the conflation is corrected). Pair-absorption shows no compound
savings (4 for two wrong, 3 for two right).

**Verdict:** the banking LP rerun with true menus is still infeasible below
2.0. Two independently built obligation models with measured menus now
agree exactly: with fully-adversarial successors, 2.0 is a robust ceiling
for every local mechanism (steering, banking, corrected costs). The one
mechanism history shows breaking 2.0 is successor restriction - the
champions' compound structure - which is the shelved surgery campaign.
Six swings, six honest verdicts, one consistent arrow.

## Swing 7 — succession structure of the published tree (2026-08-17)

**Proposed strategy** two-matching alternating-trail play with
partner-specific orientation banking, aimed only at the record's critical
cycles. Its cheap first steps: derive the succession (recurrence) graph of
the published 2,296-leaf tree and extract the zero-slack SCCs with
mean-payoff machinery, so surgery targets cycles instead of leaves. A leaf
outside every cycle fires at most once per sort and contributes O(1), so
only recurrent structure pins the coefficient.

**Pre-verification:** the proposal's citations are real. PR #9's
critical-cycle oracle passes its independent checker here: under clean
accounting (termination separated from flip costs) our committed cap-5
policy is exactly 5/3 - the earlier "5/3 refuted at cap 5" was a micro-cost
artifact, now retracted in REVEAL_GAME_RESULTS.md. The 11/10 block-breaking
frontier (PR #3) is as described.

**Measurement (src/leaf_succession.py, archived
data/leaf_succession_census.txt):** a complete over-approximation of the
succession relation the archive supports (top-anchored dispatch; the only
sound exclusion is a singleton-vs-block conflict in the gapless visible
head; every possibility the file leaves open is admitted, so every true
cycle survives).

- Dispatch information content: 1,975 of 2,296 final states are gap-topped
  (86%); the rest expose exactly one object. Only 7.96% of ordered leaf
  pairs are excludable. All 2,296 initial states anchor at the top
  (956 singleton-topped, 1,340 block-topped): dispatch reads the top, and
  macros end with the top buried.
- Zero-slack subgraph: all 558 tight leaves form ONE SCC (285,435 edges,
  498 self-loops). Both primitives self-succeed.
- Pinning algebra: self-loops make each tight vector a standalone cycle
  constraint. P1 (1,-5,6) gives 5a - b >= 6c; P2 (-2,-1,6) gives
  a + 2b >= 6c; twice the first plus the second gives 11a >= 18c, so any
  admissible weight system has ratio >= a/c >= 18/11. The archive-derivable
  succession graph pins the record exactly.

**Verdict: KILLED (the cheap form).** The leaf archive provably carries no
recurrence information: succession-based targeting cannot shrink the
problem from the archive alone, and no weight perturbation beats 18/11 on
its succession graph. What remains open, and only reconstruction of the
unarchived dispatch tree from the paper can decide it: whether the TRUE
succession graph still has the P1/P2 self-loops. The cap-5 precedent cuts
exactly this way - our own analysis under-sold our own policy until PR #9
separated the accounting - so the champions' per-leaf analysis could in
principle under-sell their own algorithm. That reconstruction is the heavy
milestone (deferred).

**Positive residue:** the record's binding structure is two maneuver
patterns plus spectators (P1 chase, 250 leaves; P2 consolidation, 302),
and the campaign's 2.0 wall is the same object as P2's 2-flips-per-merge
gait. Any real attack must cheapen recurrent P1/P2 in a state language
where promises survive between-leaf anonymization - exactly the
endpoint-anonymization direction PR #8 is building. The orientation-banking
enrichment stays the right shape but has no cheap test left; it needs the
reconstruction.

## Swing 8, first sitting — dispatch-tree regularity (2026-08-17)

**Question:** is reconstructing the champions' unarchived dispatch tree a
few sessions or genuinely hard? The first sitting measures the tree's
regularity from the leaf names and initial states alone
(src/reconstruct_tree.py, archived data/reconstruct_tree_census.txt).

**Findings:**

- The tree is shallow and wide: 119 internal nodes for 2,296 leaves,
  depths 1-7, branching 7-33.
- One observation language explains almost everything: each node locates
  or identifies a small set of elements, children enumerating the
  admissible outcomes (element at each gap position in each shape:
  singleton, left or right block end; fused as the anonymous end of a
  known block, e.g. J~A, S~J; or coinciding with an already-named letter,
  collapsing a gap - the 8-1b-e child ag form).
- Bottom-up un-observation (fold located letters back into gaps, both
  bond readings tried, majority unification) reduces 116 of 119 nodes
  (97.5%) to a single identical parent skeleton per node: 97 nodes
  observe exactly one letter, 18 observe two or three, one observes five.
- Outcome grids are near-complete: only 8 nodes skip exactly one
  child-name cell (the applet's pruned impossible outcomes; at least
  some are trivially impossible, e.g. no gap exists at the skipped
  position). This is the coverage audit's initial wrinkle list: 8 cells.
- The 3 unreduced nodes are precisely the section roots, i.e. the
  paper's own top-level case dispatch: their children are different
  regimes with divergent letter naming, needing a renaming layer, and
  their structure is readable from the paper's tables directly.

**Verdict: the reconstruction lives in the days-world.** Remaining for
the full build: the renaming layer across regime branches, the root
dispatch formalized from the paper, a per-node grid-completeness checker
(enumerate all cells of the observed element against the parent
skeleton; justify the 8 pruned cells), and the succession semantics
(final state to root dispatch). Estimated 2-4 focused sessions. This
sitting is measurement, not verified reconstruction; nothing here claims
coverage yet.

### Swing 8, sitting 2 checkpoint (2026-08-17): grid audit phase 1

src/audit_tree_coverage.py (output archived data/audit_phase1_grid.txt):
the 97 single-letter nodes are grid-audited. 92 are complete with zero
obligations; zero children fall outside their grids; 7 missing-cell
obligations remain (3 patterns), each needing a machine-checked
impossibility justification. Key decode: the alphabet encodes value
order (consecutive letters = target-adjacent), so a located letter's
identity is "the value-neighbor of the anchor letter", and the missing
cells look like path-memory exclusions (regions earlier observations
already scanned). Remaining: multi-letter nodes (19), section roots (3,
need the renaming layer + paper dispatch), the path-memory justification
layer for the 7 obligations, verification of the reduction itself, then
succession semantics.

### Swing 8, sitting 2 checkpoint 2 (2026-08-17): the digit level

The mixed name segments (1b, 3h) are two tree levels: a digit level
between section and outcome letters. Digit groups 3-1 and 3-3 reduce to
IDENTICAL pre-observation skeletons, so the digit classifies what the
observation WILL find (the paper's case classes applied to the located
element's context), not the current state: class-conditioned outcome
grouping, with fused-pair children (I~J) living under digit 8. Refined
tree: 131 internal nodes, 121 reduce. Audit state: 99 single-letter
nodes, 92 complete, zero children outside any grid, 22 obligations of
which 15 sit at digit nodes 3-1/8-1 and should discharge against their
sibling classes once the renaming layer unifies the digit-8/9 subtrees
(letters diverge there: E/G/M/L vs I/J naming), and 7 are deep
path-memory cells. No hole so far. Next: renaming layer, joint
class-union discharge, path-memory justifications, the 22 multi-letter
nodes, then the verified forward pass and succession semantics.

### Swing 8, sitting 3 (2026-08-17): FULL TREE REDUCTION

With the renaming layer (fresh letters to positional placeholders,
anonymization variants, coincidence-class set-aside) and token-aware
stripping, ALL 131 internal nodes reduce: zero failures, roots included.
The nine section-root skeletons are exactly the paper's nine top-level
cases (every singleton/block-end shape combination of the top pair:
1: B _ A _; 2: A _ B~ _; 3: B _ ~A _; 4: A~ _ B _; 5: A~ _ B~ _;
6: ~A _ B~ _; 7: ~A _ ~B _; 8: B~C _ ~A _ D _; 9: B~C _ D _).
Renaming engaged at exactly 7 nodes (the digit-8/9 groups and 9-1);
6 of them set aside coincidence classes (the located pair coinciding
with a context letter, e.g. I~C with C's context object consumed) for
separate class audits. The descriptive reconstruction is complete; what
remains is verification: class audits of the set-aside children,
multi-letter product grids, path-memory justifications for residual
obligations, the verified forward pass replacing the greedy reducer,
then succession semantics and cycle analysis.

### Swing 8, sitting 3 continued (2026-08-17): all 18 obligations DISCHARGED

Phase 2 (src/audit_cell_witnesses.py): for each missing grid cell,
construct the hypothetical configuration and search all 2,296 leaf
patterns for one that subsumes it (order-preserving embedding, cyclic
alphabet order, adjacency preservation, gap absorption), in both value
directions (reversal relabeling preserves the alphabet's gap pattern so
adjacency declarations survive). 16 of 18 discharge with witness leaves,
all in the reversed direction, most landing in the simple base sections.

Phase 3 (src/audit_surplus_successor.py): the last 2 cells (~H as a
block-bottom in the first gap of compound families 3-1 and 8-1)
discharge by the paper's own Section 3 rule, machine-checked: applying
Table 1's case-3/case-8 sequences symbolically (region forms
B X ~A Y ~C Z -> Y ~CBA~ X^R Z and B~C X ~A Y D Z -> Y D~A~ X^R Z,
verified against the paper's printed intermediates) sends both cells to
a successor whose partner is visibly a beginning endpoint = case 2 =
surplus; deficiency -2/11 + excess >= +1/11 > 0, no table entry needed.

THE STRUCTURAL DECODE COMPLETED BY THE PAPER'S TEXT: the digit level is
the compound-case successor class - leaf family x-y is "case x whose
post-flip configuration is in case y", enumerated only for the four
deficient successors y in {1,3,8,9}; surplus successors are covered by
Table 1 arithmetic with no enumeration. The certificate's leaves are
two-case sequences (P1 tight leaves = the (x-1) chases, P2 = the
consolidations), the coincidence classes set aside by the renaming
layer are the paper's own merged-component sub-cases ((3-9g)-(3-9j)
style), and the succession structure at the case level is archived in
the names after all. Remaining for audit-complete: generalize the
successor-class rule over every grid cell (enumerated iff successor in
{1,3,8,9}), audit the multi-letter and coincidence-class nodes, the
verified forward pass, then the succession/cycle layer.

### Swing 8, sitting 4 (2026-08-17): audit hardening, residue = 5 cells

The audit audited itself this sitting. Caught and fixed in my own
machinery: (a) run-to-run nondeterminism (Counter tie-breaks under
randomized string hashing) - determinized; (b) the "reversed" witness
discharges were UNSOUND - my reverse_direction flipped object strings,
which is stack reversal, not a symmetry; true value reversal only
relabels letters. All 16 reversed witnesses were re-derived soundly:
the fix is that letters encode adjacency only (consecutive letters and
bonds; partner names assigned positionally per case), so the matcher
now accepts any injective adjacency-preserving letter map and needs no
direction transform at all; (c) SURPLUS successor set corrected to
{2,4,5,6,7} (case 1's +1/11 does not cover the -2/11 deficit, which is
exactly why the (x-1) tables exist) - this flipped 9 phantom failures
into confirmations and invalidated no genuine discharge; (d) product
grids: cells re-anchored to the parent frame, dimensions restricted to
non-context letters, joint-children crossing (branch-local names),
mutually-exclusive double fusions skipped; (e) successor transforms
extended to case 9 and fused anchors; over-stripped context restored.

Current state, deterministic: single-letter grids clean (92 complete +
all obligations discharged by sound witnesses or machine-checked
surplus arithmetic), coincidence classes 19/19 legal, successor sweep
30/31, product combos 348/352. RESIDUE = 5 cells, each with an
identified mechanism awaiting implementation: three are mirror combos
that the applet's positional naming makes canonical duplicates (the
(3-3) H-fuse x J-free combo IS child 3-3h under canonical naming), and
the deep ones route into deficiency-expansion subtrees (3-3h, 3-1c-j-i,
9-1c) whose union covers them - the paper's own expansion-completeness
claim, already supported by the per-node grid audits at those depths.
No evidence of a coverage hole anywhere. Next sitting: implement
swap-canonicalization + recursive expansion discharge, the verified
forward pass, then the succession graph and exact cycle analysis.

### Swing 8, sitting 5 (2026-08-17): coverage CLEAN at coarse cells; forward pass 96%

All grid layers now close with zero unresolved cells: the last residue
discharged via (a) swap-canonicalization for interchangeable partner
letters, (b) dependent-name phantom exclusion (letters defined by their
bond), (c) the corrected section-9 fused-anchor transform, and (d)
subtree-skeleton witnesses - the final cell turned out to BE the
paper's deficiency sub-case (8-8c): its skeleton B~C _ K _ S~A I~J _
~H _ D _ is exactly the arrangement my product grid demanded, expanded
in the tree as a subtree whose leaves each require extra context, which
is why no single leaf subsumed it. Cross-class routing plus the
recursive per-node grid argument covers it. VERDICT: CLEAN.

The verified forward pass (src/audit_forward_pass.py) then rebuilt
2,045 of 2,418 children exactly and 283 modulo gaps, and FAILED 90 -
all with one shape: the certificate distinguishes positional attachment
(B S = S directly under B) from gapped placement (B _ S), and my cell
language conflates them. So the coverage audit above is complete at
attachment-COARSE granularity: a cell counted covered if either variant
was enumerated. To finish honestly, the cell language gains an
attachment dimension (attached-top / floating / attached-bottom per
gap), the grid audits re-run at fine granularity, and the forward pass
must then rebuild 100%. No hole found at coarse granularity; the fine
re-run is the remaining gate before the audit-complete verdict.

## Swing 8 CLOSED (2026-08-17): the coverage audit is COMPLETE

**Correction (2026-08-27): this verdict is superseded.** The 352 product cells
used here project only the first two observed roles. The replacement bounded
audit now checks 614 all-role coordinates and 633 anchor-preserving
realizations. It emits 574 discharged routes, rejects 40 incompatible
coordinates and retains none unresolved. The ten former blockers reduce to
five anchor-shift artifacts, four verified conditional-name erasures and one
independently replayed two-flip repair. The reconstructed support schema is
still not independently proved exhaustive, so `src/audit_full_coverage.py`
exits 1 with `VERDICT: INCOMPLETE`.

**Further correction (2026-08-28):** the earlier census also promoted two
section roots and one placeholder-renamed single-role node into the joint
product based only on raw child aliases. Using the reducer's observed-role
count removes those phantom products. A separate parent-derived marginal audit
now exposes 294 conservative candidate cells across 19 nodes, so zero residuals
inside the archived marginals is not evidence that the marginals are exhaustive.

**Further correction:** those 294 were matcher artifacts. Gap subsumption
accepted its first structural embedding before checking adjacency and failed
without trying later embeddings. Moving adjacency validation inside the
backtracking search discharges every parent-derived marginal cell and removes
the four erasure routes and one repair fallback above. Support and
positional-alias exhaustiveness remains open.

**Further correction:** a conservative support audit no longer trusts those
supports or aliases. It includes every immediate child, treats concrete aliases
as distinct roles that may coexist within one parent frame, enumerates all 232
known-role subsets and checks optional fresh-role bonds. All 2,670 coordinates
and 5,353 realizations close. The remaining observation-schema gap is narrower:
the archived positive
leaves cannot prove that the missing generator has no structurally new role
outside the reconstructed raw role universe.

**Further correction (2026-08-28):** the historical generator is still
unrecovered, but it is no longer needed as an imported premise. The controller
now has its own explicit maximal-run-endpoint observation operator. Every one
of its 128 observation nodes, 171 role templates and 155 target-adjacency
components passes independent cell, support and bond enumeration. The composed
coverage audit exits cleanly. Concrete route lifting and recurrence remain
open, so this does not restore the withdrawn claim of a complete sorter.

**Further correction (2026-08-28):** archived macro cut lifting is no longer
open. Two independent parsers check all 15,915 cut markers as positive prefix
lengths between whole maximal runs, with exact whole-run reversal projection.
This does not prove spectator stability: 11,217 new junctions have two named
endpoints, while 4,698 expose a gap or anonymous endpoint and still need every
empty, nonmerge and accidental-merge outcome replayed.

**Further correction (2026-08-28):** the endpoint and accounting part of that
replay is now finite and checked independently. The 4,698 transitions expand
to 67,136 branches. At `(1799,2395,1100)`, 2,495 no-junction branches and 33,008
nonmerges follow the archive, while 16,326 accidental merges pay the whole
prefix and redispatch. The remaining 15,307 carried merges occur in 3,701
transitions and still need physical replay through the later cuts; spectator
stability therefore remains open.

**Further correction (2026-08-28):** carrying one accidental bond through the
rest of its archived macro closes 14,231 of those 15,307 branches: no later cut
splits the run and the final near-target score pays. The remaining repair corpus
is 1,076 branches, 913 signatures across 607 transitions. Additional accidental
merges along a safe suffix are still unexpanded, so the universal spectator
lemma remains open.

**Original conclusion, now withdrawn:** the entry then claimed every layer was
machine-checked (leaf replay, 131/131 tree reconstruction, 100% forward rebuild,
and fine-granularity grid coverage). The leaf and forward results survive, but
the product-grid conclusion does not. The surviving binding census put 498 of
558 tight leaves in the (x-1) chase-pair families and restated the pinning
algebra 2 P1 + P2 -> 11a >= 18c at compound level. The
surgery frontier is now precisely the paper's own rejected step: deeper
compounding on the (x-1) families, or the enriched-state P1/P2 attack.

## Swing 9 — triple-compound surgery scoping (2026-08-17)

**Question:** what would the paper's own rejected next step (triple
compounding) actually cost, targeted at the binding core?

**Numbers (src run archived data/swing9_triple_scoping.txt):** 498
binding (x-1) leaves; 434 gap-topped finals (successor unconstrained);
mean fine-grid 54 cells per final skeleton. Naive targeted triples:
~971k sub-cases = 423x the paper's whole tree - the paper's "very
large number" judgment is quantitatively CONFIRMED. Shape-level
(letters abstracted): 139 distinct final shapes among the 498, giving
~270k sub-cases, ~2,300 core-hours at leaf_search speeds (cloud-feasible
on credits, but the enumeration design is the real cost; our audit
machinery is literally a sub-case generator now). The genuine collapse
would need parameterized case families (affine spectator abstraction,
the 11/10 frontier's uniform-macro technology + endpoint anonymization)
- promising, unproven at scale.

**The prize equation:** each (x-1) pair runs deficit (11c/3)(r - 18/11)
below the record; the case-1 chase slack hits exactly 0 at 13/8. A
winning triple layer must find sequences saving one potential unit per
88ths-margin over pair+single concatenation, against every deficient
successor. The 192-immunity theorem says those units do not exist at
pair granularity; triples are the next candidate and nothing forbids
them.

**Verdict: blowup confirmed for naive triples; shape-level is
borderline-feasible; the decisive cheap test is next.** Swing 10:
construct concrete triple sub-cases from the biggest shape family
(90 leaves, _B_B_B_B_) and SEARCH them for the missing unit at 13/8
weights with leaf_search.cpp. Units found = surgery live; no units in
a fair sample = the wall extends to triples and publishing becomes the
clear road.

## Swing 10 — the triple unit test (2026-08-17)

**The decisive cheap experiment:** do triple-compound sub-cases yield
the missing unit at 13/8? Built 75 concrete triple patterns (3 binding
P1 representatives x next-top N revealed at gap tops x partner M in 3
shapes x placements; data/swing10_triples.tsv) and searched them with
leaf_search.cpp.

**Result (data/swing10_results_d11.tsv, swing10_deficient_d14.tsv):**
14 of 75 cracked at depth 11 - and every crack has M as a BLOCK-END
(W~/~W), i.e. the surplus-successor refinements where the paper needs
no new sequence anyway (one crack independently replay-verified: pays
34 vs 32 required). Every deficient-direction cell (M singleton = the
(x-1-1) chase-chain sub-cases, exactly the cells that must crack to
beat the record) HOLDS: 25 of 25, deepened to depth 14.

**Verdict: the one-unit immunity extends from pairs into the sampled
triple layer.** Units exist only where they are not needed - the same
shape the leaf-swap siege found at pair level (60 cracks all outside
the binding core, 192 immune) and the banking LPs found for scalar
credit. Bounded caveat: depth 14 on a 25-cell sample is not a triple
immunity theorem (structural ceilings for these patterns exceed 14);
a full theorem needs the ~270k-case shape-level enumeration from
swing 9's scoping. But five independent measurement fronts now agree:
the record's defense is deep, and the deficient direction resists at
every granularity tested. The honest roads: the full triple theorem
(heavy, cloud-scale, would itself be publishable either way) or
publish the accumulated results (audit + barrier theorems + pipeline).

## Swings 11 + 12 — the thinking pass (2026-08-17)

**Swing 11, compound-restricted banking LP
(data/swing11_restricted_lp.txt):** with the audited successor
structure, within-pair conditioning is already fully exploited by the
champions (k=0 reproduces the 18/11 pin exactly). The new number: every
net flip saved per binding pair is worth 3/11 on the coefficient, and
carrying TWO orientation units across one anonymous pair boundary nets
one flip (bank cost 1, gain 2), dropping the floor to 15/11. The
enrichment road (PR #8 endpoint anonymization) now has a price tag.
Caveat: necessary-condition arithmetic, not a certificate - it assumes
the transferred units are collectible.

**Swing 12, the chase-floor test (data/swing12_chase_floor.txt):** my
conjecture (orientation parity pins never-break chases at 1.5
flips/merge, making 18/11 optimal for never-break algorithms) is
FALSE. Exhaustive BFS over worst-case singleton-rich starts, never
splitting a block: n=7/8/9 absorb at 1.33/1.25/1.17 flips per merge.
The physical floor of never-break play sits near 1.2, far below the
champions' 1.5 online rate.

**Joint verdict - the wall is INFORMATIONAL, not combinatorial.** The
flip savings the record needs exist physically even without block
breaking; what blocks them is the accounting language's anonymity
(exactly the 1.17-vs-1.5 gap). This reframes the fork: the enrichment
road attacks a real, measured prize (2 units across a boundary =
15/11), and the odds of a record through richer state language rise
accordingly. The design problem - a sound bounded-credit accounting
that carries orientation across anonymous boundaries - is now the
campaign's single target.

## Swing 13 (in progress) — the information-carrying design (2026-08-17)

**The winning trace decoded (data/swing13_trace.txt):** the worst
sampled n=9 start needs 7 flips for 6 merges, and the play's structure
is a PARKING CHAIN: every flip absorbs one target while pre-positioning
the next (5 parked below the future block end; 3 delivered onto 4;
[4,3] parked oriented for the final bb-merge). Accounting: 1 flip for
the initial positioning, then 1 flip per parked merge - the 1.5-vs-1.2
gap is exactly the positioning flips their anonymous language must
re-pay every pair. The formal feature: a parked target = one tracked
token adjacent (with orientation) to the position the active end
exposes next; a certified parking chain needs the next target observed
one flip early, so the juggling depth is 2-3 live tokens - within
reveal-game caps 5-7.

**Gate runs (PR #8's anonymized language, their branch worktree):**
7/4 at cap 3 = infeasible (59,511/60,289 states); caveats: cap 3 has
no room for boundaries, and the branch predates PR #9's accounting
correction (micro-costs can mask break-even policies). Sanity (1.8 at
cap 3) + the decisive cap-4 7/4 run are in flight.

**Swing 13 verdict (gate runs complete):** the anonymized language is
HEALTHY - 1.8 closes at cap 3 with zero infeasible states in PR #8's
game. The cheap gate is a bounded negative-plus-undecided: 7/4 refuted
at cap 3 (no room for boundaries at three tokens, as expected from the
parking analysis), and the decisive cap-4 run exceeds a 3M-state
Python budget (anonymization multiplies the state space; the old
cap-4 was 543k total). The parking-chain analysis says the real test
lives at caps 5-7 (2-3 live parked tokens), which needs engineering:
merge PR #8's anonymize action into the compiled core (reveal_core.cpp
does not implement it) together with PR #9's clean accounting
(termination separated from flips - break-even parking chains would
otherwise look infeasible exactly as 5/3 did). That merged compiled
solver + the cap-5-7 descent against sub-1.8 rungs is the single
validation experiment the reframe points at, and it is days of
engineering, not cloud scale.

## Swing 14, phase 1a (2026-08-17): cocked-pair refit on their tree

src/cocked_refit.py: C = cocked pairs (adjacent objects, top-end values
target-adjacent = one flip from merging), pessimistic bounds mirroring
end_t_bounds; per-leaf dC = C_min(final) - C_max(initial); the refit
grid with p*dC over the record zone: INFEASIBLE, as predicted. The
autopsy is the lesson: their leaves carry dC as low as -4 because
anonymity concedes maximal initial cocked-ness and certifies none at
the end - the C-feature is unpriceable on their tree for exactly the
anonymity reason. The invariant a new tree must maintain: top-ends
NAMED (so C_min tracks C_max) and plays that never strand cocked
structure. Phase 1b (the C-term inside the reveal game, where WE choose
the language) is the live experiment. Two independent deep-thinking
passes on the restart-rate question and the charging soundness are
running in parallel (notebook/ entries to follow).

**Swing 14, referee verdict (2026-08-17): the C-term is KILLED, and
properly.** The hostile-referee pass (notebook/charging-soundness-
attack.md) found: (1) subsumption - the abstract C-feature is
equivalent to the reveal game's bounded credits (q' = q + p(Cmax - C)),
so the cap-4 full-space refutations already refute the C-enriched game;
(2) the only non-vacuous reading (concrete cocked-ness) violates
strong-matching soundness - hidden cocks in anonymous material void
invisibly - and repairing it requires observing cocked-ness, i.e.
tracked tokens, i.e. exactly the information transport the C-term
claimed to replace; (3) conservation is empirically FALSE: fires
re-cock 23-39% exhaustively and 0 of 3 on the swing-13 trace itself
(I over-read my own trace - the referee checked, I had not), with
96-100% of cocks in optimal plays being full-information windfalls;
(4) phase 1b as I specified could have emitted a FALSE record claim
(the verifier was not required to recompute concrete C). Consequences:
phase 1b reverts to the token design - PR #8's anonymized language +
PR #9's clean accounting in the compiled core at caps 6-7, whose
verifier already exists and which the subsumption lemma does not
touch. The adversarial review identified in one pass an error that three earlier checks missed.

**Swing 14, reconciliation (2026-08-17): the two thinking passes land.**
The restart-rate notebook (notebook/restart-rate-attack.md, exhaustive
engines validated against swings 12-13) delivers the campaign's
cleanest law yet: the worst-case restart rate at information cap K is
1/(K-1) - exact minimax at caps 2 and 3, with cap 3 reproducing the
published 1.5 chase rate INDEPENDENTLY, and cap-4-class information
already sustaining 4/3 through n=9. The offline 1.17 was a
full-information artifact; the realistic capped prize is [4/3, 3/2),
which still beats 18/11 decisively. The adversary's best construction
(the anti-oriented domino ladder, ratio -> 2.0 offline) shows
collateral uncocking is real and priced. The crucial caveat, stated
exactly: walls transfer to the certificate language, feasibilities do
not - the strategies use n-unbounded positional knowledge, so the one
binding open question is whether cap-4-class positional information
compiles into an n-UNIFORM bounded-credit certificate. That is
precisely what phase 1b (token language + clean accounting, caps 6-7)
tests, and the notebook confirms the 1.8 gate is not
information-blocked. Combined with the referee's C-term kill, the
campaign's state: one mechanism (information transport), one law
(rate = f(cap)), one open question (n-uniform compilation), one
experiment (phase 1b), gates unchanged.

## Phase 1b engineering log (2026-08-17)

Clean accounting is IN the compiled solver: values pack (credit,
stall) as q*128+s, zero-flip actions advance a bounded stall reset by
flips, flips price credit alone (notebook/phase1b-design.md). Legacy
mode byte-identical (1.8 cap-3 regression). VALIDATION GATES PASS:
clean (9,12,5) cap 3 feasible over the full 13,806-state space; clean
(5,7,3) cap 5 FEASIBLE at 10.5M explored states - the compiled solver
reproduces PR #9's independently-checked 5/3 result. Consequence: all
micro-cost-era sub-1.8 refutations are superseded where break-even
policies were involved; the 7/4 and 12/7 rungs under clean accounting
are genuinely open questions again, now running. Standing referee
rule: no NEW feasibility claim counts until the extended independent
verifier replays its certificate.

**Phase 1b, the third layer bites (2026-08-17).** The clean 7/4 cap-4
certificate passes the extended independent verifier (3,754 states,
outcome sets re-derived, credit inequalities at real costs, stall
subgraph acyclic) - but the CONCRETE model check fails telescoping by
five scale-units (charged 2053, budget 2048) on a real play. Exactly
the referee's predicted failure mode class: two symbolic layers can
agree while the concrete ledger disagrees. Either the checker's
micro-era cost model needs the clean extension, or the packed-value
solver/emission leaks a sub-flip constant. The 1.75n claim is
UNVERIFIED until this five-unit discrepancy is explained to zero.
The result remained unverified.

## PHASE 1 GATE: FIRED AND FULLY VERIFIED (2026-08-17)

The three-layer chain closed on the clean 7/4 certificate:
(1) solver: feasible at cap 4 over the full 528k-state space, negative
controls held (ratio 1.0 infeasible full-space; cap 2 infeasible);
(2) independent verifier (extended: real costs + stall-subgraph
acyclicity): 3,754 states replay clean;
(3) concrete model check (extended: flips-only ledger, termination
witnessed): every permutation n = 4..8 sorted within budget, worst
flips 6/7/11/12/14, status ok. The five-unit telescoping failure the
first concrete run caught was the checker's micro-era stall proxy
against the clean budget - diagnosed to zero, not papered over.

**f(n) <= (7/4) n + O(1), machine-verified end to end by this
repository's own pipeline.** Not the record - but the first new
verified bound since 1.8, won by accounting alone at four tokens with
the anonymize action still unplayed. The 1.8 frontier of the last
month was a micro-cost artifact. Phase 2 opens: the clean descent
(12/7, 5/3, 18/11 parity, then below) at caps 4-7.

**Night descent, rung verified (2026-08-17 23:0x): GATES PARITY AT CAP
FOUR.** clean (5,7,3) cap 4: solver feasible, independent verifier
passes (7,570 states, 16,437 outcome rows), concrete model check ok
(all permutations n=4..8, worst 6/7/10/12/15). f(n) <= (5/3)n + O(1),
the 1979 bound, machine-verified end to end from four tokens. The
evening's verified ladder: 1.8 -> 1.75 -> 5/3. Also solver-feasible
awaiting verification: 12/7 at cap 4. Next rungs in the night ladder:
18/11 (record parity) and 13/8, 8/5 (beyond the record).

**Peczarski (IPL 2026) extracted (2026-08-18).** Guarded blocks: none
below length 7, exactly six of length 7 (data/peczarski_guarded_
blocks.tsv) - our concrete adversary gadgets for stress tests and
seeds. Lower bound nudged to floor((15n+9)/14). The comments reveal
Rokicki and Amano actively bounding the hard families from above, with
Amano proving the Heydari-Sudborough stack sorts in ~15n/14: the known
hard families are nearly lower-bound-easy, independently supporting
the campaign's informational-wall thesis. Upper bound remains
unattacked by anyone.

**Amano (IEICE 2025) read in full (2026-08-18).** The Heydari-
Sudborough stack sorts in ceil((15/14)n+2) flips - the 8/7 conjecture
is DEAD and the strongest lower-bound family is tight. Two transfers:
(1) his proof form = an explicit inductive parameterized macro family
verified by pattern algebra + published code (gitlab.com/KazAmano/
pancake) - the worked precedent for writing a record-scale certificate
as parameterized families; (2) his search heuristic - defer the first
wastes as late as possible - is a concrete guidance upgrade for our
lazy explorer, queued next to champion seeding.

## The ready census (2026-08-19): the five-flip P2 mode exists in ALL
three compound families

Following the discovery (five-flip P2 replacements
on 3-1a-p and 3-1b-p, independently replay-verified here: same three
contractions, (-2,-1,5), surplus 11 at the published weights), the
full census over all 302 tight P2 leaves at depth 5 finds SIX ready
leaves: 3-1a-p, 3-1b-p, 8-1b-q, 8-1c-q, 9-1b-o, 9-1b-r - one or two
per compound family. The ready attachment mode is a structural feature
of every family, not an accident of section 3. The decisive question
is now concrete and machine-decidable: in the attachment-aware
successor graph over the 302 P2 leaves (exposed stock endpoint,
direct-vs-gap attachment, orientation parity, next-target position,
adversarial exits - the audit's cell language), does worst-case
recurrent play hit ready modes with positive frequency? Any positive
density breaks the record; provable avoidance sharpens the wall to its
final form. Three independent thinking passes have converged on this
same object (continuation-witness density); this is its empirical
face.

## The attachment computation, night session (2026-08-19)

Chain of results, each machine-checked and archived in data/night1/:
(1) All six ready leaves' five-flip sequences persisted and replay-
verified (data/ready_five_flip_sequences.tsv; multiple routes exist
per leaf). (2) THE READY SIGNATURE: both stock blocks top-named
(S~...T~) with the first attached to the anchor - every sibling
differing only by the second block's orientation (~T) is non-ready.
The mode bit is the campaign's orientation wall in its final,
binary form. (3) Mode census: ready is contained in (LL, attached):
6 of exactly 21 such leaves; a positional feature separates the six.
(4) Exit census: P2 exits hand the surviving stock's orientation
VISIBLY (mean 1.33 named blocks per exit) - the bit is not fully
anonymized at exit. (5) The flow argument: in the binding cycle
2P1+P2, both of P2's stocks are minted by the preceding P1 chases -
the player forms them. THE DECISIVE QUESTION collapses to: can P1
mint its block in a CHOSEN orientation within its own six flips?
If yes on a positive class, 2P1+P2' = 17 flips and 17/11 opens
pending coverage. The oriented-minting census over all 250 P1 leaves
is running (data/night1/oriented_minting_census.txt).

## MORNING SUMMARY (2026-08-20 night driver): the record path is OPEN

The oriented-minting census v2 (letter-tracked instrument, v1 logged
as flawed): 23 of 250 P1 leaves mint their block in EITHER orientation
within their own six flips, certificate-visibly, across all three
families (data/night1/oriented_minting_v2.txt). The 227 others mint
pairs whose ends exit anonymous or interior: the orientation is
physically player-set but certificate-invisible - the informational
wall at its sharpest point, and the door beside it. P1 five-flip
census: clean zero (no chase saves a flip; the arithmetic runs through
P2' only). Assembled state: every component of a 17/11 proof exists
and is expressible - both-way visible minting (23 P1 leaves), the
(LL, attached) gateway (21 P2 leaves), ready five-flip P2s (6 leaves,
replay-verified). REMAINING: coverage assembly - a case family routing
worst-case play through visible-steering P1s into ready P2s at
positive frequency, all adversarial branches covered. The ready-seeded
13/8 and 17/11 lanes (still deciding) are the mechanical search for
exactly that assembly; the alternative is hand-assembly Amano-style
over the 23+21+6 component set. No claim is made: the record checklist
gates everything.

**The placement censuses (2026-08-20, three instruments, all zero):**
within vector-exact six-flip P1 plays, the L-minted stock NEVER exits
with a visible singleton attached above it - not at the top, not
anywhere (data/night1/placement_census*.txt). Combined verdict of the
night: ORIENTATION is the player's bit (23 leaves, both ways, free);
ATTACHMENT is the adversary's bit (gap elasticity puts every arriving
top's neighborhood in hidden custody). The assembly design's safety
fallback reframes the endgame: observation is free under clean
accounting, the fallback branch costs baseline, the attached branch
saves one flip - so the adversary must refuse attachment EVERY round,
and each refusal spends real elements as junk. Whether Theta(n)
refusals are sustainable is the n-uniform compilation question in its
final, arithmetic form: the junk-budget ledger. The ready-seeded
lanes search exactly this branch structure; hand-side, the next
thinking target is the refusal-budget accounting (each refusal
element must itself later be chased - does refusing attachment
strictly increase the adversary's own future chase debt?).

**Refusal-budget ledger (2026-08-20, notebook/refusal-budget.md):**
acceptance density rho gives c = (18 - rho)/11; rho >= 1/8 already
beats the record at 13/8, and the restart law's cap-5 parking rate
(1/4) sits above that threshold. The seeded 13/8 lane is therefore
searching for the smallest interesting object in the campaign: an
eighth-density acceptance certificate at cap 5. The 17/11 direct
probe returned budget (expected; it demanded rho = 1). Referee
caveats logged: the parking-to-full-game transfer is an analogy, the
ready sub-signature reachability is unproven, junk recycling needs a
no-recycle invariant.

**Kill-and-pivot (2026-08-20 ~06:15):** the seeded 13/8 cap-5 lane was
killed after ~7 hours of silent decision fixpoint - the solver's
high-solve phase is a black box at this scale and that opacity is now
the blocking engineering debt. Pivot executed: solveHighPhase
instrumented (progress every 50M lift-steps), regression green, and
the SAME config relaunched on the instrumented binary - the next
cycles will show whether the fixpoint converges (hours) or thrashes
(the divergence signature), which decides between patience and the
checkpointed-solver build. The 17/11 direct probe's budget verdict
and the eighth-density framing stand.

**The instrumented verdict (2026-08-20 ~06:50): value iteration is
exhausted at frontier scale.** 6.7 billion lift-steps in ~30 minutes
with pending oscillating around 1.5M states - the high-solve fixpoint
THRASHES at seeded cap-5 13/8; the overnight 7-hour silence was this
loop. Lane killed. Consequence, and it is a clean one: the campaign's
compute frontier now runs through (a) the ASSEMBLY GAME - the
eighth-density question posed exactly over the component sets (23
steerable P1s x orientation choice, 21 gateway P2s, 6 ready P2s,
fallback P2s; succession edges from the audit machinery; adversarial
resolution) which is DOZENS of nodes and exactly solvable, and (b) a
strategy-improvement decision procedure if bulk solving returns. The
mathematics is now ahead of the brute compute, as it should be.

**The refusal-economy model: KILLED in thirty seconds, correctly
(2026-08-20 ~07:10).** src/assembly_game.py solved to rho* = 1/3 at
every cap - and the hostile referee immediately found the unjustified
rule: "full memory blocks fresh refusals" assumes tracking pins the
delivery neighborhood, but junk supply is global (n-scale) and
tracking is local (K-scale); with the rule corrected the toy yields
rho* = 0. The model is retained in the repo as a documented kill; the
measured restart law remains the quantitative evidence. The player
chooses a target and a cut. The initial permutation fixes the pancake
below each possible cut. Can one permutation make every choice bad?
The question remained open while work on the
mechanical path (strategy-improvement solver, hand-assembly over the
components) continued.

**Strategy improvement: two attempts, two honest gate failures
(2026-08-20 morning).** The min-side version stalls in local optima
(design flaw: SI is optimum-sound for the maximizer; my referee pass
missed it). The adversary-side dual also gate-fails (all three
known-feasible cap-4 rungs report budget; suspected exploration
ballooning via interned-state counting or an evaluation plateau -
symptoms logged, black-box debugging halted deliberately). The plain
clean solver remains the only validated decision procedure; SI stays
an option pending an independent test (clean si must reproduce
7/4, 12/7, 5/3 at cap 4 with verifier-passing certificates). The
day's honest standing: the mathematics (kernel question, component
sets, eighth-density framing) is ahead of the machinery; the
hand-assembly track and the checkpointed-solver build are the two
mechanical roads, both open.

**Connection table (2026-08-20): 120 permitted, 0 forced.** Every
S-P1 L-mint exit is head-compatible with every ready P2 entry (the
adversary PERMITS all connections - anonymity), and no exit strongly
subsumes into any entry (nothing is FORCED - the attachment bit, as
the placement zeros predicted). The assembly's entire content lives
between those two numbers, which is the delivery-point kernel in
tabular form. The hand assembly therefore needs intermediate
compounds converting permitted into forced; that design question remained open.

## Swing 13 (2026-08-19): the 3/2 batching route, verified and measured

The guarded continuation potential reduces to a
custody-density lemma |C| >= (4/11 + eps)m, which is our refusal-budget
ledger in different clothes: third independent reduction to the
delivery-point kernel. Work on 3/2 batching continued.

- Hunter arXiv 2211.14678 pinned: 3/2 proven two-sided, prefix-only
  open, "3/2 a natural barrier" (matches our capped prize [4/3, 3/2)).
- Their monotone batching identity VERIFIED at pancake level r<=6:
  r monotone bad joins cost 2r+1 flips total (debt 1, not r). Evades
  the pairing-attack 2.0 wall honestly (unbounded window).
- Their gap A (arbitrary-order consolidation <= 2r+1, A0 top)
  CONFIRMED EXHAUSTIVELY r<=4 in the strip model; bound tight; A0-top
  load-bearing (else 2r+2).
- Their gap B (free-pair boundary <= 2r+3) REFUTED as stated: worst
  debt is 2 (2r+5 at 3 spectators), witnesses recorded. Their own
  2r+4 estimate also beaten by adversarial placement.

The 3/2 program now rests on exactly one statement: discharge up to 2
units per free-pair chain ending against Case-3 surpluses, injectively.
Checker: src/check_three_halves_batching.py. Notes:
notebook/three-halves-attack.md.

Also this cycle: bridge scan verdict 0 bridges (20 S-P1 exits, 2
applicable leaves, none force a ready P2 entry). Single-compound
bridging is dead; the kernel is the route.
