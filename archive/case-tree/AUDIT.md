# Independent coverage audit of the published 18/11 proof tree

Before running these audits, [install the external case file](PUBLISHED_18_11.md#setup).

**Verdict: COVERAGE CLOSED, EXECUTION OPEN.** The 2,296 archived leaf macros behind the standing
pancake-sorting record (Chitturi et al. 2009, `f(n) <= 18n/11 + O(1)`) replay,
and the reconstructed tree passes its forward check. The bounded all-role
audit now checks all 614 products induced by the reconstructed observation
schema and all 633 anchor-preserving realizations. It emits 574 routes,
classifies 40 coordinates as physically incompatible and retains no unresolved
coordinates. A second audit drops the inferred support and alias restrictions:
it treats every concrete child-only name as distinct, permits every subset to
coexist within one parent frame, and realizes optional fresh-role bonds. All
2,670 coordinates and 5,353 realizations close. A separate audit defines a new
maximal-run-endpoint observation operator and validates all 128 observation
nodes, 171 fresh role templates and 155 target-adjacency components.

The historical generator source is still absent, so its private schedule is not
claimed as recovered. The constructed operator removes that dependency. The
coverage audit exits cleanly, coverage routes execute, spectator lifting is
closed, and universal root redispatch is proved. A finer recurrence,
induction, and termination remain open gates.

## Layers

1. **Leaf arithmetic** (src/verify_published_certificate.py,
   pre-existing): every macro's flips, contractions and potential
   accounting replay byte-exactly against the SHA-pinned artifact.
2. **Tree reconstruction** (src/reconstruct_tree.py): the leaf names
   encode the dispatch tree (with mixed segments split into a
   digit level = the compound successor class). All 131 internal nodes
   reduce bottom-up under one observation language (locate an element:
   gap-position x shape x attachment, fused block-end forms,
   coincidence renames); the nine section roots are exactly the paper's
   nine Gates-Papadimitriou cases.
3. **Forward verification** (src/audit_forward_pass.py): every kept
   child is rebuilt exactly from its parent skeleton by placing the
   located letters into their classified cells: 2,380 exact, 18 obtained only
   by emptying explicit elastic gaps, 19 coincidence-class children set aside,
   1 documented exception (the unique * induction leaf 9-1c-p, verified
   separately), 0 failures.
4. **Partial grid coverage at fine granularity** (src/audit_tree_coverage.py,
   src/audit_cell_witnesses.py, src/audit_surplus_successor.py,
   src/audit_full_coverage.py): every generated single-letter cell is
   enumerated or discharged: witness leaves under sound subsumption
   (order-preserving embedding, injective adjacency-preserving letter
   maps, gap elasticity); the paper's own surplus-successor arithmetic
   (Table 1 region transforms for cases 3, 8, 9, verified against the
   printed intermediates; deficiency -2/11 + excess of successors
   2,4,5,6,7 >= 0); sibling-class routing; audited-subtree skeleton
   witnesses (recursive argument); gap elasticity for attached
   variants. Final counts: deep single-letter cells 4,312 missing from
   enumeration, all discharged (4,284 elastic, 28 witnessed), digit
   obligations 74/74 consumed and coincidence classes 19/19 legal. The 352
   historical first-two-role rows remain regression data. The replacement
   audit spans 36 maximal supports, 614 joint coordinates and 633 realized
   orderings. It validates stable atomic bonds, emits 574 discharged routes and
   rejects 40 incompatible coordinates, with none unresolved. The corrected
   census uses the reducer's observed-role count, so section roots and one
   placeholder-renamed single-role node are not misreported as joint products.
   Six genuinely multi-role nodes still use positional aliases. Five former
   blockers were anchor-shift artifacts: endpoint fusion must target the
   original parent before a same-anchor gap insertion. The other five had used
   four conditional-name erasures and one replayed repair; corrected gap
   backtracking now routes them directly to children or a global witness, so
   those fallbacks are no longer part of the emitted proof rows.
   The conservative known-role audit then expands all 72 node-role occurrences
   into 232 subsets, including the empty subset. It emits 2,410 routes, rejects
   260 incompatible coordinates and leaves none unresolved. Seven nodes with
   positional aliases are deliberately over-approximated rather than trusted,
   including the formerly excluded single-role alias node `9-1`. The 19
   coincidence children remain in their separate parent-changing merge audit.
5. **Constructed observation-role universe**
   (src/audit_observation_role_universe.py): every fresh target-adjacency
   component starts at either a named endpoint's unique target neighbor or the
   topmost eligible unnamed singleton/block endpoint after anchored and earlier
   free components. No eligible endpoint is the component-absent support.
   Later roles follow unique target neighbors. Such roles cannot be internal
   to another maximal run, and
   fresh-to-fresh bonds form a matching because a run has only two endpoints.
   An independent cell enumerator, support powerset and bond-matching generator
   agree with the coverage machinery at all 128 nodes. The historical generator
   is explicitly recorded as unrecovered.
6. **Concrete archived cut lifting**
   (`src/audit_concrete_cut_lifting.py`): all 15,915 archived markers split
   whole maximal-run objects or whole elastic gaps, give a positive physical
   prefix length, and project back to the certificate after whole-run reversal.
   An independent parser reproduces the census. Exactly 11,217 new junctions
   have two named endpoints; 4,698 contain a gap or anonymous endpoint and pass
   to the spectator-replay audit rather than being silently accepted.
7. **Spectator junction expansion and accounting**
   (`src/audit_spectator_junctions.py`): every boundary gap is expanded as
   empty or first-positive with singleton/block endpoint shape, and every
   unknown label branches into nonmerge/merge. The 4,698 sensitive transitions
   produce 67,136 branches. At `(1799,2395,1100)`, 16,326 merge branches pay the
   full prefix and may redispatch; 15,307 across 3,701 transitions retain debt
   and remain explicit carried-merge replay obligations. A second implementation
   reproduces every count. Later layers close these retained obligations.
8. **Single carried-merge suffix replay**
   (`src/audit_carried_merge_replay.py`): transport the accidental bond through
   each later archive reversal and planned contraction. Of 15,307 carried
   branches, 14,231 never cross a later cut and all pay at the archived leaf.
   The exact follow-up set is 1,076 split branches, 913 signatures across 607
   initiating transitions.
9. **Split erasure and nested-merge coupling**
   (`src/audit_split_merge_repairs.py`): 905 split branches can redispatch
   before the split, 150 can split and finish at a paying archived leaf, and
   21 return to the existing deficient P2-family corpus. A 4,376-case local
   bond truth table checks the induction step: archived bonds are never cut,
   temporary accidental bonds may be erased, and every surviving or nested
   bond only coarsens the archived final partition. The SS, BS and BB
   coarsenings all lower both relevant potentials. This closes spectator
   physical replay and score dominance, but not attachment-mode successor
   congruence.
10. **Typed executable coverage edges**
   (`src/audit_executable_coverage_routes.py`): every one of the 4,386
   single-letter coverage obligations and 11 joint-class cells receives an
   exact zero-flip controller target. The result has 94 dispatch targets,
   4,271 physical macro targets and 32 surplus-root redispatches. Exact letter
   maps are retained, all structural entailments replay, and the special
   induction leaf is excluded. A separate implementation reconstructs the
   full 4,397-edge census. This closes coverage-route execution, not the later
   tight-exit successor quotient.
11. **Concrete nine-case root classifier**
   (`src/audit_root_case_classifier.py`): the top maximal cyclic run and the
   endpoint types of its two outside target neighbors form an exhaustive
   decision tree. Singleton tops give cases 1 through 3; block tops give cases
   4 through 9. An independent implementation proves exactly one predicate is
   true and reproduces all 409,104 permutations of sizes four through nine,
   including 409,026 nonterminal stacks and every root case. This makes all
   nine root dispatch routes and all 1,540 tight-exit returns executable in the
   universal root mode. It does not prove a finer attachment congruence.
12. **Nine-root-case ratio quotient**
   (`src/compile_root_case_ratio_graph.py`): all 2,295 physical leaves are
   routed from their root section to every next root case allowed by exact
   visible evidence or exposed top shape. The result has nine states and
   18,264 edges, with 276 visibly exact targets. Two exact P2 edges,
   `3-3a-o` and `3-3h-j`, are case-3 self-loops with `(L,R)=(0,11)`.
   `src/verify_root_case_ratio_graph.py` independently reconstructs the graph
   from the raw certificate, and the independent ratio-proof checker accepts
   the obstruction. This rules out root-case state alone, not a finer
   attachment quotient.
13. **Exact case-3 obstruction replacements**
   (`src/audit_case3_obstruction_replacements.py`): the two exact self-loop
   sources admit cuts `(10,11)` and `(8,9)`. Each two-flip macro creates the
   planned `~T` to `S~C` block merge and has vector `(-1,0,2)`, published
   surplus 2, exposure 5, and near-record gain 195. The only first-cut
   spectator merge is carried inside the entire gap crossed by the second cut;
   it cannot split and all SS, SB and BB variants improve the score. A separate
   implementation replays both macros and the carry geometry.
14. **Repaired quotient frontier**
   (`src/compile_repaired_root_case_ratio_graph.py`): replacing the two exact
   P2 edges leaves 18,280 full conservative edges and 274 visibly exact edges.
   The exact frontier has maximum ratio 8, stable `m=60`, and candidate
   coefficient `1079/660`; the independent ratio verifier accepts its credits
   and cycle witness. The full graph still has 18,006 unresolved target edges
   and a conservative zero-surplus obstruction, so the frontier certificate is
   not a general upper bound.

## Reproduce

```sh
PYTHONHASHSEED=0 python src/audit_tree_coverage.py
PYTHONHASHSEED=0 python src/audit_cell_witnesses.py
PYTHONHASHSEED=0 python src/audit_joint_products.py
PYTHONHASHSEED=0 python src/audit_observation_marginals.py
PYTHONHASHSEED=0 python src/audit_known_role_supports.py
PYTHONHASHSEED=0 python src/audit_observation_role_universe.py
PYTHONHASHSEED=0 python src/audit_concrete_cut_lifting.py
PYTHONHASHSEED=0 python src/verify_concrete_cut_lifting.py
PYTHONHASHSEED=0 python src/audit_spectator_junctions.py
PYTHONHASHSEED=0 python src/verify_spectator_junctions.py
PYTHONHASHSEED=0 python src/audit_carried_merge_replay.py
PYTHONHASHSEED=0 python src/verify_carried_merge_replay.py
PYTHONHASHSEED=0 python src/audit_split_merge_repairs.py
PYTHONHASHSEED=0 python src/verify_split_merge_repairs.py
PYTHONHASHSEED=0 python src/audit_executable_coverage_routes.py
PYTHONHASHSEED=0 python src/verify_executable_coverage_routes.py
PYTHONHASHSEED=0 python src/audit_root_case_classifier.py
PYTHONHASHSEED=0 python src/verify_root_case_classifier.py
PYTHONHASHSEED=0 python src/compile_root_case_ratio_graph.py \
  --graph-out /tmp/root_case_ratio_graph.tsv
PYTHONHASHSEED=0 python src/verify_root_case_ratio_graph.py \
  /tmp/root_case_ratio_graph.tsv
PYTHONHASHSEED=0 python src/audit_case3_obstruction_replacements.py
PYTHONHASHSEED=0 python src/verify_case3_obstruction_replacements.py
PYTHONHASHSEED=0 python src/compile_repaired_root_case_ratio_graph.py \
  --graph-out /tmp/repaired_root_case_graph.tsv \
  --exact-subgraph-out /tmp/repaired_exact_frontier.tsv
PYTHONHASHSEED=0 python src/verify_repaired_root_case_ratio_graph.py \
  /tmp/repaired_root_case_graph.tsv /tmp/repaired_exact_frontier.tsv
PYTHONHASHSEED=0 python src/audit_full_coverage.py
PYTHONHASHSEED=0 python src/audit_forward_pass.py
```

`audit_full_coverage.py` is the fail-closed grid entry point. It reruns phase 1
directly, discharges every one of its 4,386 single-letter obligations through
the deep or digit-level checks, composes the marginal, support and constructed
role-universe audits, then exits 0 with `VERDICT: CLEAN`.
`audit_forward_pass.py` separately checks that reconstructed parents regenerate
every retained child.

The parent-derived marginal audit conservatively checks 3,124 possible cells
for 69 raw roles at the 28 reconstructed multi-role nodes. Of 2,709 cells not
seen in archived children, all discharge: 827 by gap elasticity and 1,882 by a
global leaf witness. An earlier run incorrectly retained 294 because the
subsumption matcher stopped at the first structural gap embedding even when
that embedding later failed adjacency. Adjacency is now checked inside the
backtracking search, with a regression case for the missed later embedding.
This follows the horizontal expansion described in [Chitturi's dissertation](https://www.researchgate.net/profile/Bhadrachalam-Chitturi/publication/308524758_ON_TRANSFORMING_SEQUENCES/links/57e64be408aed7fe4667bb11/ON-TRANSFORMING-SEQUENCES.pdf): add an object known to exist and split on its possible positions.

The known-role support audit removes the next assumption rather than trying to
justify it from positive leaves. Within each unchanged parent frame, it treats
concrete aliases as different roles that may all coexist, enumerates every role
subset, and realizes compatible fresh-to-fresh bonds as both bonded and
separate. All 2,670 observed-cell coordinates route. This proves that neither
the inferred ordinary support combinations nor the positional aliases are a
blocker. On its own it cannot prove anything about the missing generator. The
constructed observation audit instead defines the controller's allowed role
constructors and proves their type vocabulary exhaustive.

The joint audit is not a search over concrete permutations. It hard-stops above
64 support strata, 10,000 coordinates or 120 orderings for one coordinate. The
current certificate stays at 36, 614 and 2 respectively. The marginal audit
separately caps itself at 64 nodes, 160 roles and 20,000 obligations. The
known-role support audit caps itself at 64 nodes, eight roles per node, 512
subsets, 10,000 coordinates and 50,000 realizations; the current census is 29,
six, 232, 2,670 and 5,353.

## Assumptions and imported premises

- Letters encode adjacency only: consecutive letters and bonds declare
  target adjacency; partner names are assigned positionally; no global
  cyclic order constraint. (The audit only closes under this reading;
  the alternative reading provably contradicts the artifact.)
- `_` denotes zero or more hidden elements (gap elasticity), confirmed
  by the forward pass and the paper's own sub-case text.
- Table 1 deltas are cross-checked in data/gp_case_accounting.tsv. Root
  dispatch completeness is imported from the paper's elementary nine-case
  lemma rather than independently derived here.
- An audited subtree's skeleton covers every configuration matching it. The
  constructed controller uses only the checked endpoint-role constructors; no
  claim is made about the unavailable historical generator's private schedule.

## What the audit revealed about the record itself

- The compound structure IS successor restriction: family x-y = "debt
  case x whose post-flip configuration is class y", enumerated only for
  the four deficient successors y in {1,3,8,9}; surplus successors are
  covered by arithmetic with no tables. The famous deficiency sub-cases
  ((3-1a/b/c), (3-3a/h), (8-1b/c), (8-8c), (9-1a/b/c)) are exactly the
  breadth-expanded deep subtrees.
- Tight-leaf census by family (data/audit_tight_census.txt): 498 of the
  558 zero-slack leaves sit in the (x-1) chase-pair families (3-1: 145,
  8-1: 183, 9-1: 170), containing all 250 P1 chases; the y in {3,8,9}
  families carry only P2 consolidations. Self-succession of these
  compounds pins the constant exactly: P1 (1,-5,6) gives 5a - b >= 6c,
  P2 (-2,-1,6) gives a + 2b >= 6c, and 2 P1 + P2 forces 11a >= 18c,
  i.e. ratio >= 18/11.
- The paper itself considered and rejected the natural next step,
  triple compounding ("(3-3-1), (3-3-3), ... results in a very large
  number of sub-cases"), choosing breadth expansion instead. Beating
  18/11 inside this architecture therefore requires exactly one of:
  deeper compounding (the successor-restriction door all our swings
  converged on), richer state language for the recurrent P1/P2 pairs
  (endpoint anonymization / orientation banking), or new accounting
  features. The verified leaf arithmetic and reconstructed structure provide a
  substrate for those routes. Concrete universal execution remains open.
