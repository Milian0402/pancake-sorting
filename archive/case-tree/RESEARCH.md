# Performance research

Here, “fastest” has two meanings: the smallest asymptotic flip bound and the fastest way to search for a universal proof. The session produced strong evidence for a `4n/3 + O(1)` candidate, but it did not finish the arbitrary-`n` coverage theorem.

## Strongest candidate

Let `S` be the number of singleton cyclic components and `B` the number of nonsingleton cyclic blocks. Use the integer-scaled potential

```text
P = 4S + 6B
```

A macro of `d` flips pays when

```text
3d + P(after) <= P(before).
```

Since each block contains at least two pancakes, `P/3 <= 4n/3`. Universal coverage by paying macros would therefore prove `f(n) <= 4n/3 + O(1)`.

The research session reported:

- exhaustive success for every permutation through `n = 12`;
- a target-dihedral quotient reducing `12!` permutations to 19,958,400 exact orbits;
- 17 unresolved orbits at depth 8, six at depth 9, and zero at depth 10;
- failure of the more aggressive `5n/4` potential on exactly 22 permutations at `n = 11`, all in one target-dihedral orbit;
- a representative obstruction `(1,3,2,4,9,10,11,6,7,8,5)` for which `4/3` pays exactly;
- a paying 18-flip macro for the earlier size-55 singleton obstruction.

These are computational results from the research session. The exact search source is included, but the full runs have not been independently reproduced in this repo.

## Chain-enhanced potential

The difficult cases suggested keeping a small amount of global chain credit. Let `H` count adjacent, equally oriented blocks whose relevant target endpoints are separated by three positions. The scaled potential becomes

```text
P_H = 4S + 6B + 2H
```

with the same flip cost `3`. Because `H <= B - 1`,

```text
P_H <= 4S + 8B - 2 <= 4n - 2.
```

So the extra term does not worsen the `4/3` asymptotic coefficient. It stores credit in the geometry behind the hard four-flip cases.

For the parameterized hard-chain family

```text
(1,2,2r,2r+1,2r-2,2r-1,...,4,5,3),  r >= 4,
```

the fixed macro

```text
2, n-3, n, 3, 2, n-2
```

reduces `P_H` by 22, paying for six flips at cost 3 each with a surplus of 4. This handles the entire chain family without increasing search depth as the chain grows.

## Making the computation fast

The useful speedups are algorithmic:

1. Work on universal symbolic cases, not every concrete permutation.
2. Quotient exact finite searches by target-cycle rotation and reflection.
3. Pack symbolic states into fixed-width words and use a flat epoch-reset hash table for dominance.
4. Precompute quotient transitions once, then run the potential calculation as a small integer dynamic program.
5. Use beam search to find a paying macro quickly. Send only unresolved cases to bounded safe DFS.
6. Stop trying to prove that no shorter macro exists. If a macro is not found cheaply, expand that symbolic leaf.
7. Shard by stable case ID across cores or machines. The cases are independent until result merge and replay.
8. Replay every retained path with `verify_certificates`; search and verification should not share the packed search implementation.
9. Close the tree under `(A,B,C) = (18,24,11)` first. Reweight the same closed tree afterward and expand only newly failing leaves.
10. Stage the search shapes cheapest first and let each stage see only what the cheaper ones failed on: shallow iterative deepening, then complete best-first, then a width-limited beam, then the exhaustive fallback. Almost half the level-4 cases never need more than the first stage, and the shapes disagree about which hard case they can settle, so no single one of them should be run alone.
11. Carry the counters, do not recompute them. A flip merges at most one pair, because a collapsed state has no mergeable adjacent pair and a prefix flip creates exactly one new adjacency, so singleton, block, per-component and future-gain counts update in constant time per flip.

For local native builds, `-O3 -DNDEBUG -march=native` is appropriate. The exact scanners also use OpenMP when compiled with an OpenMP-capable compiler.

## Measured search speed

One machine (Apple M5 Max, 18 cores, Apple clang 21, `-O3 -DNDEBUG -march=native`), one input: all 32,321 level-4 cases under `(A, B, C) = (18, 24, 11)`.

| search | threads | wall time | resolved | left unresolved |
| --- | --- | --- | --- | --- |
| `symbolic_beam 16 2000 18 24 11 3` | 1 | 420 s | 29,890 | 2,431 |
| `symbolic_dfs_safe 9 2000000` on those 2,431 leftovers | 1 | 403 s | 30 more | 2,401 |
| both together, the documented pipeline | 1 | 823 s | 29,920 | 2,401 |
| `symbolic_fast` | 1 | 525 s | 30,007 | 2,314 |
| `symbolic_fast` | 18 | 41 s | 30,007 | 2,314 |
| `symbolic_fast -beam-variants 1 -safe-nodes 0` | 18 | 13 s | 29,948 | 2,373 |

`symbolic_fast` resolves every case the pipeline resolves, by case id, and 87 the pipeline does not. `verify_certificates` replays all 30,007 retained paths and reports zero errors. Output is byte identical at one thread and at eighteen.

Three effects are stacked in that table, and they are worth separating.

Rate: on one core `symbolic_fast` generates 16.5 million states per second where `symbolic_beam` generates 6.1 million, from the unpacked working state, the carried counters, and testing the paying condition at move generation instead of one frame deeper. Counts are comparable here because both count generated states; the safe DFS counts visits instead, so it does not belong in this comparison.

Spend: it uses that rate to search more, not less. 8.7 billion states against the beam's 2.6 billion, which is where the extra 87 cases come from.

Cores: cases are independent, so eighteen of them run at once, and that is the remaining factor of 12.8 between the one-thread and eighteen-thread rows. Peak memory is 144 MB on one thread and 2.1 GB on eighteen, so `-j` doubles as the memory knob.

### Where the level-4 time goes

| stage | cases it resolved | nodes | CPU seconds |
| --- | --- | --- | --- |
| iterative deepening | 14,988 | 35 M | 2 |
| best-first | 12,502 | 253 M | 21 |
| beam | 2,508 | 772 M | 108 |
| exhaustive fallback | 9 | 40 M | 4 |
| still unresolved | 2,314 | 7,568 M | 603 |

Over eighty percent of the work is spent on cases that end up unresolved, which is unavoidable in this shape: a case is only known to be hard once every search has failed on it. That is the tradeoff the budget flags exist for. Cutting the tail with `-beam-variants 1 -safe-nodes 0` is the cheap sweep; the defaults are the thorough one. Point 6 above argues for the cheap sweep and then expansion, because an unresolved level-4 leaf costs thousands of level-5 cases to expand, which is worth far more than the seconds saved.

None of this closes the tree. 2,314 level-4 leaves remain unresolved and still have to be expanded, and coverage for arbitrary `n` is untouched by any of it.

## The 49/30 diagnostic and the level-4 obstruction set

The weights do not have to be guessed. Every retained certificate reduces to a constraint vector `(dS, dB, d)`, the drops in singletons and blocks against the flips spent, and the paying condition `A*dS + B*dB >= C*d` is linear in the weights. With `C` normalized to 1, the asymptotic coefficient is `max(A, B/2)`, so minimizing it over the retained certificates is an exact rational LP. `src/lp_weights.py` does this with no dependencies; the run below is over the 30,007 level-4 certificates in `data/paper_l4_18_fast.tsv`.

```sh
python3 src/lp_weights.py data/paper_l4_18.tsv data/paper_l4_18_fast.tsv \
    data/paper_l4_49_66_30.tsv --vectors-out data/paper_l4_18_vectors.tsv
```

### The retained 18/11 macros cannot be reweighted

The 30,007 certificates collapse to 40 distinct constraint vectors, recorded in `data/paper_l4_18_vectors.tsv`. The LP optimum over them is exactly `18/11`, with zero slack: 5,752 cases are tight at `(18, 24, 11)` and four vectors are binding. Two of those suffice for a hand proof. The macro families `(dS, dB, d) = (5, -1, 6)` and `(1, 2, 6)` require

```text
5A - B >= 6C
A + 2B >= 6C
```

and doubling the first inequality and adding the second gives

```text
11A >= 18C.
```

So no weight choice supports a coefficient below `18/11` on these certificates. Improvement has to come from different macros for the pinned cases, not from different weights.

### Re-searching at 49/30 weights

Most pinned cases do have alternative macros. One search of the full level-4 file at the `49/30` target (44.7 s on the same 18-core machine, 9,772,586,413 states):

```sh
./symbolic_fast data/paper_l4_18.tsv l4-49-66-30.tsv -A 49 -B 66 -C 30
./verify_certificates data/paper_l4_18.tsv l4-49-66-30.tsv 49 66 30
```

29,765 of 32,321 cases pass, a strict subset of the 18/11 pass set, and the verifier reports `verified=29765 unchecked=2556 errors=0`. The results are in `data/paper_l4_49_66_30.tsv`. The LP over this certificate set supports `t = 31/19`, about `1.6316`, already better than the `49/30` the search aimed for, with binding vectors `(6, 1, 12)` and `(7, -2, 7)`. Each loop of search and reweighting mechanically improves the feasible coefficient on the cases it still covers.

### 242 persistent unresolved cases

Exactly 242 cases pass at `(18, 24, 11)` but found no certificate at `(49, 66, 30)`. Their ids are in `data/paper_l4_49_66_30_obstructions.txt`. A rerun of just those cases at roughly 25 times the default budgets, including bounded exhaustive search to depth 12, resolved none of them (4,605,155,588 states, 19.2 s on 18 cores):

```sh
./symbolic_fast obstruction-cases.tsv out.tsv -A 49 -B 66 -C 30 \
    -deepen 8 -deepen-nodes 2000000 -astar 24 -astar-nodes 50000000 \
    -beam 24 -beam-width 20000 -safe 12 -safe-nodes 100000000
```

These are candidate obstructions, not proven ones. Depth-12 failure at that budget is strong evidence, but it is not an impossibility certificate, and macros deeper than the search limits remain possible. They are why the disjunctive LP over the union of both certificate sets stays pinned at `18/11`: remove them and `49/30` becomes feasible on everything else.

The concrete consequence: the case set an expander must handle to certify `49/30` at level 4 is the 2,314 unresolved cases in `data/paper_l4_18_fast.tsv` plus these 242, or 2,556 in total.

## Expansion to level 5

The expander and its independent checker exist now: `src/expand_cases.py` and `src/check_expansion.py`. Because the historical expansion rule is not recorded in this repo, they commit to an explicit formalization, written out in the expander's docstring: tokens map in order to disjoint maximal value-runs of a concrete stack, anchored at the top; gaps are arbitrary possibly-empty segments; `nu` maps node ids to values injectively, edges assert value adjacency, undeclared pairs are unknown; a closed endpoint (a new fifth column, ignored by the C++ searchers) asserts its outward neighbor does not exist. Certificate soundness under this reading needs only start-state maximality, which is why the existing level-3 and level-4 certificates remain sound under it.

Expansion branches one free endpoint `u` on where the element with the missing neighboring value sits: nowhere (closure), at a free tracked endpoint (one new edge), or untracked in one of the gaps as a singleton or either orientation of a block endpoint (fresh token plus one new edge). The docstring carries the coverage argument. The checker is deliberately independent: it shares only the file format, and it verified three ways with zero failures: an exhaustive model check over 4,422 small synthetic parents against every stack through `n = 7` (470,446 matching parent and stack pairs, no coverage holes, no validity breaks), a structural check of all real children, and 50,820 constructively sampled stacks across all real parents, each required to match some child.

### Fifteen level-4 cases are vacuous

The checker's first catch was in the inputs, not the expansion. Fifteen of the 2,314 unresolved level-4 cases, listed in `data/paper_l4_vacuous.txt`, contain a four-cycle of adjacency edges. In `q1976` the edges `1-8, 1-9, 4-8, 4-9` say that ids 1 and 4 have the same two value-neighbors, which forces `nu(1) = nu(4)`, and two distinct elements cannot share a value. These cases match no permutation, so no search could ever resolve them; they discharge by inconsistency. This holds under a cyclic-adjacency reading too, where such a cycle forces `n = 4` against the dozen or more tracked elements these cases carry. The searchable frontier is therefore 2,541 cases, not 2,556.

### One round of expansion, searched at both weights

The 2,541 remaining frontier cases expanded into 61,961 level-5 children (mean fan-out 24.4), recorded in `data/paper_l5.tsv` with parent ids in column 2 and closures in column 5. Searching all of them with default budgets on 14 threads:

| weights | pass | unresolved | wall time | verifier |
| --- | --- | --- | --- | --- |
| `(18, 24, 11)` | 41,342 (66.7%) | 20,619 | 803 s | `verified=41342 errors=0` |
| `(49, 66, 30)` | 38,198 (61.6%) | 23,763 | 988 s | `verified=38198 errors=0` |

Results are in `data/paper_l5_18_fast.tsv` and `data/paper_l5_49_66_30.tsv`; `src/closure_accounting.py` reproduces the numbers below.

A parent is discharged only when all of its children are. At `(18, 24, 11)` exactly 242 parents closed, and they are precisely the 49/30 candidate obstructions, which pay at these weights themselves, so this is expected and not progress. Of the 2,299 genuinely unresolved parents, none closed, and none can close in a single round by construction: every parent gets a close-child whose tokens and edges equal its own, the searchers ignore the closure column, so that child inherits the parent's failure. The informative number is that 767 parents at `(18, 24, 11)` (793 at `(49, 66, 30)`) are blocked by their close-child alone, with every substantive child certified.

### Where this leaves the tree

The round-2 frontier at `(18, 24, 11)` is 20,619 cases, 8.1 times this round's parents (the historical level-3 to level-4 step multiplied unresolved cases by 19.9, under a different, unrecorded expansion rule). The tree is still diverging under search plus this expansion alone. The two highest-leverage next steps are now concrete rather than speculative: first, a boundary discharge, since closures are pure information the searcher currently cannot use, and 767 parents, thirty percent of the true frontier, are one boundary argument away from closing; second, a better choice of which endpoint to expand, since the current rule takes the first free endpoint in token order.

## The weight ladder: verified support for 13/8

Alternating search and the weight LP descends. Each rung searches the full level-4 file at the previous rung's optimal weights, then reoptimizes over the union of all certificates found so far.

- Rung 0: `(18, 24, 11)`, coefficient `18/11 = 1.63636`.
- Rung 1: searching at `(49, 66, 30)` gives certificates supporting `31/19 = 1.63158`.
- Rung 2: searching at `(31, 42, 19)` returns the identical pass set and the identical LP optimum. At default budgets the alternation has a fixed point at `31/19`, held by 770 cases whose only vectors are `(6, 1, 12)` and `(7, -2, 7)`.
- Rung 3: the fixed point is a budget artifact. At 25x budgets and `(13, 18, 8)` all 770 crack, with mean certificate depth 11, replay verified.

The union then supports `t = 13/8 = 1.625` over every covered case. `data/paper_l4_13_18_8.tsv` holds one `(13, 18, 8)`-paying certificate per case, merged from the rungs, and the independent verifier confirms it whole:

```text
verify_certificates data/paper_l4_18.tsv data/paper_l4_13_18_8.tsv 13 18 8
cases=32321 results=29765 verified=29765 unchecked=0 errors=0
```

For scale: Gates and Papadimitriou is `5/3`, the published `18/11` sits 1.82 percent below it, and `13/8` sits 2.50 percent below it and 0.70 percent below `18/11`. This is not a bound. It is machine-verified support: every one of the 29,765 covered level-4 cases has a paying macro under the potential `13S + 18B` at flip cost 8. A bound follows only if the whole tree closes at these weights.

The descent stops just below. At `(8, 11, 5)`, coefficient `1.6`, only 73 of the 511 cases binding at `13/8` crack at 25x budgets (verified, zero errors); the 438 in `data/paper_l4_13_8_floor.txt` hold the floor. They are the concrete target set for any richer potential. At the `4/3` candidate weights `(4, 6, 3)`, 10,747 of 32,321 level-4 cases already pay at default budgets, exactly one third.

## The closure verdict

Three independent measurements say the tree cannot be closed by search plus this expansion alone.

First, the frontier is structure limited, not budget limited: of a 200-case sample of the 18/11-unresolved level-4 frontier, exactly 2 crack at 25x budgets. Second, the per-round growth is stable: expanding the frontier and searching the children left 8.1 times as many open cases as parents in round one, and again 8.1 times in round two on the close-child subtree. Third, a fully self-contained tree grown from the trivially sound three-case root (the top of any stack is a singleton or a block in one of two orientations) shows the same signature from birth: its open frontier over five rounds is 5, 11, 56, 377, 3,386, multiplying by roughly nine per round, with certification stuck near one third of children and the simple endgame discharge (a single block with both endpoints closed spans the whole range) retiring only the terminal leaves.

Everything a proof needs except one ingredient now exists and is machine checked: a sound root, coverage-checked expansion, independently replayed leaf certificates, and the envelope arithmetic. The missing ingredient is a discharge argument for the structure-limited cases, the boundary-closure subtrees above all, and that is mathematics, not compute. The two recorded target sets for it are the 438 floor cases and the close-child chains, which at level 5 alone hold 767 otherwise fully certified parents.

### Reproducibility gap

The level-3 case definitions are not in this repo. `data/paper_l3_beam18_full.tsv` holds results and paths only, so its 5,084 certificates cannot be replayed or entered into the LP, and the binding structure at level 3 is unknown. Recovering those definitions from the source discussion is required before any closed-tree claim.

## Included tools

- `symbolic_fast.cpp`: the fastest certificate search here, and the one to run first. Staged deepening, best-first and beam search, all cores, one output file.
- `exhaustive_dihedral.cpp`: exact quotient search over concrete permutations, with precomputed prefix-flip transitions.
- `compact_scan_hardlink_lengths.cpp`: exact abstract-state scanner for arbitrary block-length patterns and the `H` term.
- `symbolic_beam.cpp`: fast certificate discovery.
- `symbolic_dfs_safe.cpp`: bounded exhaustive fallback for unresolved symbolic cases.
- `verify_certificates.cpp`: readable, independent replay and potential checking.

The remaining mathematical blocker is still coverage: every arbitrary large permutation must fall into a verified paying structural case or into a recursively expanded child case. Finite exhaustive success alone does not prove that.
