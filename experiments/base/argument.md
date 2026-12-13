# A proposed 21/13 upper bound for pancake sorting

> **Historical note.** The [follow-up](../search85/README.md) updates the 8/5 counts. The [Lean proof](../../proof21/README.md) covers 21/13 with +22 in the numerator. The −6 here is conditional.

11 December 2026 · Research note and reproducible finite certificate

Let $P(n)$ be the largest, over permutations of $0,\ldots,n-1$, of the minimum number of prefix reversals needed to reach increasing order. The proposed bound for $n\ge2$ is

$$
\boxed{P(n)\le\left\lfloor\frac{21n-6}{13}\right\rfloor.}
$$

**Status.** This is a computer-assisted argument conditional on the symbolic run reduction, the coverage argument below and correctness of the finite checks. The code and certificates are available for scrutiny. Independent mathematical review and formal verification remain open. No priority claim is made. The resource being bounded is the number of flips. The search, verification and execution times are separate.

[PR #79](../../docs/13-8.md) currently states $\lfloor(13n+6)/8\rfloor$ at [eaefb8d](../../archive/13-8-revised/README.md). This work builds on the earlier [801e1e8 version](../../archive/13-8-initial/README.md), which used $+15$ and had 3,453 ordinary leaves. The current PR has 3,446. All case indices, code comparisons and certificate checks in this package refer to the pinned version.

The coefficient decreases by $13/8-21/13=1/104$. At $n=1{,}000$ the current PR's ceiling is 1,625 and the proposed ceiling is 1,614. These are worst-case upper bounds. The improvement on any particular stack can be different.

## The essential change

The earlier search treated every possible answer to a neighbor query as a separate obligation. But a singleton with neither neighbor yet exposed has **two** cyclic neighbors. We control which one to follow. We can examine both before executing a single flip. One successful choice suffices. So the genuinely difficult inputs are the intersections of the failures for both choices.

There are two results to check separately.

- The replacement plans alone give $13F\le21S+28B+24$, hence $P(n)\le\lfloor(21n+24)/13\rfloor$. This establishes the proposed coefficient without using the large signed finishing tables.
- A handoff to the earlier signed solver, together with a small initial saving, changes the numerator constant to $-6$. That part needs the additional lemma in the appendix.

## 1. Runs, information and flips

Use cyclic adjacency of labels modulo $n$. For $n>2$ a maximal run is a contiguous path along the label cycle. Its direction cannot change in the interior, since changing direction would repeat a label. Call the number of singleton runs $S$, the number of longer runs $B$, and their sum $m$. A longer run is called a block. Use the potential

$$
\Psi=21S+28B.
$$

One join releases 14 for two singletons, 21 for a singleton and block, or 28 for two blocks. A flip costs 13. A plan for a group of flips, called an episode, must join at least one pair of runs and release at least its cost. A terminal step is allowed a separate final allowance.

Keep one name for a singleton and the two physical endpoint names for a block, linked internally. Any unnamed sequence of whole runs is a gap and may be empty. Named external edges are cyclic label adjacencies. The target cycle compressed to known endpoints has degree at most two, and a cycle cannot close on only a proper subset of the target. A spanning cycle forces all gaps empty. Known adjacency across an exposed physical boundary contradicts maximality. The nontrivial trees involve at least three compressed endpoints. A stack of at most two elements can be sorted directly.

An endpoint observation tries every available named endpoint outside its run and both ends of a fresh block or a fresh singleton anywhere in each gap. A peek at one end of a gap has three possibilities, empty, singleton or block. These operations only inspect the input. They do not execute flips. The checker reconstructs these alternatives and requires equality of child-key sets.

Each recorded cut reverses a prefix of current objects, including the orientations of the objects. The verifier retains all named endpoints and splits the resulting word at every boundary without a known bond. A gap is an opaque reversible pair of markers. No cut is allowed to contain only gap markers. Substituting real runs into all gaps yields literal prefix reversals and never cuts inside a starting run. It is harmless for unrecorded adjacencies to form and later break. In the final word, the named chains and the uncut runs within gaps partition the stack into units. Maximal runs can only coarsen these units. Each additional join releases at least 14.

For a word of $d$ flips let $a,b$ be the decreases in the two named counts. Either decrease can be negative. The checker requires

$$
c=a+b\ge1,\qquad r=21a+28b-13d\ge0.
$$

The untracked content cancels in both counts. If $j$ extra joins occur on coarsening, the actual decrease in runs is $c+j$, and the actual saving above cost is at least $r+14j$.

## 2. Reduction to finite plans

The pinned [run classification and proof](../../archive/13-8-initial/PROOF.md) supply the initial partition. The package checks the 180 symbolic roots and reconstructs the branches. Here is why the actions outside the trees fit the new weights.

If the first endpoint has a cyclic neighbor at the top end of another run or at a singleton, one flip stopping just above that target joins them. This covers cases 1, 2, 4 and 5. If the first run is a block and its bottom endpoint points to another block, cases 6 and 7 join those blocks in two flips. For a target's top end, reverse the first block then stop above the target. For a bottom end, reverse through the target then flip that prefix minus the original first block. The budgets are at least 14 for one flip and 28 for two.

The remaining cases 3, 8 and 9 involve the top run $A$ and two other runs $D,E$ in physical order. Together these are one singleton and two blocks.

- In 3, the top singleton points to both block bottoms.
- In 8, the top block's first endpoint points to the bottom of $D$ and its last endpoint points to singleton $E$.
- In 9, the first endpoint points to the bottom of $E$ and the last points to singleton $D$.

If $D,E$ touch, use the three empty-middle trees. Otherwise write the initial word as $A,X,D,Y,W,E,Z$, where $Y$ is the run directly below $D$ and $X,W,Z$ are gaps. Simulate cuts $3,2,5,3$ for 3 and 9 or $6,5,5,3$ for 8 in the changing object partition. The result is $Y,W,M,X^R,Z$ with the three named runs merged into $M$. This releases 49. An extra join brings it to at least 63, enough for four flips. With no extra join, a direct fifth join involving a block releases at least 21 more, enough for five flips. Otherwise inspect the post-probe case and map the observed endpoints back to the original stack. The probe was read-only. In particular a top singleton with a singleton neighbor gives the families 3-1, 8-1 and 9-1.

One spanning block needs at most four flips to align the numerical break and direction, costing at most $28+24=52$. In the exceptional three-run terminal of case 3 the two block tops must also be cyclic neighbors. With first block length $l$, the cuts $1+l,l,1+l$ yield a single cyclic run. The PR also allows a four-cut variant. The implementation finishes in at most seven flips total, costing $91\le21+2\cdot28+24$.

## 3. Covering the failures

Of the pinned tree's 3,453 ordinary leaves, 386 miss the budget. Every one has $(a,b,d)=(5,-1,6)$, so it releases 77 against a cost of 78. The first table replaces all 386. In 377 an ordinary decision tree suffices. Nine replacements contain 16 deferred child positions. The checker accepts no deferred positions outside the specified handling below.

**First pair of choices.** In every deferred branch the root is in family 3-1 or 9-1. Let $H$ denote the chosen singleton neighbor of $Y$ in the simulated stack. The original tree peeks at a gap to expose a fresh singleton $X_0$ and observes one of its two neighbors $T$. The verifier checks the provenance of these names. Every failed choice of $T$ is a fresh singleton. The replacement then peeks at another gap. If it is empty, the deferred view already specifies this fact. Otherwise the peeked run $Z_0$ has an endpoint query. If it is a singleton, both of its choices must fail, so first intersect their views. If it is a block there is only one external choice at that endpoint. Now intersect failures for the two distinct choices of $T$, keeping the common names fixed.

**Intersection rule.** A view records an ordered subsequence of named runs, the slots that can hold omitted runs, and required target edges. Read two views left to right. The next physical run named in their union is either named in both, or named in one and inside a gap of the other. In the first case types must match, fixed names must agree and fresh names are identified in physical orientation. In the other two cases only a fresh run may pass the opposite gap. A new gap is possible exactly where both views permit it. Union the required edges. Reject a degree above two, a proper cycle or an exposed joined boundary. Drop gaps on a spanning cycle and check adjacency again.

Scanning any actual common realization proves completeness by induction on the number of named runs still to be read. Each next physical run fits one of those three alternatives. Anonymous runs do not affect that choice. Two distinct choices must have distinct destinations. Where destination order is fixed to earlier first, both orders of the input views are supplied. This applies also when both observed runs occur in the same gap. The slots-based cross-check instead assigns the entire second view to named positions or gap slots of the first, with monotonicity and compulsory adjacencies. It agrees in all 318 overlap calls, including the next step.

**Second pair of choices.** The first intersections yield 315 distinct canonical states. Of these, 310 have plans and five require another step. The checker retains all eight marked occurrences of the five keys, preserving which endpoints are $A,D,Y,E,H$.

Inspect the other cyclic neighbor of $Y$. If it is a block endpoint, enumerate its possible locations, including both ends in a fresh gap. If it is a singleton, it can also serve as $H$. Indeed, in case 3 the singleton $A$ already has both neighbors, and in case 9 singleton $D$ touches $Y$ physically and therefore cannot be its cyclic neighbor. The other core runs are blocks. Every eligible singleton outside the core remains a singleton after the probe because the probe has precisely its two declared joins. Either choice of $H$ is legal. A failure for both must belong to the overlap of two marked views for the same case, fixing exactly the core $A,D,Y,E$ and requiring distinct $H$'s. This time there are 112 final block cases and 6,086 final singleton cases. All 6,198 have complete plans.

The implementation tries the other $H$ by negating every label modulo $n$. This reverses the order of the two cyclic neighbors, leaves physical positions and runs unchanged and commutes with every prefix reversal. It uses the resulting cuts on the original labels.

| Finite check | Result |
|---|---:|
| Unchanged and replacement word occurrences | 99,277 |
| Ruled out by a forced physical adjacency | 7 |
| Remaining words also replayed on constructed stacks | 99,270 |
| Largest number of cuts in a word | 28 |
| Largest guaranteed run decrease in a word | 15 |
| Uncovered final cases | 0 |

All 315 intermediate keys and all 6,198 final keys were also reached through actual dispatch in a separate targeted test. These physical replays help test the program. The argument for arbitrary stack lengths uses the symbolic coverage and coarsening rules.

Each nonterminal episode strictly decreases $m$. Charging the final allowance just once therefore proves the first result, $13F\le\Psi+24$. Since $\Psi\le21n$, the coefficient follows.

## 4. Improving the constant

Use the earlier signed finishing lemma, proved in the appendix subject to its finite checks. For any stack with $m\ge6$, it supplies a plan with $8F\le\Phi-2$, where $\Phi=13S+17B$.

I claim that when $B\ge1$ and $m\ge6$, the combined algorithm gives $13F\le\Psi-3$. Induct on $m$. Write $D=S-3B=m-4B$.

**Handoff.** If $D\le9$, use the signed plan immediately. Then

$$
8(13F-\Psi)\le13\Phi-26-8\Psi=D-26\le-17.
$$

Integrality gives $13F-\Psi\le-3$. This includes $m=6$.

**Continue.** Otherwise $m\ge10+4B\ge14$. Use one new episode. A block persists because no original run is split. If at least six runs remain, the saving $r\ge0$ suffices for induction. Direct and probe actions use at most five flips, each creating at most one adjacency, so these always remain in range.

**Skipping the handoff.** Suppose a symbolic plan starts with $s_0,b_0$ named runs of the two types. The true incoming run count is at least

$$
L=\max\{s_0+b_0,\ 10+4\max(1,b_0)\}.
$$

To reach at most five runs, at least $\max(0,L-c-5)$ extra joins are necessary. The checker computes $r+14\max(0,L-c-5)$ for every affected word. The minimum over all checked words is 75. Only 27 is needed, since the small finish has excess at most 24. For the latter, use the one-block bound or substitute the appendix's excesses $6,9,4,3$ for $m=2,3,4,5$ into $8(13F-\Psi)\le D+13(8F-\Phi)$. This proves the claimed induction step even across a jump.

**Starting the algorithm.** For $n\ge9$, an initial block of length $l\ge2$ saves $21l-28\ge14(l-1)$ points against $21n$. This suffices when $m\ge6$. If $m\le5$, the saving is at least $14(n-m)\ge56$, covering the excess of 24 as well.

When all runs start as singletons, take three direct joins. The first two pair singletons because after the first join the next top cannot have both cyclic neighbors in the new length-two block. After the second join the new top was immediately above the selected target in a different maximal run. Its exposed endpoint cannot point to that target, now the bottom of the newest block. Thus a singleton top cannot point to two block bottoms, and a block top cannot point with its first endpoint to the sole other block bottom. The third join is direct. These three joins save at least three points and leave $n-3\ge6$ runs and a block. The handoff induction contributes three more. Breadth-first search with replay covers $n\le8$. This gives $13F\le21n-6$.

## 5. Experiments and the next barrier

Both the core and signed implementations were replayed on all 409,113 permutations of sizes 1 through 9. On 930 additional seeded random stacks of sizes 9 through 1,000, the signed implementation before the optional comparison used fewer flips than the pinned PR 273 times, tied 461 times and used more 196 times. The public `sort` function keeps the shorter valid plan. There is no runtime speed claim.

One deliberately selected 67-pancake test used 71 flips against 82 for both the pinned PR and the previous signed implementation. The input and prefix lengths are in `example.txt`. This example was selected for a large improvement among the first 240 generated candidates. It is separate from the random comparison.

A next candidate is $\Psi'=8S+11B$, with a cost of 5 per flip. Of 99,270 nonexcluded word occurrences, 12,025 fall short, corresponding to 11,679 distinct symbolic inputs. The supplemental search has verified replacement plans on 8,461 of them. **3,218 remain open.** No $8/5$ bound follows yet.

One obstruction is visible directly in the current plans. For arbitrary per-flip weights $u,v$ on singletons and blocks, the words of types $(3,1,7)$ and $(7,-2,7)$ require $3u+v\ge7$ and $7u-2v\ge7$. Twice the first plus the second gives $13u\ge21$. Reweighting these same words cannot improve the coefficient. The next search should focus on replacing the second type or exploiting information about the following episode. There are also 16 occurrences with $(13,0,21)$ which independently force the same inequality for this linear accounting.

The finite verification scripts require ordinary Python with assertions enabled. The most important points to review are the completeness of the overlap construction, the lifting of symbolic cuts through empty gaps and the inverse enumeration used in the signed finish. The additional physical tests and the second overlap implementation reduce the risk of a coding error. They do not constitute an independent review of the proof.

## Appendix · The signed finishing lemma

This section gives the argument for the earlier six-run lemma used in Section 4. Every reference to the PR in this appendix refers to the pinned 801e1e8 version.

Near the end, the original algorithm can first make one cyclic run and then spend up to four more flips putting the numerical break in the right place. Sometimes it is cheaper to aim directly at the identity while there are still several runs. The difficulty is that an episode can jump over the entire range in which an improved finish is available. The larger table catches every potentially expensive jump before it happens.

On the stack `0 3 1 6 4 5 7 8 2` the pinned PR uses 14 flips. A direct signed finish uses seven, with prefix lengths `2 4 6 5 8 9 3`.

### 1. Potential and the finite objects

Label pancakes from 0 to n−1. A run is a maximal contiguous string of cyclic neighbors in either direction. Let S count singleton runs and B count longer runs. Write Φ = 13S + 17B. Each PR episode of d flips reduces the number of runs and releases at least 8d points, subject to the PR's separate terminal conventions. The signed solver takes over before the three-run special termination. A spanning run can always be sorted in at most four flips.

Use one symbol for a singleton and two endpoint symbols for any longer run. Keep orientations. Suppressing interiors preserves the cyclic order of all these symbols and all joins between distinct runs. At a cut between the maximum and zero inside a block, split it into two nonempty ordinary intervals. Rank all ordinary intervals in increasing numerical order and give each a sign for its direction. A true singleton may ignore its sign. Both pieces of a split block keep a sign even if one has length one.

A signed move reverses a prefix of pieces and changes its signs. It lifts to flipping the sum of those piece lengths, with the length list itself reversed over that prefix. Thus a verified signed word sorts every realization of its key. A length-one physical flip can be dropped, as can successive identical flips in pairs. Varying the location of the numerical break inside a given initial block changes piece lengths but preserves the signed key. The only other break positions are between runs.

### 2. A stronger budget from six runs onward

For a stack with at least six maximal runs, the new rule aims to sort in F flips with

$$
8F \leq \Phi - 2.
$$

For two through six maximal runs, enumerate the type of each run, the cyclic ordering of runs with the first physical run as the anchor, both orientations of every block and every numerical rotation of the endpoint labels. Discard inputs already joined across a run boundary. The checker verifies the following maxima for the supplied plans. These are upper bounds for the plans, without an optimality assumption.

| Maximal runs | Signed plans | Maximum of 8F − Φ |
|---:|---:|---:|
| 2 | 8 | 6 |
| 3 | 118 | 9 |
| 4 | 1,288 | 4 |
| 5 | 19,816 | 3 |
| 6 | 356,848 | −2 |

Six is the induction base. For more than six runs, take a larger table entry immediately if present. Otherwise consider one PR episode. If at least six runs remain, induction and nonnegative episode slack suffice.

#### Episodes outside the ordinary certificate

- A one-flip direct join leaves at least six runs. For a two-flip block join the guaranteed slack is 1. If two joins occur, at least five runs remain and the extra join adds at least 9 points, covering the five-run excess of 3 with room to spare.
- The four-flip probe joins a singleton and two blocks into one block for a drop of 30. If it is executed because of an additional join, three joins leave at least four runs with slack at least 7. Four joins leave at least three with slack at least 16. These cover the table above. A prefix reversal creates at most one new adjacency.
- If the four-flip probe has exactly two joins and a favorable fifth flip follows, at least four runs remain. A block-block join gives slack 7, which suffices. A singleton-block join gives slack 3. Include these latter possibilities in the inverse enumeration below. There are three original hard cases. In each, a singleton on top after the probe can target the left end of a block in one of three gaps or the merged block. A block on top can target a singleton in one of three gaps. These give 3 × (4 + 3) = 21 templates. The target in the reversed region is reversed on mapping back to the input.

#### Ordinary leaves and the 21 additional templates

Keep every declared final chain together. Expand each opaque gap into its original runs in the correct order and orientation. Call the resulting pieces units. The units may still join each other. Let P be their potential before those extra joins and let σ = Φ − 8d − P. The untouched contents of gaps cancel. Thus σ is exactly the symbolic slack recorded by the PR, or 3 for the additional fifth-flip templates.

If there are at least six units, either induction applies directly or they join down to at most five runs. Each extra join releases at least 9 points. Reaching five runs saves at least 9 against an excess of 3. Reaching four or fewer saves at least 18 against a worst excess of 15, including the spanning run.

It remains to consider at most five units. For one unit the excess is at most 8 × 4 − 17 = 15. For two through five, repeat the compact enumeration, this time retaining boundaries that already join. Recombine into actual maximal runs and compute E = 8F − P using the small table, allowing four flips for one actual run. A compact cycle of two singleton symbols is irrelevant since a declared merge has produced a block. Only E > −2 can matter. The checker finds 82 exceptional shapes, comprising 13 with two units, 12 with three, 28 with four and 29 with five.

Whenever E − σ ≤ −2, the episode followed by the small finish meets the budget. For every other possibility, sort the **input** of that episode directly instead.

### 3. Covering all such inputs

For each ordinary leaf and each extra template, retain the input list, declared target edges, final oriented chains, oriented gaps and slack. Skip slack ≥ 17, sufficient even with one final run. Compare the output with each dangerous shape from Section 2.

1. Match each named chain to one unit of the same type. Assign the other units in every possible distribution to the gaps, preserving order and undoing any reversal on the way back. A gap may receive zero units.
2. Restore the complete sequence of retained input endpoints inside each chain, in the cyclic order prescribed by the matched orientation. If the numerical break is within that unit, try every internal boundary of the restored sequence. With a single spanning chain try both orientations and every rotation.
3. Map the resulting labels to the physical input order. Reject a missing declared target adjacency or a join between consecutive original runs. Test every surviving input of at least seven runs against the larger signed table.

Every real input gives such an assignment by following its actual pieces through the symbolic cuts. The physical cuts never split an original run or a declared chain. Any undeclared temporary joins can be ignored until the end. Conversely, an unnecessarily included input only adds a plan to verify. This argument uses the PR's correspondence between symbolic cuts and prefix reversals on actual maximal runs.

The checking enumeration finds 225,975 occurrences from ordinary leaves and 784 from the fifth-flip templates. They reduce to **222,661 distinct signed keys**, all covered with 8F ≤ Φ − 2. No required key has more than 14 pieces. This justifies skipping the table lookup above 14 runs. The generator assigns units recursively in output order. The checker separately enumerates how many went into each gap in input order and reconstructs the target cycle by sorting the oriented chains. They share the original leaf replay and the definitions of the compact shapes and fifth-flip templates.

Therefore any episode that could exceed the induction budget has a verified alternative from its input. Every other episode descends to fewer runs within budget. This proves the claimed six-run rule conditional on the reduction and finite checks.
