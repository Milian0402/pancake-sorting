# Pancake sorting · self-review of the 21/13 claim

> **Historical note.** This review covers the earlier Python proposal. See the [current comparisons](../README.md) and the [separate Lean proof](../../proof21/README.md).

11 December 2026 · Ordinary unsigned permutations · Prefix reversals only

**My assessment.** I found no counterexample to the proposed worst-case bound ⌊(21n − 6)/13⌋. I would circulate it as a computer-assisted result for independent review. The evidence supports a better general flip guarantee than [PR #79](../../docs/13-8.md). It does not establish optimality or world priority. On some inputs the PR uses fewer flips, and its Python implementation was faster in my timing tests.

I also found a way to earn one more point in the opening, conditional on the same finishing lemma. The proposed refinement is ⌊(21n − 7)/13⌋. It changes the rounded cap at sizes 17, 30, 43 and every 13 thereafter. The extension and its tests are separate from the archived result.

## Which records are comparable?

| Method | General upper bound or leading coefficient | Cap at n = 1,000 |
|---|---|---:|
| [Chitturi et al., 2009](https://www.sciencedirect.com/science/article/pii/S0304397508003575) | 18/11 ≈ 1.63636, plus a bounded additive term | — |
| [PR #79 at eaefb8d](../../archive/13-8-revised/README.md) | ⌊(13n + 6)/8⌋ | 1,625 |
| Archived proposal | ⌊(21n − 6)/13⌋ | 1,614 |
| Separate opening refinement | ⌊(21n − 7)/13⌋ | 1,614 |

The reduction in coefficient against the PR is 1/104. These are caps on the number of flips a method guarantees. The actual worst-case minimum may be considerably smaller. The comparison at n = 1,000 concerns the formulas. In ten random stacks of that size the two original public functions actually tied every time.

I checked the PR, its repository, GitHub searches, academic search results and web literature for smaller upper bounds. I found no stronger public result for the same problem in the sources checked. [Hunter's 3/2 result](https://arxiv.org/abs/2211.14678) also allows suffix reversals. [Peczarski's 2026 paper](https://www.sciencedirect.com/science/article/abs/pii/S0020019025000419) concerns lower bounds. Neither resolves this comparison. Search coverage is imperfect and cannot certify priority.

## What I tried to break

The original archive builds on [801e1e8](../../archive/13-8-initial/README.md). I verified the archived hashes, checked the supplied note against the archived copy and ran all nine supplied checks from a fresh extraction. I separately retrieved the newer PR's program and both certificates at eaefb8d and verified each Git blob hash. Every head-to-head result below uses that newer PR. I did not replace the original proof's inputs.

### 1. Root coverage and prefix actions

I wrote a second symbolic interpreter using the JSON data without importing the earlier solver or checkers. It exposes possible neighbors on the input side of the four-flip probe and then classifies the resulting targets. The original enumeration places named targets in the post-probe arrangement. The new construction recovered all 180 starting cases.

The interpreter retained oriented endpoint strings, reversed whole objects and concatenated bonded strings after each cut. It separately checked legal cut positions, strict progress, observation coverage and the weights for every plan. It matched 3,453 original leaves, 386 shortfalls, 16 deferred positions in nine repairs and 99,277 plan occurrences after substitution. Seven require a physical adjacency that contradicts a maximal boundary. The original physical replay check also succeeded on the other 99,270 occurrences.

An empty gap can make two symbolic objects touch. This is safe because a cut never splits an input run, and the proof only counts required joins still present in the final stack. If additional joins appear and later break, they never contributed to the claimed savings. Each additional join remaining at the end helps the budget.

### 2. The most fragile step, choosing a second neighbor

The original proof computes intersections of failed views. I instead followed a failed query on a symbolic input, retained its facts, forbade the first answer and ran the alternative on that more specific input. The program tracks both what is true of the whole stack and what the current decision tree knows. Confusing the two would cause an incorrect table lookup.

All 315 intermediate keys were reproduced. Five required retrying the earlier choice of singleton neighbor after the probe. Retrying generated the 6,198 required final keys. There were no missing or extra keys. No part of this test assumes that failure of one query choice implies failure of the other.

### 3. Crossing the finishing threshold

Writing Φ = 13S + 17B and Ψ = 21S + 28B, the signed finishing lemma gives 8F ≤ Φ − 2 for at least six maximal cyclic runs. For S − 3B ≤ 9 it implies

$$
8(13F-Ψ) \le S-3B-26 \le -17.
$$

The quantity in parentheses is integral, hence at most −3. A longer episode could skip the six-run threshold. The lowest calculated saving conditional on such a jump was 75 points, against a requirement of 27. The core coefficient also has a separate route with a +24 numerator that avoids the signed tables.

I instantiated all 600,739 signed plans using nonuniform physical interval lengths. A second enumeration built intervals in target order and permuted them physically. It recovered the same 82 exceptional shapes. I then tested every numerical rotation of the relevant expanded target cycles. Out of 1,065,204 rotation checks, 226,759 required an alternative, giving 222,661 distinct keys. Every one was covered, and the large table had no leftover keys.

These checks reduce the chance of a shared implementation mistake. They still use the same underlying certificates and mathematical model. I performed this review myself. Independent peer review and a formal proof of the complete reduction remain open.

## Where the algorithm loses

For **0 2 4 3 6 7 8 1 5**, the archived public sorter returns ten flips. The updated PR sorts it in exactly six with prefix lengths **7 9 6 2 5 2**. To verify optimality, append a fixed plate labeled 9. There are six boundaries whose values do not differ by one, including the boundary at the plate. A prefix reversal changes at most one unordered boundary, so at least six flips are necessary.

I separately computed exact distances by breadth-first search from the sorted permutation on all 362,880 stacks of size nine. The archived public sorter achieved the shortest distance on 105,649. Its maximum length was 14, compared with 15 for the current PR and a true diameter of 10. Its largest individual excess was six flips. For example, it used 11 on **6 2 4 3 1 0 5 7 8**, where **7 6 3 2 5** sorts in five.

| Inputs | Reviewed sorter shorter | Equal | Current PR shorter |
|---|---:|---:|---:|
| All 362,880 nine-pancake stacks | 103,877 | 256,603 | 2,400 |
| 2,315 seeded uniform trials, sizes 10 through 1,000 | 654 | 1,651 | 10 |
| 1,204 strides and repeated patterns | 258 | 946 | 0 |
| 1,000 rotated stacks with varied block lengths | 209 | 782 | 9 |

Every output was replayed. The structured rows count trials and may contain duplicates. The sample sizes differ by stack length and the totals are not estimates for an unspecified population. The archived function already compares its own plan with a shortened answer from the older PR. That makes these comparisons of complete functions, rather than a measurement of one decision rule in isolation.

The selected 67-pancake example still gives 71 versus 82 against the newer PR. It was chosen for a large advantage and is a poor estimate of typical savings.

### Runtime

Warm Python 3.14.10 on arm64, six alternating timed batches at each size, median elapsed milliseconds per stack. Tables were loaded in advance. Other audit computations were running. These timings describe this setup only.

| Size | Stacks per batch | PR | Reviewed | Reviewed / PR |
|---|---:|---:|---:|---:|
| 20 | 180 | 0.327 | 0.551 | 1.69× |
| 100 | 60 | 6.483 | 10.513 | 1.62× |
| 300 | 14 | 55.366 | 93.728 | 1.69× |

## What I would use

For fewer flips, the optional comparison program in the audit package uses exact shortest paths through size nine. At larger sizes it tries the opening extension when applicable and keeps the shortest valid plan among that, the reviewed public function and the current PR. This spends extra computation. On 800 fresh seeded trials of sizes 10 through 95, it beat both original functions 35 times and always matched or improved on the shorter answer. The output-length comparison follows directly from taking a minimum. Its performance on individual stacks still carries no optimality guarantee beyond the exact range.

For the next theoretical improvement, changing only the linear weights cannot suffice. Two present episode types force 3u + v ≥ 7 and 7u − 2v ≥ 7 for singleton and block weights per unit flip. Together they imply 13u ≥ 21. This limits a particular accounting of the present plans. It says nothing about the optimum for all sorting methods. The separate 8/5 search still has 3,218 unresolved states.
