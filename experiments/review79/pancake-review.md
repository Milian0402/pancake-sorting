# Review of the 13/8 pancake sorting bound

> **Historical review.** This report concerns only the pre-merge revision 801e1e8. The merged version has a tighter bound, kernel verification and explicit checks under optimized Python. See the [current theorem](../../README.md).

[PR #79](../../docs/13-8.md) · [Reviewed commit 801e1e8](../../archive/13-8-initial/README.md) · 11 December 2026

**I think the bound is likely correct.** I found no counterexample or missing case. I would circulate this as a computer-assisted proof for independent review. I would revise the verification claims and separate the repository cleanup before merging.

The result concerns the maximum, over permutations of size n, of the minimum number of prefix reversals needed to sort. The proposed guarantee is at most ⌊(13n + 15)/8⌋ flips. Its leading coefficient improves on [Chitturi et al.](https://doi.org/10.1016/j.tcs.2008.04.045) by 1/88, or about 0.69% relative to 18/11. A [2026 article, §1.2](https://globals.ieice.org/en_transactions/fundamentals/10.1587/transfun.2025CIP0028/_f) still lists 18/11 as best known. I found no better published general prefix-only bound. Publication priority remains subject to further review. The result says nothing about fastest wall-clock execution or optimality on individual inputs.

## Why the argument looks sound

The important step is what happens at the start of **every** sequence of flips. The sorter reconstructs the actual maximal runs of cyclically consecutive labels. This makes the starting potential Φ = 13S + 17B exact, where S counts singletons and B counts longer runs. It avoids crediting the algorithm for target adjacencies that already exist. That was the failure in the [earlier 9-9i attempt](../../archive/case-tree/PERSISTENT_9_9I_COMPLETION_OBSTRUCTION.md). I converted its witness to ordinary labels. The new sorter uses 15 flips against a bound of 24. Its first eight flips drop Φ from 115 to 51, exactly the required 64.

1. **The nine cases cover the top run.** With multiple runs, an outside cyclic neighbor must be at a run endpoint. An interior label already has both neighbors inside its run. A singleton top has a singleton neighbor, a block-start neighbor, or two block-end neighbors, in that priority order. A block top has one outside neighbor at each end. The same three roles for the first endpoint, then for the second when needed, and the relative order of two targets give cases 4–9. The six direct actions pay for themselves.
2. **The four-flip probe is a calculation.** For cases 3, 8 and 9 with a nonempty middle gap, I checked the three reversal identities with oriented placeholders. They put the middle gap first, then the merged block, the first gap reversed, and the final gap. The guaranteed potential drop is 30 against a cost of 32. An extra final merge adds at least 9. A following case 2, 4 or 5 adds at least 13 at cost 8. Otherwise the sorter discards the simulated moves and uses a certificate sequence from the original stack. This is where omitting four real flips would have invalidated the argument. [The implementation retains the original stack.](../../archive/13-8-initial/src/pancake_13_8_sorter.py#L419-L482)
3. **The finite check matches the physical problem.** I enumerated neighbor placements in the order after the probe and mapped them back to the original order, including reversal of the first gap. I recovered 180 root states and 24 exclusions. At each observation a neighbor can be another free tracked endpoint or a new singleton or either end of a new block in any remaining gap. A proper subcycle cannot occur in a single target cycle. A closed cycle through all tracked runs leaves no untracked pancakes. Each gap can be empty or expose a singleton or block at the chosen end. The certificate contains all these branches.
4. **Lengths do not matter inside a sequence.** Substitute a whole run for each tracked word and the actual sequence of runs for each gap. Cutting between words reverses an actual prefix, reversing internal order as well. A declared merge joins adjacent target values. Since labels are distinct, a chain of cyclic neighbors cannot turn back on itself. This preserves the substitution at each step. An unrecorded temporary join may later break, but no original run or declared merge splits. At the end, expanding the gaps and taking maximal runs can only join more pieces. Each such join reduces Φ by 9, 13 or 17. This is why the endpoint check works for arbitrary block lengths and empty gaps.
5. **The count follows.** Every nonterminal sequence reduces the run count and drops Φ by at least 8 per flip. Initially Φ ≤ 13n. A spanning run costs at most four final flips with Φ = 17. The exceptional three-run cycle costs at most seven with Φ = 47. Either way, 8 times the total number of flips is at most 13n + 15.

## What I reproduced

| Check | Result |
|---|---|
| PR's `make verify-full` | All 21 Lean theorems, six tests and 51,787 concrete test runs passed |
| Independent checker using only the JSON file | All 3,453 ordinary leaves passed. The minimum drop beyond cost was 0 and every leaf reduced the run count by at least one |
| Targeted concrete replay | 3,379 distinct leaves reached, including both 16-flip leaves. Both cost exactly the 128 points they release |
| Remaining 74 leaves | Seven assume adjacent runs that would already be joined. For 67, the requested observations conflict with the sorter's deterministic preference for the predecessor. These extra branches are harmless |
| All 362,880 inputs at n = 9 | Maximum 16, bound 16 |
| All 3,628,800 inputs at n = 10 | Maximum 17, bound 18 |

The last two rows use the PR's sorter and an independent replay of every returned sequence. Combined with the PR tests at sizes 1–8, this covers 4,037,913 permutations. The all-size argument rests on the reduction and finite checks above.

## Why 13/8 is a natural stopping point

Of the 3,453 ordinary leaves, 1,313 have zero symbolic slack. More importantly, two kinds of tight moves really occur. Suppose a proof charges one point per flip and gives each singleton weight a and each block weight b. Applying the existing moves with a requirement that every sequence pay for itself gives the following constraints.

| Starting stack, top first | First sequence of prefix lengths | (S, B) before → after | Required |
|---|---|---|---|
| `2 3 9 11 10 0 1 7 5 6 12 8 13 14 4` | `5 2 7 2 15 11 7` | (5, 5) → (2, 4) | 3a + b ≥ 7 |
| `9 10 4 11 2 5 6 1 3 7 8 0 12` | `7 11 4 8 2 6` | (5, 4) → (0, 5) | 5a − b ≥ 6 |

Adding gives **8a ≥ 13**. Retuning these two weights alone cannot improve the coefficient under the current payment rule. A further improvement could change the moves, track more information or amortize across consecutive sequences. This argument places no lower bound on pancake sorting itself.

## Changes I would request

- **Describe exactly what Lean proves.** [The final theorem](../../archive/13-8-initial/proof/StandaloneRecordProof13_8.lean#L249-L316) assumes a paying chain and a terminal inequality. The chain connects numeric potentials. It does not construct a sorting sequence for an arbitrary permutation. The classification, observation coverage and interpretation of symbolic cuts still depend on the written argument and Python. State this division clearly. A useful next formalization would connect a checked tree to legal prefix flips on every concrete stack it represents.
- **Make audit failures unconditional.** [Critical checks use Python assertions.](../../archive/13-8-initial/src/audit_13_8_certificate.py#L218-L247) I replaced a paying leaf with a no-op in a temporary copy. Normal Python rejected it. Optimized Python reported success with slack −8 and zero contractions. Refuse optimized mode or use explicit exceptions. Keep the corrupted-copy test. The original certificate passed with checks enabled.
- **Clean up flip output.** For `0 1 4 2 7 8 3 5 6`, the sorter emits `2 3 1 7 9 6 8 5 5 9 4`. Dropping the identity flip and the consecutive equal pair gives the same sorted result in eight flips. Drop trivial physical lengths when emitting moves, preserving the internal symbolic steps.
- **Correct the exposition.** The floor is generally smaller than the unrounded expression. The [README](../../archive/13-8-initial/README.md#L1-L19) cites [an optics paper](https://arxiv.org/abs/0809.3228) for Chitturi et al. Use [the journal DOI](https://doi.org/10.1016/j.tcs.2008.04.045). Document how to regenerate the tree, including observation choices. The C++ searcher works on a supplied state and the checker verifies the final tree.
- **Separate the cleanup.** The branch removes 748 paths from the base tree, including 108 under `tests/`. Keep the old counterexamples and research accessible while the new proof is reviewed.
