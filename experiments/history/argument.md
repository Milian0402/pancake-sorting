# A shorter finish for pancake sorting

> **Historical note.** The merged #79 proof covers the 13/8 result. See the [later Lean proof](../../proof21/README.md) for the full 21/13 coefficient.

This is a computer-assisted argument conditional on the maximal-run framework and checks in [PR #79, commit 801e1e8](../../archive/13-8-initial/README.md). It has a Python verifier and a working prefix-only sorter. It has not been formalized in Lean or independently peer-reviewed.

**Proposed result.** For every n ≥ 2, the modified algorithm sorts every stack in at most

$$
\left\lfloor\frac{13n+6}{8}\right\rfloor
$$

prefix reversals. The PR gives ⌊(13n+15)/8⌋. The new guarantee is two flips lower for n ≡ 5 modulo 8, and one lower otherwise. The coefficient remains 13/8. A separate attempt at 21/13 is open.

## 1. Save three points at the beginning

Use the PR's maximal cyclic runs and potential Φ = 13S + 17B. Each ordinary episode of d flips releases at least 8d points. Call the excess its slack. Treat the last episode that produces a single run, together with the final rotation, as the finish. The exceptional three-run termination is also a finish.

Suppose the input has multiple runs. I claim that at the start of the finish, after T earlier flips,

$$
8T + \Phi_{\rm finish} \le 13n - 3.
$$

If the input has a block, then Φ ≤ 13n − 9, so this follows immediately. Otherwise every run is a singleton. This requires n ≥ 5. For n ≤ 3 every pair is cyclically adjacent, and for n = 4 each label has only one non-neighbor, insufficient for an interior position.

- The first move joins two singletons. A prefix reversal changes only the boundary under the flipped prefix, so this creates exactly one block of length two. The slack is 26 − 17 − 8 = 1.
- The new top is a singleton. Its two cyclic neighbors cannot both lie in that length-two block, since the two neighbors are not cyclically adjacent for n ≥ 5. The second move joins two singletons again, with another point of slack.
- After the second move the new top value was immediately above the selected target before the move. They were in distinct maximal runs, so they are not cyclic neighbors. The selected target is now the lower endpoint of the newly formed block. If the top is a singleton it therefore cannot have both neighbors at block bottoms. If the top is a block, the only other block is the new one, whose bottom it cannot target. The third move is consequently direct, in case 1, 2, 4 or 5. It releases at least one extra point.

Three such moves leave n − 3 ≥ 2 runs. None was the finish. Later ordinary episodes have nonnegative slack, proving the claim.

## 2. Spend at most nine extra points at the end

Write F for all flips from the start of the finish to the identity and Φ for the potential at that point. The target is **8F ≤ Φ + 9**.

| Finish | Reason |
|---|---|
| Exceptional three-run ending | Φ = 47 and F ≤ 7, so 8F ≤ 56. |
| Direct move from two runs | Both are blocks. A lone singleton next to a block containing every other value would join it. With two blocks the touching endpoints cannot be neighbors, so the two upper endpoints are neighbors. Case 5 uses one flip. With final rotation F ≤ 5, and Φ = 34. |
| Direct moves from at least three runs | Φ ≥ 39 and F ≤ 2 + 4 = 6. |
| Four-flip probe with an extra merge | At entry the three named runs comprise two blocks and a singleton. There is at least one additional run, so Φ ≥ 60 and F ≤ 8. |
| Probe followed by a fifth flip | If the fifth flip creates a spanning run, exactly two runs remained after the probe. Both are blocks, so the extra run was a block. Thus Φ = 64 and F ≤ 9. |
| Ordinary certificate leaf with slack ≥ 6 | Its endpoint has Φ = 17. Including up to four rotation flips gives 8F ≤ Φ − 17 − 6 + 32 = Φ + 9. |
| Leaf with an extra final merge | This adds at least 9 slack, so the previous inequality applies. |

The only unresolved endings now have symbolic slack below 6, no extra final merge, and a single final run. All opaque gaps must be empty. Any run in a gap would remain separate in the symbolic partition and would require an extra merge to reach one run. All tracked pieces must also have contracted into a single chain.

## 3. Check those last few cases exactly

The checker retains both endpoints of each original block and one label per singleton. It replays every relevant leaf and reads off the final chain. The chain fixes cyclic order up to orientation and rotation. An empty-gap input whose neighboring runs would already be joined is impossible. This leaves **26 leaf occurrences**.

Suppressing block interiors preserves all external neighbor relations. There are two orientations and S + 2B placements for the break between the largest and smallest labels. Each break is either between two original runs or inside an original block. All internal breaks of a given block have the same ordering of pieces, even when their lengths differ. These choices give **494 signed sorting problems**.

Split any block crossing the break into its two nonempty parts. Each part is an interval in ordinary increasing order or its reverse. Rank the pieces by numerical order and keep a sign for orientation, except that true singletons need no sign. Treat the split parts as signed even if one has length one. This stronger requirement still works physically.

For each pattern, `finish.json` contains a word of prefix lengths in pieces. Reversing k pieces reverses their order and orientation. On a real stack that is exactly one prefix reversal of length equal to the sum of the first k current piece lengths. Thus a verified word lifts to arbitrary positive lengths, with any length-one flip removable. The checker verifies each word ends at the positive identity and satisfies the cost inequality. A separate search regenerates all 494 words. The sorter compares this finish to the ordinary one and keeps the shorter. It also removes identity moves and consecutive equal flips.

Adding the opening inequality to the finishing inequality gives 8(T + F) ≤ 13n + 6. If the input was already one cyclic run, at most four flips suffice and 32 ≤ 13n + 6 for n ≥ 2. This completes the proposed reduction.

## 4. Concrete checks

The comparison includes all 409,113 permutations of sizes 1–9, all 494 finishing patterns at three length assignments, and 600 random stacks with sizes from 10 to 200. Every replay sorted correctly and stayed within the proposed bound. The modified algorithm retains the original prefix of moves and can always use the original finish, so it never needs more flips. This concerns flip count, with no claim about execution time.

| Size | Stacks checked | PR maximum | New maximum | Stacks improved |
|---|---:|---:|---:|---:|
| 1–3 | 9 | 3 | 3 | 0 |
| 4 | 24 | 6 | 5 | 4 |
| 5 | 120 | 8 | 8 | 22 |
| 6 | 720 | 10 | 10 | 122 |
| 7 | 5,040 | 12 | 12 | 737 |
| 8 | 40,320 | 13 | 13 | 5,131 |
| 9 | 362,880 | 16 | 15 | 43,114 |

For example, the stack `0 3 7 5 2 6 8 4 1` goes from 16 flips to 12. The new sequence is `6 2 8 3 2 4 7 2 5 9 8 9`.

## 5. A route to a smaller coefficient

A separate experiment uses Ψ = 21S + 28B with 13 points per flip. The immediate cases, the probe with an extra merge, and the probe plus a favorable fifth flip all pay. A singleton pair releases 14, a singleton-block join releases 21 and a block pair releases 28. The probe releases 49 before any extra join. Both terminal types satisfy 13F ≤ Ψ + 24.

Of 3,453 ordinary certificate leaves, exactly 386 miss the new threshold. Each loses five singletons, gains one block and uses six flips. That releases 5 × 21 − 28 = 77 points against a cost of 78. A search found 262 replacement words using only the already known information, another 15 using one endpoint observation, and 4 using two. The checker independently verifies the alternative words and every outcome of each new observation. These alternatives are separate from the improved finishing algorithm.

**105 original branches still need a solution or exclusion** across families 3-1 (34), 8-1 (38), and 9-1 (33). This conservative count includes branches that the deterministic implementation may never take. No impossibility is implied by a failed bounded search. Simply assuming the next episode compensates for the deficit is unsafe. On the following input the original implementation makes two consecutive moves of the deficient kind, each using six flips.

```text
18 19 7 5 8 4 16 17 0 15 21 22 24 23 30 12 25 26 6 13 2 10 9 27 14 3 11 1 28 29 20
```

Closing those branches by the same local rule would give ⌊(21n+24)/13⌋. That remains a research target.
