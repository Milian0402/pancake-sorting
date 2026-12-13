> **Intermediate result.** The [final proof](../PROOF.md) supersedes this bound and removes the native evaluation assumption.

# A Lean proof of a 21/13 bound for pancake sorting

12 December 2026 · Unsigned permutations · Ordinary prefix reversals

For every permutation of the numbers 0 through n−1, Lean proves that a sequence of at most **⌊(21n + 22)/13⌋** legal prefix reversals sorts it into increasing order. The coefficient is **21/13 ≈ 1.615385**, an improvement of 1/104 over 13/8. This is a computer-assisted upper bound on the worst-case number of flips. Optimality and publication priority remain unestablished.

The main theorem is `Pancakes.pancake_sort` in `Result.lean`. The hypotheses say only that the input is a permutation of the target. For every returned length k the theorem requires 2 ≤ k ≤ n. The definition of `play` in `Pancakes/Legal.lean` applies the actual prefix reversals in order. The theorem includes empty and singleton inputs.

### Comparing guarantees

The reference is [the revised 13/8 sorter](../archive/13-8-revised/src/pancake_13_8_sorter.py), with cap ⌊(13n + 6)/8⌋. The two formulas give the following bounds.

| n | 21/13 cap | 13/8 cap | Difference in allowed flips |
|---:|---:|---:|---:|
| 85 | 139 | 138 | 1 more |
| 86 | 140 | 140 | Equal |
| 176 | 286 | 286 | Equal |
| 177 | 287 | 288 | 1 fewer |
| 189 | 307 | 307 | Equal |
| 190 | 308 | 309 | 1 fewer |
| 1,000 | 1,617 | 1,625 | 8 fewer |
| 10,000 | 16,155 | 16,250 | 95 fewer |

Lean proves three different thresholds. The 21/13 cap matches or improves on the 13/8 cap for every n ≥ 86. For every n ≥ 177 the flip count is strictly below 1.625n. For every n ≥ 190 the integer cap is strictly smaller than the 13/8 cap. Rounding explains why a tie is possible at 189. The table compares guarantees. A particular stack may take fewer flips with either algorithm.

### Reproduce the result

Run these commands from the **repository root**. The project uses Lean 4.30.0-rc2 and its standard library. The full check also uses Python 3.11 or later and a C++17 compiler. Elan can download the pinned toolchain on first use.

~~~sh
make verify-21
lake exe pancake 3 2 0 1 4
~~~

For just the new theorem use `lake build Result`. Run `lake build Combined Solver` to include both the minimum and the solver theorem. Plain `lake build` keeps the original 13/8 target. The sample input is top first. The output `[4, 2]` takes the stack to `[1, 0, 2, 3, 4]`, then to `[0, 1, 2, 3, 4]`.

[Combined.lean](Combined.lean) proves that both formalizations apply the same flips. The theorem `Pancakes.combined_bound` then selects the smaller of the two integer caps for every n ≥ 2. This theorem concerns existence. The executable implements the 21/13 guarantee. The [audit](../scripts/check_21_13.py) checks the data digests, asks Lean for both statements using explicit prefix reversals and checks the reported assumptions of the original and new theorems.

### Where the improvement comes from

1. **Track consecutive pieces.** Treat the labels as a cycle for detecting neighbors. Split a stack into nonempty chains of cyclic neighbors. Singletons cost 21 points and longer pieces cost 28. A partition into singletons costs 21n. Allowing nonmaximal pieces lets the proof ignore any extra joins.
2. **Pay 13 points per flip.** The checker verifies proposed sequences against the visible pieces. It can reverse a prefix and merge consecutive pieces whose touching endpoints are known neighbors. Merging changes the description of the stack and takes no physical move. Each ordinary sequence must strictly lower the weight and release at least 13 points per flip. A gap represents any number of hidden pieces, including zero. The same hidden weight occurs on both sides of each such calculation.
3. **Prove coverage.** The checker derives the possible answers to every query. A missing neighbor occurs at a visible endpoint, in one of the gaps, or the path already spans the stack. A label outside a chain cannot be a third neighbor of an interior label. The proof handles both orientations and the whole-cycle case. When simulating a reordering to ask a question, the subsequent plan starts from the original stack. The simulated reordering never changes the real stack.
4. **Finish and induct.** A spanning chain is a rotation of increasing or decreasing order. It costs at most four prefix reversals to put it in ordinary increasing order. A block already carries 28 points, leaving 4 × 13 − 28 = 24 extra points to budget. Singletons and the empty case are handled separately. Strong induction on the weight proves a bound of ⌊(W + 24)/13⌋ for any concrete decomposition of weight W.
5. **Save two points at the start.** For n ≥ 3, choose a neighbor of the first pancake different from the second pancake. Flip just above that neighbor. The new pair leaves a singleton at the top. That singleton has a neighbor other than the bottom of the pair. Flipping just above this second target makes another pair or extends the first one. The two moves lower the weight by at least 28 and cost at most 26 points. Thus 13 times the total number of flips is at most 26 + (21n − 28) + 24 = 21n + 22. The proof removes any length-zero or length-one moves. Inputs of size at most two are handled directly.

### Formal proof and trust

The discovery process used the [earlier case tree](../archive/13-8-initial/README.md) and replacement searches. The Lean proof checks its own complete certificate from the single root representing any decomposition. It requires no Python search scripts, earlier theorem, or external finishing tables.

| Source in proof21/ | What it establishes |
|---|---|
| Pancakes/Walk.lean, Model.lean | Ordinary flips, cyclic chains, decomposition and weight |
| Pancakes/Words.lean | Physical interpretation of a plan, weight decrease and finishing |
| Pancakes/Refine.lean, Locate.lean, Branch.lean | Exhaustive gap inspection and neighbor queries |
| Pancakes/Check.lean, Canonical.lean, Cache.lean | Sound branching, forgetting information, renaming and reusing proved states |
| Pancakes/Decode.lean, tree.txt | Decoding operations and child pointers from the search certificate |
| Pancakes/Legal.lean, Bound.lean, Opening.lean | Legal lengths, strong induction and the two-point improvement |
| Result.lean | Finite certificate check, theorem for every n and three comparison thresholds |
| Solver.lean, Main.lean, Tests.lean | Verified solver wrapper, command-line program and tests |

`Pancakes.sharperBound` proves that acceptance implies the bound for **any** input program. Its printed axioms are `propext`, `Classical.choice` and `Quot.sound`. The only use of [Lean’s native_decide](https://lean-lang.org/doc/reference/latest/Tactic-Proofs/Tactic-Reference/) is `finiteProof`, which checks the particular 48,567,695-byte certificate at byte offset 48,567,674 to depth 34. This adds the compiler and native evaluator to the trusted base. The axiom report shows `finiteProof._native.native_decide.ax_1_1` for the final theorem and solver. There are no proof holes or manually declared axioms. Independent mathematical review remains desirable.

The certificate is printable ASCII with no trailing newline. Avoid text transformations. Even commands 2k in a plan reverse the first k tokens. Odd commands 2i+1 join two neighboring runs at zero-based index i. The proof accepts only established bonds. For a second implementation of the finite check, build the optional C++17 auditor as follows from the repository root.

~~~sh
make proof21/crosscheck
(cd proof21 && ./crosscheck)
~~~

This checker keys its cache by both the full renamed state and the program address. It also checks that child pointers go backwards. It accepted 3,764,666 paid word checks and 24 closure checks. It counted 937,987,849 occurrences if shared subtrees were expanded, with maximum depth 34. These are counts in the proof graph. This extra implementation provides a cross-check and does not change Lean’s axiom report.

### Solver and regression tests

`Pancakes.solve_correct` proves that the executable sorting function returns a legal sorting word within the bound for every permutation. The solver tries the case tree and checks the length, each flip and the final result. If the candidate fails, the wrapper performs a complete depth-bounded search. The proof of the wrapper uses this potentially exponential fallback. The claim that the fast traversal alone always succeeds remains unproved. There is no worst-case runtime improvement claimed here.

The tests exercise the traversal directly, with no rescue from the fallback. They passed on all 409,114 permutations through size nine including the empty stack, 44 constructed challenge inputs and 168 seeded cases from sizes 10 through 1,000. The checker rejected six malformed proof attempts. A separate invalid proposal exercised the solver fallback. To inspect the challenge inputs and their legal output sequences, see `examples.csv`. After building the executable, `python3 proof21/examples.py` validates the contacts and compares the executable’s output with this CSV using only the Python standard library.

### Scope of the result

The [earlier proposed](../experiments/extension.md) ⌊(21n − 10)/13⌋ cap uses additional finishing tables and a stronger opening. Its additive constant remains outside this formalization. At n = 1,000 the formal guarantee is 1,617 flips, compared with 1,614 under that proposal.

The separate [71/44 search](../experiments/open71.csv) now has 43 open ordinary leaves after repairing leaf 124. The 44 original families supplied the example inputs, one per row of `challenge-source.csv`. The 21/13 theorem covers all realizations because it quantifies over every permutation. This does not settle the stronger 71/44 or 8/5 targets.
