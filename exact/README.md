# Find the fewest flips for a given stack

Enter the stack top first, with label 0 for the smallest pancake and $n-1$ for the largest. A flip of length $k$ reverses the first $k$ pancakes, where $2\le k\le n$. The goal is the order `0 1 … n−1`. Empty and single-pancake stacks require zero flips.

**The Lean solver returns a shortest solution for every permutation.** It uses fewer flips whenever a shorter solution exists and ties any solution that is already optimal. Search time can grow rapidly. For large inputs, use the [bounded sorter](../proof85/README.md#use-the-solver).

## Try a stack

Run these commands from the repository root with the [pinned Lean toolchain](../lean-toolchain). The first example needs only Lean and its standard library.

```sh
lean --run exact/ExactPancake.lean 5 9 8 2 11 3 12 4 10 1 0 7 6
```

```text
Minimum flips = 11
Prefix lengths = [12, 9, 2, 5, 11, 5, 7, 9, 10, 13, 7]
```

The [earlier sorter](../src/pancake_13_8_sorter.py) used 14 flips on this input. The [bounded sorter](../proof85/solver/pancakes.py) in `short` mode used 12. These two observations come from running the implementations. Lean checks the three explicit solutions in `sample_lengths`, proves that no solution takes 10 flips or fewer, and checks the exact solver's output in `sample_run`.

### Python and the command line

Use Make, Python 3.11 or later and the pinned Lean toolchain. The optional native code needs a C++17 compiler on macOS or Linux. No third-party Python packages are needed.

```sh
make -C exact
python3 -m exact 2 0 1
make -C exact checked
python3 -m exact --mode checked --proof MyStack.lean 2 0 1
LEAN_PATH="$PWD/exact/.build" lean MyStack.lean
```

`--proof` creates a new file without overwriting an existing one. The last command asks the kernel to check the particular stack, solution and minimum length. Start small. Reducing the proof can be much more expensive than running the compiled solver.

```python
from exact import sort, verify

word = sort([2, 0, 1])                         # Compiled Lean search
assert verify([2, 0, 1], word)
assert verify([1, 0], [2])
assert not verify([1, 0], [2, 2, 2])          # Sorts, but takes two extra flips

word = sort([2, 0, 1], mode="checked", limit=100_000)
assert verify([2, 0, 1], word, mode="checked")
```

- `mode="lean"` is the default. It runs the standalone Lean executable in a separate process, with no fixed size cutoff.
- `mode="checked"` uses [C++ search](native/fast.cpp) for at most 32 labels and checks every completed answer with the [compiled Lean verifier](QuickCheck.lean). It uses the main thread of a standalone Python process and initializes its own Lean runtime. A rejected proposal raises an error. For larger inputs or a process already hosting Lean, use `mode="lean"`.
- In checked mode, `limit` counts expanded nonterminal nodes across all search depths. Exhaustion raises `TimeoutError` without a partial word. Zero means unlimited. The budget excludes verification.
- `sort` raises `ValueError` on a malformed stack. `verify` returns a Boolean for a proposed solution. Both modes require integer labels and legal prefix lengths.

For many stacks, keep one compiled Lean process open. Send one space-separated stack per line in `--batch` mode, or a stack and proposed word separated by `|` in `--verify` mode. A blank batch line denotes an empty stack.

```sh
printf '1 0\n0 0\n\n' | exact/.build/exact --batch       # [2], null, []
printf '1 0 | 2\n1 0 | 2 2 2\n' | exact/.build/exact --verify  # true, false
```

## What Lean proves

[ExactPancake.lean](ExactPancake.lean) appends a plate labeled $n$ and counts gaps between neighbors whose labels differ by more than one. A prefix reversal preserves the unordered pairs inside the prefix. It can remove at most one gap at the cut. The solver starts with the gap count as its depth limit, then increases the budget until a solution is found. It proves that pruning preserves every possible solution within the budget. Placing the largest remaining pancake at the bottom in at most two flips gives a finite upper limit.

| Theorem | Guarantee |
|---|---|
| `optimal_spec` and `rejects_iff` | The search terminates, returns a shortest legal word on valid permutations and rejects exactly the invalid stacks. |
| `strict_iff` and `no_strict_win` | Strict improvement is possible exactly when the competing word can be shortened. The stack `[1, 0]` already has a one-flip optimum. |
| `accepts_iff` and [`Quick.check_iff`](QuickCheck.lean) | Both checkers accept exactly valid permutations paired with shortest solutions. |
| `certified_spec` | The Lean function `certified` can take an external proposal and fall back to exact Lean search if the proposal fails verification. |
| [`distance_correct`, `same_worst_case` and `least_sufficient`](ExactPancakeBridge.lean) | The minimum is the same distance used by the general proof. Its maximum over all inputs is the pancake number $f(n)$. Every sufficient uniform flip budget also suffices for this solver. |
| [`selector_exact`](ExactPancakeBridge.lean) | If the bounded solver's Lean selector receives an optimal proposal, its answer is optimal even if it breaks a tie differently. |

The theorems concern the Lean definitions. Running compiled code also relies on the compiler, runtime and any foreign interface involved. The C++ search, [C adapter](native/inprocess.c) and Python bindings are tested separately. The `--proof` command offers an independent kernel check of a returned word. Finding a minimum is [NP-hard in the unsigned problem](https://arxiv.org/abs/1111.0434). The flip guarantee places no bound on elapsed time. See the [paired measurements](benchmarks/README.md) for speed and flip counts on the same inputs.

## Particular hard stacks

[Witnesses.lean](Witnesses.lean) gives each stack and a word of the stated length. Lean checks that the word sorts and rules out all shorter words. Thus each minimum is a lower bound on $f(n)$. [ExactPancakeBounds.lean](ExactPancakeBounds.lean) combines it with the [general upper bound](../proof85/README.md#the-integer-bound).

| Size | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 26 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Minimum for the listed input | 15 | 16 | 17 | 18 | 19 | 20 | 22 | 29 |
| Upper bound for all inputs of this size | 16 | 18 | 20 | 22 | 24 | 26 | 28 | 40 |

For example, the proofs here give **$29\le f(26)\le40$**. They leave the exact diameter at 26 and the optimal asymptotic coefficient open. The minima through 19 match the known diameters in [Cibulka, Table 1](https://arxiv.org/pdf/0901.3119#page=3). The 19-pancake input is the first Heydari–Sudborough example recorded in [OEIS A058986](https://oeis.org/A058986/internal), with labels decreased by one. The size-26 input extends its pattern by another seven labels.

[The generator](tools/witnesses.py) splits each lower-bound search into small Lean modules under `exact/.build/`. [SplitProof.lean](SplitProof.lean) proves pruning sound. [Dual.lean](Dual.lean) justifies reversing a word and relabeling to work on the inverse permutation. Each split requires a proof that all children were included. The kernel checks the generated statements against the literal inputs in `Witnesses.lean`. Python chooses how to divide the work.

## Reproduce the checks

```sh
make -C exact test          # Theorems, one split proof, BFS through size 9
make -C exact sanitize      # Native differential tests under ASan and UBSan
make -C exact audit         # Replay the stored benchmark and check every minimum
make -C exact exhaustive    # BFS through size 10 and the size-19 and size-26 examples
make -C exact witnesses     # All eight lower bounds, independent of proof85
make -C proof85 verify-lean # Full general proof, can take several hours
make -C exact verify        # Also connect the bounds and the solver to proof85
```

CI runs the first three commands. The exhaustive test replays the Lean, native and checked answers against a breadth-first search over all **4,037,914** permutations of sizes 0 through 10. The optional witness proofs can use several gigabytes of memory per worker. They default to one worker. Set `JOBS=2` or higher if memory permits. The axiom checks allow only `propext`, `Classical.choice` and `Quot.sound`.
