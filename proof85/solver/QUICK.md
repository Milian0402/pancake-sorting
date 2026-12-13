# Quick sorting

Use `pancakes.quick(stack)` for low latency. It returns the same word as `pancakes.sort(stack, "quick")`. Use `sort` for optional parameters. The input is a permutation of `0,…,n−1`, top first. The result is a list of physical prefix lengths. A length of two exchanges the first two pancakes.

```python
from solver import pancakes

stack = [2, 0, 1, 3]
word = pancakes.quick(stack)
assert word == pancakes.sort(stack, "quick")
assert word == [3, 2]
assert pancakes.replay(stack, word)
assert len(word) <= pancakes.cap(len(stack))
```

This example first flips `[2, 0, 1]` to get `[1, 0, 2, 3]`. Flipping two finishes the sort. The input stays unchanged.

## Choosing a policy

Quick minimizes the work spent looking for a good proposal. It returns a shortest solution through size nine. For larger inputs the search policies may find shorter words. The default `balanced` policy and the `sprint` and `short` policies still use exact distances through twelve. Above 4,096 labels those three policies use the large-stack engine.

Build the ordinary library with `make native` from `proof85`. The optional `make python-native` target also compiles a CPython extension for the running interpreter. This needs standard CPython with its development headers on macOS or Linux. Restart the importing Python process after building. The direct entry applies to plain Quick calls on built-in lists and tuples. The one-argument `quick` call skips the Python mode and option checks. Other iterables, statistics, alternative words and certification use the general dispatcher. All routes validate labels, check the budget and replay successful native proposals. The extension copies labels before releasing the interpreter lock on larger calls.

## Joining runs

[The proposal](quick.hpp) sets aside a fixed suffix and adds an immovable plate labelled `m` to the remaining `m` pancakes. A run consists of consecutive values in either order. The plate can belong to the bottom run. A gap separates runs, including a possible gap just above the plate. A prefix reversal changes only the edge at the cut, so at least one flip per gap is necessary.

Let the first run have length `t`, with top label `x` and last label `q`. When a target label belongs to a different run, its zero-based position is `j`. A target at the top end of its run permits a cut before it. At the bottom end it permits a cut through it. A singleton permits either. Every row below removes one gap without splitting a run at the end of the sequence.

| Condition | Prefix lengths | Contact made |
|---|---|---|
| A neighbor of `x` is exposed at the top of its run | `j` | `x` with that neighbor |
| Only the neighbor beyond `q` is exposed at the top of its run | `t, j` | `q` with that neighbor |
| A neighbor beyond `q` is exposed at the bottom of its run | `j+1, j+1−t` | That neighbor with `q` |
| The first run ends at zero and the neighbor of `x` is exposed at the bottom | `t, j+1, j+1−t` | That neighbor with `x` |

For a singleton at the top, `q = x`. Try either neighbor for a direct cut before using two flips. For example, the third row acts on the prefix `T B` where `T` is the top run and `B` ends at the target. Reversing the prefix and then reversing its first `|B|` elements gives `B reverse(T)`. This leaves the end of `B` touching `q`.

The solver starts with the number of spare flips, `K(n) − gaps`, and charges each join its cost minus one. When this would go negative, it can retry with the other neighbor preference or sort the inverse permutation and reverse the word. Each flip is its own inverse, which justifies reversing that word.

## Avoiding repeated work

* For a short prefix, the table generator stores an entire shortest word in one integer. Small placement tables and a bounded search cover further short endings. The extra native tables leave the Lean certificate unchanged.
* A reversal preserves the interior contacts of a run. Storing only its first and last labels lets a single reversal of the endpoint array reverse both run order and orientation. Summing the lengths before a target gives the physical cut. This also works for unequal lengths and singleton runs.
* [Compact arrays](quick_packed.hpp) handle dense small stacks. [Slices](quick_index.hpp) and [two levels of slices](quick_layers.hpp) support larger stacks. A reversed slice stores the complement of the rank of its first physical slot. The two-level version groups leaves by their first current position, updating only group ranks on each reversal. Leaf identifiers take 16 bits even when label positions need 32.
* For a shifted half-stride on a multiple of four, the step `d = m/2 ± 1` satisfies `d² ≡ 1 (mod m)`. A label `v` belongs at `d(v−offset) mod m`. Follow cycles of this permutation to restore the pattern, then use the exact stride word and undo the shift. Two interval reversals can exchange the ends of an interval, using at most six prefix reversals. The solver checks the repair budget before each exchange. Seven disjoint probe pairs guarantee at least one intact pair after three swaps on an eligible prefix of size at least 24. A larger disturbance may also be repairable.
* [Replay](quick_replay.hpp) uses a separate representation of the stack. It checks every length, the untouched suffix and the final order. Very long words use [composition of interval permutations](quick_compose.hpp). Each reversal creates at most one new breakpoint. Merging the two partitions of an intermediate stack composes the first and second halves of a word.

## Choosing cuts for literal execution

Use `pancakes.sort(stack, "array")` when the caller applies each returned cut directly to a flat array. Like Quick, this returns a list of cuts and leaves the input alone. A reversal of length `k` makes exactly `floor(k/2)` pair exchanges when executed from the ends inward. The sum over all cuts is a useful measure of that work.

On an active prefix above 2,304 labels with more than three quarters of its contacts missing, a singleton can have two choices of target. The array policy prefers the one-flip join, breaking ties in favor of the nearer target. If this exceeds the budget, the solver tries Quick's usual candidates. Rank queries cost time, so requesting an array plan can take longer. The policy makes a local decision and can return a word with more flips or more exchanges on an individual stack.

A second rule handles shifted half-strides. Write `n = 2h`, where `h` is even and greater than 128. For the positive step, split the two interwoven rows at the largest even integer no greater than `h/2`. Four flips bring the first pair of pieces together. Sort them recursively, reverse the whole stack, sort the remaining pieces in reverse orientation, and use four more flips to splice the two answers. A leaf of at most 256 labels uses the original stride word. For the negative step, omit the last full reversal and adjust the shift. A damaged pattern can use the same plan after the cycle repair, provided the combined cost fits.

[SplitStride.plan_correct](../lean/Direct/SplitStride.lean) proves that for every offset `s < n` the proposed recursive word sorts `p[i] = (s + i(h ± 1)) mod n`. All its cuts are legal. Its length is at most `n + 10 floor(n/128) + 3` and at most the general budget. Its exchange count is at most `(260 + 6d)h` whenever `h ≤ 128 · 2^d`, hence O(n log n) for this family. The proof covers the mathematical plan on the exact family. The native implementation, repair step and nearer-target heuristic require their own replay checks.

Use `stats={}` to distinguish `quick-split` and `quick-near` from the ordinary Quick routes. Supplying alternatives or using `certify=True` selects by flip count. That can replace an array plan with a shorter word that moves more data.

## Faster Lean checks

[FastReplay.fastAnswer_eq](../lean/Direct/FastReplay.lean) identifies the new selector with the previous selector for every input and every list of proposals. A tree with subtree sizes and a reversal flag lets it replay a flip by splitting and rejoining. One pass over the input constructs the tree. If an operation encounters the depth guard, it performs that flip on the current list and rebuilds the tree for the remaining cuts. Tree shape affects the cost. The proof has no balancing assumption. Small inputs and very short words still use list replay.

Successful replay to the identity also proves that the input was a permutation. If every proposal fails, the selector uses the original input check and constructive solver. [FastReplay.fastAnswer_correct](../lean/Direct/FastReplay.lean) preserves legality, sorting, the cap and the guarantee relative to supplied valid words.

## Guarantee and fallback

A successful `pancake_quick` or `pancake_array` result has at most [the existing budget](limits.hpp) and passes the replay check. The C function can return `PANCAKE_MISS`. The Python API then invokes the existing solver. Use `stats={}` to request route information, including `quick_fallback`. The native limit is two million labels. Larger inputs or a missing native library require the Lean executable.

The existing [Lean selector](../lean/Direct/Select.lean) checks proposed words and can supply its own solution. Use `certify=True` or `--certify` to go through it. The Lean proof establishes the bound for all sizes. The formal guarantee concerns the selected word. Native timing is empirical.

See [the benchmark protocol](../benchmarks/classical/README.md) for reproduction commands and the limits of the historical reconstructions.
