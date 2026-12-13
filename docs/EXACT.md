[Overview](../README.md) · [General bound](../PROOF.md) · [History](../HISTORY.md) · [Benchmarks](BENCHMARKS.md)

# Why this stack needs exactly 11 flips

The general bound allows 16 flips for any stack of 13 pancakes. On the stack below, Quick found a solution in 14 and the longer search called Short used 12. Can we tell when to stop looking?

Read from the top, with 0 the smallest pancake.

```text
5 9 8 2 11 3 12 4 10 1 0 7 6
```

## Eleven flips suffice

At each step reverse the indicated number of pancakes from the left. The last row is sorted.

| Flip length | Stack after the flip |
|---:|:---|
| 12 | `7 0 1 10 4 12 3 11 2 8 9 5 6` |
| 9 | `2 11 3 12 4 10 1 0 7 8 9 5 6` |
| 2 | `11 2 3 12 4 10 1 0 7 8 9 5 6` |
| 5 | `4 12 3 2 11 10 1 0 7 8 9 5 6` |
| 11 | `9 8 7 0 1 10 11 2 3 12 4 5 6` |
| 5 | `1 0 7 8 9 10 11 2 3 12 4 5 6` |
| 7 | `11 10 9 8 7 0 1 2 3 12 4 5 6` |
| 9 | `3 2 1 0 7 8 9 10 11 12 4 5 6` |
| 10 | `12 11 10 9 8 7 0 1 2 3 4 5 6` |
| 13 | `6 5 4 3 2 1 0 7 8 9 10 11 12` |
| 7 | `0 1 2 3 4 5 6 7 8 9 10 11 12` |

## Ten flips cannot suffice

Imagine a plate marked 13 underneath the stack. Call a boundary a **gap** when its two labels differ by more than one. The plate counts, so the bottom pancake needs to be 12. The marks below show the ten gaps in the starting stack.

```text
5 | 9 8 | 2 | 11 | 3 | 12 | 4 | 10 | 1 0 | 7 6 | [13]
```

Reversing a prefix keeps every internal pair together, just in the opposite order. Only the boundary below the flipped prefix can change its gap status. A flip can therefore remove at most one gap. **A ten-flip solution would have to remove one on every move.**

A gap disappears if the pancake just below the cut is one away from the old top pancake. At the start the top is 5, so the candidates below the cut are 4 and 6. The 6 already touches 7. Only the cut above 4 removes a gap, forcing the first flip to have length 7.

Applying the same test again gives the entire search below. Each row lists every possible next move that removes a gap.

| Flips so far | Top | Gaps left | Possible next lengths |
|:---|---:|---:|:---|
| None | 5 | 10 | 7 |
| 7 | 12 | 9 | 2 or 13 |
| 7, 13 | 6 | 8 | None |
| 7, 2 | 3 | 8 | 3 |
| 7, 2, 3 | 11 | 7 | 8 |
| 7, 2, 3, 8 | 4 | 6 | None |

Both branches stop with gaps remaining. That rules out ten flips. The sequence above proves the minimum is **11**.

## From one stack to all stacks

The [exact solver](../exact/ExactPancake.lean) searches by increasing length and uses lower bounds to discard impossible branches. Its [Lean proof](../exact/README.md#what-lean-proves) covers every permutation. Finding a minimum can take much longer than finding a solution within the [general bound](../PROOF.md).

A separate exhaustive calculation counts stacks by their minimum distance from the sorted order. The last nonempty distance at each size is the pancake number. There are just **six** stacks of size 11 that need 13 flips. At size 12, **167** of the 479,001,600 stacks need 14.

| Pancakes | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 |
|:--|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| Worst minimum | 0 | 0 | 1 | 3 | 4 | 5 | 7 | 8 | 9 | 10 | 11 | 13 | 14 |

[Distance counts through size 12](../data/distances.csv) · [Repeated patterns up to size 40](../HISTORY.md#november)

## Check this result in Lean

From the repository root, with [the pinned Lean version](VERIFY.md) installed, run

```sh
lean --run exact/ExactPancake.lean 5 9 8 2 11 3 12 4 10 1 0 7 6
```

This returns 11 and the sequence shown above. The [bridge theorem](../exact/ExactPancakeBridge.lean) connects the exact solver to the same distance used in the diameter bound.

There are two further ways to get an exact result.

- **One hard stack.** At size 26, a [specific example](../exact/Witnesses.lean) requires 29 flips. Together with the general proof this gives $29\le f(26)\le40$. The example supplies the lower endpoint.
- **An infinite family.** Let $n=4t+8$ for an integer $t\ge0$. For either choice of sign, put $p_i=i(n/2\pm1)\bmod n$ for $0\le i<n$. Each such stack needs exactly $n+1$ flips. Appending any number of larger pancakes in sorted order leaves that minimum unchanged. Lean proves [both cases](../proof85/lean/Direct/Shortcuts.lean#L113-L141).
