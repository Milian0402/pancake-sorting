[Overview](../README.md) · [Measurements](../data/README.md) · [Full report](../proof85/benchmarks/classical/results/README.md) · [Reproduction](../proof85/benchmarks/classical/README.md#reproduce)

# Three ways to measure a pancake sorter

At 1,000 pancakes, **Quick** took 63.0 µs to produce and check a list of flips. When we also performed the flips on an array, a separate sample of the same size took 156 µs. A third question is how few flips would have sufficed in the first place.

| If the goal is to… | Try | What to measure |
|:---|:---|:---|
| Get a checked answer quickly | [Quick](../proof85/solver/QUICK.md) | Elapsed time to a valid list |
| Move the elements of a flat array | [Array](#applying-the-flips) | Total time including the reversals |
| Use fewer flips | [Short](../proof85/README.md#use-the-solver) or the [exact solver](../exact/README.md) | Sequence length |

## Finding and checking the flips

The main trial compared Quick with C++ reconstructions of the [1979 algorithm](https://doi.org/10.1016/0012-365X(79)90068-2) and the [2009 algorithm](https://doi.org/10.1016/j.tcs.2008.04.045). All three took the same shuffled inputs, checked the input, produced a sequence and verified the result. The original authors' executables were unavailable. See the [reconstruction choices](../proof85/benchmarks/classical/README.md#what-runs).

| Pancakes | Quick | Gates–Papadimitriou | Chitturi et al. |
|---:|---:|---:|---:|
| 4 | 18.1 ns | 29.1 ns | 29.7 ns |
| 100 | 2.32 µs | 2.50 µs | 3.23 µs |
| 257 | 10.50 µs | 10.88 µs | 14.58 µs |
| 1,000 | 63.0 µs | 68.9 µs | 88.6 µs |
| 8,192 | 1.18 ms | 1.38 ms | 1.70 ms |
| 100,000 | 27.72 ms | 30.69 ms | 38.79 ms |

These are median times per stack with Apple Clang 21. Across **31 sizes**, Quick led both reconstructions by paired median every time. Against Gates it won 717 of 735 batches. At 257 labels the 95% interval for the paired ratio included a tie. Against Chitturi it won all 735 batches.

We ran the same 130,285 inputs again with GCC 16.2. Giving each size equal weight, the reductions in checked time were as follows.

| Compiler | vs. Gates | vs. Gates with a different rule priority | vs. Chitturi |
|:---|---:|---:|---:|
| Apple Clang 21 | 14.2% | 12.1% | 29.8% |
| GCC 16.2 | 11.1% | 8.2% | 27.6% |

All measurements came from one Apple M5 Max. The trials used warmed tables and rotated execution order. The compiler runs share inputs. The [calculation notes](../data/README.md#timing-calculations) give the sample sizes, pairing and interval method.

### How sensitive is the result to the 2009 reconstruction?

The implementation needed 577 supplementary rules for cases where the archived table left choices unresolved. In the main trial, 584 inputs used at least one such rule. On a fresh sample, we excluded 395 such inputs before timing and kept 88,621. Quick still led the 2009 reconstruction at each of the 31 sizes. This [filtered comparison](../data/coverage.csv) describes a different distribution.

### Where Quick lost

- **Already sorted stacks.** Across the main and three supplementary plans, Quick led both controls in 216 of 229 groups. The other 13 groups were sorted. The extra checks cost time even when zero flips are needed.
- **Particular inputs.** Quick used more flips than the 1979 method on 11,469 inputs and more than the 2009 method on 11,827. [Counts by size](../data/flips.csv) include ties. Small sizes account for most samples.
- **Large inputs.** At two million labels there were only three paired trials. A ratio of 1.002 against Gates is effectively a tie.

## Applying the flips

Reversing $k$ elements on a flat array costs $\lfloor k/2\rfloor$ exchanges. A longer list of short flips can therefore finish much earlier.

On an interleaved pattern of 65,536 labels, Quick used 65,537 flips. Array used about 2,550 more on average but cut the exchange count from 1.34 billion to 6.70 million. The median time including actual reversals fell from **393.7 ms to 5.55 ms**. There were seven trials of just two distinct stacks in this group.

On shuffled stacks, the effect was smaller. Array used a median of **11.2% fewer exchanges** across the 11 sizes above 2,304 labels and was faster at all 11. [Execution data](../data/execution.csv) include both the structured and shuffled trials. [Lean](../proof85/lean/Direct/SplitStride.lean#L474) proves an exchange bound for the mathematical plan on a specific family.

## Using fewer flips

On a separate [3,724-stack comparison](../data/shorter.csv), Short beat the earlier 13/8 solver on 3,148 stacks, tied on 575 and lost once. Keeping the better of the two answers reduced the total from 631,402 to 555,462 flips. Running both takes extra time. Only the [exact search](EXACT.md) promises a shortest answer on every input.

## Checking a proposed answer in Lean

Replacing list replay with [a proved equivalent checker](../proof85/lean/Direct/FastReplay.lean) reduced end-to-end certification time at 16,384 labels from 2.46 seconds to 44.7 milliseconds on seven stacks. The median paired ratio was **54.21×**. Both versions returned the same answer. This compares two versions of the project's own checker.

[Certification data](../data/certification.csv) · [Python calls and memory](../proof85/benchmarks/classical/results/README.md#python-calls-and-memory) · [All measured sizes](../data/planning.csv)
