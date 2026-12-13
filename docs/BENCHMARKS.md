[Overview](../README.md) · [Measurements](../data/README.md) · [Full report](../proof85/benchmarks/classical/results/README.md) · [Reproduction](../proof85/benchmarks/classical/README.md#reproduce)

# Three ways to measure a pancake sorter

At 1,000 pancakes, **Quick** took 63.0 µs to produce and check a list of flips. When we also performed the flips on an array, a separate sample of the same size took 156 µs. A third question is how few flips would have sufficed in the first place.

| If the goal is to… | Try | What to measure |
|:---|:---|:---|
| Get a checked answer quickly | [Quick](../proof85/solver/QUICK.md) | Elapsed time to a valid list |
| Move the elements of a flat array | [Array](#applying-the-flips) | Total time including the reversals |
| Use fewer flips | [Short](../proof85/README.md#use-the-solver) or the [exact solver](../exact/README.md) | Sequence length |

## Finding and checking the flips

The main trial compared Quick with C++ reconstructions of the [1979 algorithm](https://doi.org/10.1016/0012-365X%2879%2990068-2) and the [2009 algorithm](https://doi.org/10.1016/j.tcs.2008.04.045). All three took the same shuffled inputs, checked the input, produced a sequence and verified the result. The original authors' executables were unavailable. See the [reconstruction choices](../proof85/benchmarks/classical/README.md#what-runs).

| Pancakes | Quick | Gates–Papadimitriou | Chitturi et al. |
|---:|---:|---:|---:|
| 4 | 18.1 ns | 29.1 ns | 29.7 ns |
| 100 | 2.32 µs | 2.50 µs | 3.23 µs |
| 257 | 10.50 µs | 10.88 µs | 14.58 µs |
| 1,000 | 63.0 µs | 68.9 µs | 88.6 µs |
| 8,192 | 1.18 ms | 1.38 ms | 1.70 ms |
| 100,000 | 27.72 ms | 30.69 ms | 38.79 ms |

These are median times per stack with Apple Clang 21. Across **31 sizes**, Quick led both reconstructions by paired median every time. Against Gates it won 717 of 735 batches. At 257 labels it won 17 of 25 batches and the 95% interval for the paired ratio included a tie. Against Chitturi it won all 735 batches.

### How much do the smallest stacks matter?

Quick has [shortcuts for small active prefixes](../proof85/solver/quick.hpp#L628-L671). Removing the eight tested sizes up to 13 reduced its time advantage over Gates from **14.2% to 10.6%** with Apple Clang. It still had a lower paired median than both historical reconstructions at every one of the 23 remaining sizes.

The table gives the reduction in time to find and check a flip sequence. Both compilers used the same 130,285 shuffled inputs on one Apple M5 Max. The 23 sizes from 16 upward account for 28,860 of those inputs. Each size gets one vote in the [median of paired time ratios](../data/README.md#timing-calculations).

| Compiler | Tested sizes | vs. Gates | vs. Gates with alternate priority | vs. Chitturi |
|:---|:---|---:|---:|---:|
| Apple Clang 21 | All 31 | 14.2% | 12.1% | 29.8% |
| Apple Clang 21 | 23 from 16 to 100,000 | 10.6% | 7.5% | 29.6% |
| GCC 16.2 | All 31 | 11.1% | 8.2% | 27.6% |
| GCC 16.2 | 23 from 16 to 100,000 | 9.3% | 6.4% | 26.3% |

Some leads were narrow. With GCC and the alternate Gates priority, the 95% intervals included a tie at 64 and 100 pancakes. [Per-size results](../data/planning.csv) include all intervals and batch counts.

### Does repeating the same stacks change the result?

After a preliminary check, each batch ran eight times in a rotating order. At eight pancakes the Gates-to-Quick ratio fell from 2.677× in the first round to 2.040× in the last with Apple Clang. Across all 31 sizes, the time reduction against Gates was **14.3%** after omitting the first round and **14.2%** after omitting the first two. We use all eight rounds for the main result because that gives each method one turn in every timing position.

Run `make verify-results` from the repository root to reproduce [all 36 comparisons](../data/sensitivity.csv) from the recorded times. Excluding rounds reuses the same batches. It gives no estimate of the cost of starting a fresh process.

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

## Calling the solver from Python

How much of the advantage survives when every solver uses the same Python extension? At 100 pancakes the Gates-to-Quick ratio fell from **1.279× to 1.086×**. Both Quick entry points led both reconstructions by paired median at all 14 sampled sizes.

| Quick entry point at 100 pancakes | Gates time ÷ Quick time | Chitturi time ÷ Quick time |
|:---|---:|---:|
| Same CPython extension as the two reconstructions | 1.086× | 1.457× |
| Direct `quick(p)` call | 1.279× | 1.837× |
| Public `sort(p, "quick")` call | 1.348× | 1.810× |

The [benchmark](../proof85/benchmarks/classical/python_cost.py) checks that the three paths return identical flip lists. The first row compares the methods under the same adapter. The other rows measure the calls available to Python users, with the historical adapters unchanged. The measurements alone cannot tell us why the two builds differ. [Python timings](../data/python-calls.csv) include both the CPython extension and the portable interface.

## Using fewer flips

On a separate [3,724-stack comparison](../data/shorter.csv), Short beat the earlier 13/8 solver on 3,148 stacks, tied on 575 and lost once. Keeping the better of the two answers reduced the total from 631,402 to 555,462 flips. Running both takes extra time. Only the [exact search](EXACT.md) promises a shortest answer on every input.

## Checking a proposed answer in Lean

Replacing list replay with [a proved equivalent checker](../proof85/lean/Direct/FastReplay.lean) reduced end-to-end certification time at 16,384 labels from 2.46 seconds to 44.7 milliseconds on seven stacks. The median paired ratio was **54.21×**. Both versions returned the same answer. This compares two versions of the project's own checker.

[Certification data](../data/certification.csv) · [Python calls and memory](../proof85/benchmarks/classical/results/README.md#python-calls-and-memory) · [All measured sizes](../data/planning.csv)
