# How fast is the checked pancake sorter?

[All 31 shuffled sizes](uniform.csv) · [Raw measurements](measurements.zip) · [How to rerun](../README.md#reproduce) · [Solver guide](../../../solver/QUICK.md)

On 1,000 shuffled pancakes, **Quick found and checked a solution in 63.0 µs**, compared with 68.9 µs for Gates–Papadimitriou and 88.6 µs for Chitturi et al. Including physical execution on another sample of the same size, the medians were 156, 168 and 192 µs.

Those numbers answer different questions. Quick aims to spend less time choosing flips. Array can trade more flips for shorter reversals. The default, Balanced, spends longer looking for a short sequence. The [Lean theorem](../../../lean/Direct/Diameter.lean) bounds the number of flips independently of these measurements.

The historical controls are new C++ implementations of [Algorithm A from 1979](https://doi.org/10.1016/0012-365X%2879%2990068-2) and [the 2009 method](https://doi.org/10.1016/j.tcs.2008.04.045). The latter uses a [reconstructed case table](#how-much-do-the-supplementary-rules-matter). All timings below come from one Apple M5 Max.

## Time to a checked flip sequence

Quick had a lower paired median than both controls at **31 of 31 sizes** on **130,285 shuffled stacks**. Taking the median of the time ratios across sizes gives **14.2% less time** versus Gates and **29.8% less** versus Chitturi. Each size contributes equally. The smallest sizes include repeats, with 102,602 distinct input signatures overall.

Each time is a median per stack. The last two columns use paired ratios within batches. Dividing the displayed times can give a slightly different number. A ratio above 1 favors Quick.

| Labels | Stacks | Quick | Gates | 2009 | Gates ÷ Quick | 2009 ÷ Quick |
|---:|---:|---:|---:|---:|---:|---:|
| 8 | 12,800 | 33.04 ns | 72.71 ns | 81.95 ns | 2.194× | 2.467× |
| 12 | 12,800 | 66.57 ns | 129.3 ns | 149.5 ns | 1.952× | 2.215× |
| 100 | 1,550 | 2.323 µs | 2.499 µs | 3.231 µs | 1.108× | 1.423× |
| 1,000 | 175 | 63.00 µs | 68.91 µs | 88.58 µs | 1.091× | 1.399× |
| 4,096 | 50 | 529.7 µs | 642.1 µs | 770.9 µs | 1.213× | 1.454× |
| 100,000 | 17 | 27.72 ms | 30.69 ms | 38.79 ms | 1.102× | 1.396× |
| 131,072 | 7 | 40.73 ms | 42.45 ms | 52.37 ms | 1.049× | 1.283× |
| 250,000 | 7 | 97.31 ms | 100.4 ms | 124.2 ms | 1.031× | 1.270× |
| 500,000 | 7 | 259.1 ms | 266.4 ms | 328.7 ms | 1.046× | 1.277× |
| 524,288 | 7 | 256.6 ms | 268.9 ms | 331.2 ms | 1.034× | 1.307× |
| 1,000,000 | 7 | 593.7 ms | 607.5 ms | 766.2 ms | 1.027× | 1.295× |
| 2,000,000 | 3 | 1.616 s | 1.628 s | 2.042 s | 1.002× | 1.264× |

The main [uniform plan](../plans/uniform) covers 2 through 100,000 labels. Quick beat Gates in 717 of 735 batches and Chitturi in all 735. Without validation or replay the count of sizes won remained 31 of 31 against each method. The lower endpoint of the paired 95% interval exceeded 1 at 30 sizes against Gates and 31 against Chitturi. At 257 labels Quick won 17 of 25 batches against Gates, with an interval of 0.999–1.106.

The [sensitivity analysis](../../../../docs/BENCHMARKS.md#how-much-do-the-smallest-stacks-matter) repeats the calculation with and without the eight smallest sizes. It also checks the effect of omitting the first one or two rounds. The [complete table](../../../../data/sensitivity.csv) also includes GCC and the alternate Gates priority.

A [second seed](../plans/repeat) gave 13 of 13 wins against both controls. A [third seed](../plans/validation) gave 31 of 31 shuffled groups. An alternate choice of priority in Gates’s algorithm also trailed at every shuffled size in these three trials.

<details>
<summary>How reliable are the six largest rows?</summary>

The [large plan](../plans/large) uses a single stack per batch. These counts give the number of batches won by Quick and the paired 95% interval. At two million pancakes, the 1.002× ratio against Gates is effectively a tie. Three stacks are too few to establish a reliable lead.

| Labels | Against Gates | Against 2009 |
|---:|---|---|
| 131,072 | 6/7 batches (0.997–1.075) | 7/7 batches (1.267–1.320) |
| 250,000 | 7/7 batches (1.014–1.048) | 7/7 batches (1.255–1.307) |
| 500,000 | 6/7 batches (0.975–1.068) | 7/7 batches (1.263–1.320) |
| 524,288 | 6/7 batches (0.979–1.074) | 7/7 batches (1.237–1.323) |
| 1,000,000 | 7/7 batches (1.019–1.058) | 7/7 batches (1.286–1.358) |
| 2,000,000 | 2/3 batches (too few batches) | 3/3 batches (too few batches) |

</details>

## Where Quick loses

* **Already sorted inputs.** Across the uniform, structured, repeat and validation plans, Quick beat both controls in 216 of 229 groups. The other 13 groups were sorted. At 12 labels the extra buffer, cap and source checks cost about 1.1 ns compared with Gates. Both produced zero flips.
* **Individual flip counts.** At 1,000 labels, Quick averaged 1,215.5 flips, versus 1,252.1 for Gates and 1,245.0 for Chitturi. It used more flips on 3 and 9 of the 175 stacks, respectively. Across the main plan it used more flips on 11,469 and 11,827 inputs. Those totals give more weight to small stacks. Timing measures whole batches.
* **Physical execution.** A sequence that is quick to find can repeatedly reverse almost the whole array. On the half-stride tests, Quick beat Gates in only 14 of 30 groups when applying the flips. [Array addresses this case](#applying-the-flips).

The initial comparison also exposed a loss on 2,304 labels in shuffled pairs. A [compact representation of consecutive runs](../../../solver/QUICK.md#avoiding-repeated-work) moved the paired Gates and Chitturi ratios from 0.968× and 0.981× to 1.161× and 1.172×. Quick won all 15 batches against each, while using 3.4 more flips on average. The two builds ran at different times.

Across six native plans (`uniform`, `structured`, `legacy`, `repeat`, `validation` and `large`) Quick processed 377,849 stacks. There were 45 marked retries, 4,006 marked repairs and zero fallbacks to Sprint. The fallback remains part of the checked interface.

## How much do the supplementary rules matter?

The [archived solution](../../../../archive/case-tree/PUBLISHED_18_11.md#pinned-source) has 2,296 records. The 2009 paper describes 2,220 subcases. The [reconstruction](../README.md#what-the-2009-comparison-covers) implements six simple cases directly, compiles 2,289 sequences and omits one induction step with no physical cuts. It also compiles 577 supplementary rules for concrete cases without a literal match. No search runs during the timing trial. If the tables miss, the benchmark fails.

* In the unfiltered main trial 584 of 130,285 stacks used a supplementary action. At 30 sizes there were whole batches without any such action. Quick led Chitturi at all 30, with a median paired ratio of 1.423×.
* The [covered plan](../plans/covered) used a fresh seed and selected stacks before timing. It excluded 395 draws requiring supplementary rules and retained 88,621. Quick led Chitturi at all 31 sizes with a median ratio of 1.463×. This sensitivity check changes the input distribution.

The original authors’ executable sorters were unavailable. Both controls share infrastructure with Quick, including validation and replay. The results describe these implementations and the stated choices of priority.

## Applying the flips

The [driver](../bench.cpp) makes a checked sequence, then applies every cut with `std::reverse` on a flat array of 32-bit integers. It restores the input before starting the timer and independently checks the result after stopping it. A reversal of length `k` uses `floor(k/2)` pair exchanges.

Array uses a [recursive split](../../../solver/QUICK.md#choosing-cuts-for-literal-execution) on interleaved rows. For sufficiently large shuffles with many gaps it prefers the nearer of two equal-cost targets. On all **11 shuffled sizes above 2,304** in the [delivery plan](../plans/delivery), Array reduced the total time compared with Quick. The median reduction in pair exchanges across those sizes was **11.2%**.

| Input | Labels | Quick | Array | Gates | 2009 | Quick ÷ Array | Exchanges saved |
|---|---:|---:|---:|---:|---:|---:|---:|
| Shuffled | 2,305 | 723.9 µs | 684.8 µs | 811.2 µs | 896.3 µs | 1.057× | 11.3% |
| Shuffled | 4,096 | 1.904 ms | 1.762 ms | 2.082 ms | 2.246 ms | 1.078× | 10.9% |
| Shuffled | 16,384 | 23.68 ms | 21.41 ms | 25.39 ms | 26.11 ms | 1.097× | 11.0% |
| Shuffled | 65,536 | 364.1 ms | 318.8 ms | 381.9 ms | 389.7 ms | 1.131× | 11.4% |
| Shuffled | 131,072 | 1.352 s | 1.208 s | 1.439 s | 1.430 s | 1.132× | 11.2% |
| Half-stride | 4,096 | 1.494 ms | 214.2 µs | 1.531 ms | 1.664 ms | 6.951× | 92.9% |
| 1–3 swaps | 4,096 | 1.505 ms | 220.9 µs | 1.294 ms | 1.468 ms | 6.843× | 92.6% |
| More swaps | 4,096 | 1.643 ms | 310.8 µs | 1.352 ms | 1.557 ms | 5.390× | 88.0% |
| Half-stride | 65,536 | 393.7 ms | 5.552 ms | 332.0 ms | 341.8 ms | 71.282× | 99.5% |
| 1–3 swaps | 65,536 | 406.4 ms | 5.771 ms | 319.1 ms | 329.1 ms | 70.021× | 99.5% |
| More swaps | 65,536 | 403.7 ms | 22.36 ms | 214.7 ms | 225.4 ms | 18.056× | 95.0% |

A half-stride starts with `p[i] = i × (n/2 ± 1) mod n`. These exact rows use just two possible inputs per size. The damaged families use a random cyclic shift, followed by either one to three swaps or four through `3 + floor(n/50)` swaps. Repeated positions are possible.

At 65,536 labels on the exact pattern, Array added about 2,550 flips but reduced mean exchanges from 1,342,177,280 to 6,698,715. On the [30 exact and damaged groups](../plans/motion), Array beat both historical implementations in **all 396 batches**. The 71.3× improvement over Quick on the largest exact pattern is specific to that family.

<details>
<summary>Other workloads, including the remaining losses</summary>

These counts give groups with lower paired medians for Array. The two delivery rows overlap.

| Plan | Inputs | Lower than Gates | Lower than 2009 | Lower than Quick |
|---|---|---:|---:|---:|
| delivery | uniform | 15/15 | 15/15 | 13/15 |
| delivery | all inputs | 34/39 | 35/39 | 20/39 |
| motion | half | 10/10 | 10/10 | 9/10 |
| motion | nearhalf | 10/10 | 10/10 | 10/10 |
| motion | multiswap | 10/10 | 10/10 | 10/10 |

At 16,384 labels Array lost narrowly to Gates on general, shifted and perturbed modular strides. All three intervals included a tie. Two of these groups, shifted and perturbed strides, also favored Chitturi. Ordinary Quick beat both controls on those three groups and on 37 of 39 delivery groups overall. The two remaining groups were sorted. These are separate policies. The trial does not measure an automatic selector.

Array can also take longer to plan. For 16,384 shuffled labels, the paired Quick ÷ Array ratio was 0.977× for planning with checks, rising to 1.097× after execution. Certifying or supplying alternatives can select a shorter sequence that moves more data.

The [execution plan](../plans/execute) compares ordinary Quick and the historical implementations on another sample.

| Labels | Stacks | Quick | Gates | 2009 | Gates ÷ Quick | 2009 ÷ Quick |
|---:|---:|---:|---:|---:|---:|---:|
| 24 | 1,920 | 405.8 ns | 428.7 ns | 503.6 ns | 1.053× | 1.229× |
| 100 | 360 | 4.528 µs | 4.944 µs | 6.287 µs | 1.095× | 1.384× |
| 1,000 | 60 | 156.1 µs | 167.9 µs | 191.5 µs | 1.085× | 1.227× |
| 4,096 | 15 | 1.872 ms | 2.106 ms | 2.187 ms | 1.120× | 1.180× |
| 16,384 | 11 | 23.59 ms | 25.46 ms | 26.16 ms | 1.066× | 1.108× |
| 100,000 | 7 | 827.1 ms | 883.5 ms | 889.4 ms | 1.064× | 1.067× |

Quick beat Gates in 23 of 25 groups and Chitturi in 24. The exceptions were an exact half-stride against Gates and the heavily disturbed half-stride against both, all at 4,096. Quick led both in all 35 [additional groups](../plans/execute-check) on 101,955 stacks targeting small shuffles and pairs.

</details>

## Compared with the merged solver

On the separate [legacy sample](../plans/legacy), Quick beat the original [Sprint and Balanced](../../../../archive/baseline/README.md) at producing a checked solution in all 30 groups. At 1,000 labels the paired ratios were 19.09× and 37.17×. Quick used 1,213.8 flips on average, versus 1,040.9 for each search method.

If each flip costs a constant amount independent of its length, Sprint catches up at about 7.5 µs per flip and Balanced at 14.8 µs per flip at this size. The [calculation](cost_per_flip.py) divides the difference in mean batch times by the difference in mean flips. On actual flat arrays the cost depends on length. In the 1,000-label execution sample Quick used 276,201 exchanges versus 260,216 for the earlier Sprint, yet was 9.85× as fast overall.

The updated Sprint and Balanced preserved the original prefix lengths on every paired input and each beat its previous version in all 30 groups. At 100,000 labels the paired speedups were 1.48× and 1.20× respectively.

## Lean certification

[FastReplay.fastAnswer_eq](../../../lean/Direct/FastReplay.lean#L434) proves that the new checker gives the same answer as the old one for every input and proposal list. The [timing trial](../lean_cost.py) sends the same proposed solution to two warm Lean processes. It includes serialization and the response. The last column also includes finding and checking the native solution.

| Labels | Original selector | New selector | Selector speedup | Full Quick pipeline speedup |
|---:|---:|---:|---:|---:|
| 8 | 14.46 µs | 13.00 µs | 1.10× | 1.08× |
| 127 | 197.8 µs | 165.6 µs | 1.20× | 1.16× |
| 128 | 202.0 µs | 122.8 µs | 1.66× | 1.55× |
| 256 | 660.5 µs | 274.5 µs | 2.36× | 2.21× |
| 1,000 | 8.368 ms | 1.349 ms | 6.15× | 5.46× |
| 4,096 | 147.7 ms | 6.725 ms | 21.53× | 17.80× |
| 8,192 | 612.9 ms | 14.17 ms | 43.20× | 30.18× |
| 16,384 | 2.438 s | 31.51 ms | 76.64× | 54.21× |

There were 11 stacks per size through 8,192 and seven at 16,384. Both versions returned the same answer on every paired request. At 16,384 the full Quick call fell from 2.46 s to 44.7 ms. The 54.21× ratio compares two versions of our certification pipeline.

With all three proposals using the new checker, Quick led the other two certified pipelines at each of 14 sizes. At 8,192 labels end-to-end times were 20.42 ms for Quick, 21.26 ms for Gates and 21.52 ms for Chitturi. Among 150 stacks the selector changed 10 Gates answers, 10 Chitturi answers and zero Quick answers.

[SplitStride.plan_correct](../../../lean/Direct/SplitStride.lean#L474) proves legality, sorting, the cap and an $O(n\log n)$ exchange bound for the exact shifted half-strides with $n=2h$ and even $h>128$. The proof covers the mathematical plan. The native implementation, damage repairs and speedups have separate empirical checks.

## Python calls and memory

The [Python benchmark](../python_cost.py) gives the adapters identical label conversion and also times the public calls. Each returned sequence must match across all three Quick paths.

| Python call at 8 labels | Portable | CPython extension |
|---|---:|---:|
| Gates adapter | 1.448 µs | 158.7 ns |
| 2009 adapter | 1.483 µs | 172.9 ns |
| Quick adapter | 1.412 µs | 111.8 ns |
| `sort(p, "quick")` | 1.496 µs | 165.4 ns |
| `quick(p)` | 1.433 µs | 106.4 ns |

**Matched adapters.** In the same CPython extension, Quick led both reconstructions by paired median at all 14 sizes. With the portable adapters it led both at 13 of 14 sizes, trailing Gates at 12 pancakes.

**Direct and public calls.** The direct CPython function led both historical adapters at all 14 sampled sizes. The direct portable call led at 12 sizes, with exceptions at 2 and 12 labels. With general dispatch the CPython and portable counts were 12 of 14 and 10 of 14.

The [reference extension](../python_reference.cpp) and [direct extension](../../../solver/python_quick.cpp) call the same Quick routine through the [same conversion helper](../../../solver/python_word.hpp). They are compiled separately. At 100 pancakes the paired Gates-to-Quick ratio was 1.086× in the reference extension and 1.279× with the direct call. See [all ratios](../../../../data/python-calls.csv) and [calculation details](../../../../data/README.md#python-entry-points).

<details>
<summary>Peak process memory and the first checked call</summary>

Each cell shows median peak process memory in decimal MB and median first-call time. The [process benchmark](../footprint.py) uses five processes per method at the two smaller sizes and three at the two larger ones. The peaks include the process and touched buffers. Timings exclude program startup and input generation.

| Labels | Quick | Gates | 2009 |
|---:|---:|---:|---:|
| 4,096 | 2.26 MB / 584.0 µs | 2.26 MB / 696.9 µs | 2.49 MB / 844.8 µs |
| 100,000 | 5.32 MB / 29.75 ms | 4.95 MB / 32.22 ms | 5.18 MB / 41.12 ms |
| 1,000,000 | 31.95 MB / 603.4 ms | 31.78 MB / 678.3 ms | 31.98 MB / 882.8 ms |
| 2,000,000 | 62.85 MB / 1.623 s | 62.55 MB / 1.802 s | 62.77 MB / 2.234 s |

At 100,000 labels the original Balanced build peaked at 52.51 MB after opening the proof data. Quick avoided that cost but its peak was 0.38 MB higher than Gates.

</details>

## Audit the data

Run from the repository root with Python 3.11+ and the standard library.

```sh
python3 proof85/benchmarks/classical/results/verify.py
```

The [independent checker](verify.py) verifies the archive digest, compares plans and paired inputs, then recomputes coverage, timing statistics, intervals, flip counts, crossover estimates and exchange totals. It checks the [readable primary table](uniform.csv) against the raw rows. The columns ending in `ci_low` and `ci_high` are the interval endpoints for the paired ratio. The suffix `_flips` gives mean flips, `_ns` gives median nanoseconds and `stacks_refined` counts stacks requiring a supplementary 2009 rule.

[measurements.zip](measurements.zip) contains data and test logs. Run `python3 -m zipfile -l proof85/benchmarks/classical/results/measurements.zip` to list the files. Each native plan includes a seed, input signatures, counts, timing rows and summaries. Stacks are generated from the seed. Lengths alone cannot establish that the sequence sorts. [Running the driver](../README.md#reproduce) independently replays the preflight solutions and checks that every timed repetition produces the same cuts.

| Directory | Contents |
|---|---|
| `trials/` | Recorded comparison used in this report |
| `recheck/` | Portability check using identical inputs. It stores hashes of repeated word and exclusion records and shares those rows with `trials/`. |
| `initial/` | Early comparison with online search in the 2009 reconstruction |
| `dispatch/` | [Python timings before the direct entry](measurements.zip) |
| `prior-array/` | [Physical timings before Array](measurements.zip) |
| `verification/` | Environment, test logs, build hashes, axiom checks and timing schedules |

The commit IDs in `SOURCE.txt` and `verification/environment.txt` identify builds from the original research history. This repository starts from a clean snapshot. To reproduce the comparison, use the [archived baseline](../../../../archive/baseline/README.md) and [input checksums](../prepare_refs.py). The original ZIP is preserved byte for byte.

The portability check repeated the main trial after making the bounds on the cyclic index explicit, pinning the baseline and addressing a macOS clock issue with libstdc++. Both timing runs used Apple Clang. Its median paired ratios were 1.177× against Gates and 1.443× against Chitturi. Quick led at all 31 sizes. The two trials share stacks and should not be pooled as independent data.

### Environment and limits

Apple M5 Max, macOS 27.2.1, Apple Clang 21.0.0, `-O3 -std=c++17`, CPython 3.14.10. Each native batch uses one thread, warmed tables and preallocated caller buffers. The main four trials ran in sequence. Follow-up plans used up to four workers, each keeping an entire paired batch together. Scheduling, contention and frequency changes can affect timings. See the [measurement protocol](../README.md#measurement-protocol) for the rotation order and clocks.

The median of the within-batch baseline ÷ candidate ratios is the speedup. For median ratio $r$, the time reduction is $1-1/r$. Intervals are two-sided sign intervals for the median assuming independent sampling. There is no adjustment for multiple sizes. Repeated sorted inputs measure timing variation.

Native Quick and both scalar historical checks each covered all **522,956,314 permutations through size 12**, including the empty stack. A separate 12-million-draw test reached 3,312,414 targeted configurations, used a supplementary rule in 140,415 and found zero misses. The full Lean verification reused byte-identical dependencies, rebuilt the affected targets, ran the tests and checked the axiom lists. These finite checks and the timings do not establish universal runtime dominance.
