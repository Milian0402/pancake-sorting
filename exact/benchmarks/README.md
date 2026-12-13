# Exact search and bounded sorting on the same inputs

The checked exact solver used **215 fewer flips** across 13,000 trials than choosing the shorter of the two bounded solutions on each trial. It saved one flip on 215 inputs and tied on 12,785. The [Lean proof](../ExactPancake.lean) covers the flip comparison for all valid inputs. The timing comparisons below describe this sample and machine only.

| Method | Total flips | Trials above the minimum | Median µs | 95th percentile µs | Largest trial median µs |
|---|---:|---:|---:|---:|---:|
| `sprint` | 193,327 | 1,858 | 5.75 | 12.50 | 39.33 |
| `short` | 191,548 | 215 | 17.18 | 152.85 | 302.21 |
| `proposal` | 191,333 | 0 | 2.00 | 16.00 | 1,293.67 |
| `checked` | 191,333 | 0 | 4.96 | 110.60 | 6,518.75 |

The checked solver was quicker than `short` on **11,478** paired trials and quicker than `sprint` on **6,342**. Its overall median was lower than `sprint`'s even though it lost more than half of those head-to-head comparisons. The two statistics answer different questions. In particular, `sprint` was more predictable at the slow end of this sample.

## Method

The [script](compare.py) samples 1,000 permutations independently at each of 13 sizes with `rng.sample(range(n), n)`. It creates one `random.Random(5059127 + n)` generator per size. There are 12,987 distinct stacks. Sampling with replacement produced 13 repeated trials at size eight, which are kept in the totals. Each size contributes equally. There are no larger stacks or deliberately hard inputs in this timing sample.

The measurements were taken on an Apple M5 Max running macOS on arm64 with Python 3.14.10, Apple Clang 21 and Lean 4.30.0-rc2. Each method runs on the same stack four times. The order rotates so that each method occupies each position once. Timings use `time.perf_counter_ns` around the warm Python call, excluding builds, library initialization, independent replay and the separate audit. Each trial contributes the median of those four times. The table uses the median and the nearest-rank 95th percentile of those trial medians.

- `sprint` and `short` use the [bounded native solver](../../proof85/solver/pancakes.py) with their ordinary Python interfaces.
- `proposal` calls the C++ exact search alone. A timing for this method excludes the Lean check.
- `checked` includes the C++ search, conversion to Lean lists and the in-process Lean optimality check. The two exact methods returned identical words in this run.

## Results by size

All four times are medians in microseconds. The last column counts strictly shorter solutions than both bounded modes.

| Pancakes | `sprint` µs | `short` µs | `proposal` µs | `checked` µs | Shorter than both / 1,000 |
|---:|---:|---:|---:|---:|---:|
| 8 | 2.500 | 2.479 | 1.167 | 1.812 | 0 |
| 10 | 2.688 | 2.646 | 1.292 | 2.198 | 0 |
| 12 | 3.438 | 3.417 | 1.458 | 3.104 | 0 |
| 13 | 4.500 | 19.114 | 1.593 | 3.688 | 13 |
| 14 | 4.979 | 42.927 | 1.729 | 4.896 | 7 |
| 15 | 5.438 | 51.114 | 1.938 | 6.708 | 10 |
| 16 | 5.708 | 55.802 | 2.042 | 7.000 | 15 |
| 17 | 6.031 | 57.323 | 2.281 | 8.239 | 22 |
| 18 | 6.740 | 69.802 | 2.500 | 11.292 | 27 |
| 19 | 7.229 | 81.646 | 2.958 | 17.198 | 24 |
| 20 | 7.792 | 83.989 | 3.417 | 18.052 | 22 |
| 22 | 8.698 | 109.864 | 4.562 | 29.730 | 30 |
| 24 | 9.312 | 136.115 | 6.396 | 52.614 | 45 |

## Reproduction

Run from the repository root. The [stored CSV](timings.csv) contains each input, all three solution words and all 16 call times in nanoseconds. A blank word represents zero flips.

```sh
make -C exact audit       # Check stored trials without measuring again
make -C exact benchmark   # Measure again into exact/.build/timings.csv
```

The audit regenerates the stacks, replays all words, checks both bounded modes against the integer cap, and verifies every exact solution with the separate compiled Lean checker. The timing run also checks every return value from all four repetitions. Timing depends on hardware, input mix and system load. Hard instances can take much longer than the medians here. See [Witnesses.lean](../Witnesses.lean) for explicit difficult inputs and [the solver guide](../README.md) for node budgets.
