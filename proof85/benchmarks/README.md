# Comparing sorting words and running times

The theorem limits the number of prefix reversals for every input. Two practical questions are separate. How often do we return a shorter word than the earlier solvers? How long does it take to find the word?

For the current `quick` and `array` modes, see the [paired comparison with the 1979 and 2009 algorithms](classical/results/README.md). It covers checked planning, physical array execution, Python and Lean. The [reproduction guide](classical/README.md#reproduce) includes a read-only audit of the saved data.

The results below compare the first solver below 8/5 with the 13/8 and 21/13 solvers. The raw files and command-line options use `79` for 13/8 and `80` for 21/13.

## Flip counts on 3,724 paired inputs

Each program received the same stack. We checked every returned prefix length, replayed the word to the identity and checked the corresponding upper bound. See the [complete lengths](results.jsonl), [input generator](../solver/corpora.py), [runner](../solver/compare.py) and [independent summary](../audit/results.py).

| New method | Total flips | Fewer than 13/8 | Tied | More | Fewer than 21/13 `fewer` | Tied | More |
|---|---:|---:|---:|---:|---:|---:|---:|
| `sprint` | 560,741 | 3,129 | 590 | 5 | 714 | 1,572 | 1,438 |
| `balanced` | 558,141 | 3,142 | 581 | 1 | 935 | 2,037 | 752 |
| `short` | 555,465 | 3,148 | 575 | 1 | 1,293 | 2,430 | 1 |
| `short` with 13/8 | **555,462** | **3,148** | **576** | **0** | **1,293** | **2,431** | **0** |

The earlier totals were 631,402 for [13/8](../../src/pancake_13_8_sorter.py) and 558,851 for [21/13](../../proof21/README.md) `fewer`. The last row is the pointwise minimum of the two replayed lengths. [compare79.py](../compare79.py) implements that choice. With `--certify` it submits both proposals to Lean. The [selector theorem](../lean/Direct/Compare.lean) gives a universal comparison with any valid word supplied to it. The comparison with 21/13 in the last row is only a measurement on this corpus, since that program is not called by `compare79.py`.

| Family | Stacks | `short` wins against 13/8 | Ties | Losses |
|---|---:|---:|---:|---:|
| Uniform, 200 labels | 200 | 200 | 0 | 0 |
| Uniform, 1,000 labels | 48 | 48 | 0 | 0 |
| Coprime strides with random offsets | 1,676 | 1,667 | 9 | 0 |
| Shuffled, independently oriented intervals | 600 | 535 | 65 | 0 |
| One to fourteen random prefix reversals | 600 | 99 | 501 | 0 |
| Coprime strides with one to three swaps | 600 | 599 | 0 | 1 |

The loss was case 411 (zero-based) in the last group. Start with $p_i=39i\bmod 236$ and swap positions $(0,25)$ and $(5,70)$. The standalone `short` solver took 244 flips, the previous solver 241. The combined solver keeps 241. This is a [regression test](../test_compare.py). A sorted stack gives a different reason a strict improvement on *each input* is impossible. Zero flips is already optimal.

## Time per call

The measurements below are from warmed Python calls, including the validation performed inside each solver. Each cell reports **mean flips / median milliseconds**. Timing the standalone methods excludes the cost of running another solver for comparison or starting a Lean process.

| Method | 200 labels, 200 stacks | 1,000 labels, 48 stacks |
|---|---:|---:|
| 13/8 | 246.76 / 22.363 | 1,236.33 / 636.558 |
| 21/13 `fast` | 210.12 / 0.471 | 1,054.73 / 8.281 |
| 21/13 `dual` | 206.66 / 3.351 | 1,040.06 / 56.679 |
| `sprint` | 207.86 / **0.197** | 1,040.71 / **1.455** |
| `balanced` | 207.63 / 0.384 | 1,040.71 / 2.691 |
| `short` | **205.34** / 2.538 | **1,032.02** / 20.221 |

[Raw times](timing.jsonl) are in nanoseconds. [timing.py](../solver/timing.py) rotates six methods over six passes, shuffles the stacks in each pass and checks that every result is unchanged. For each stack take the median across passes, then the median across stacks. The run used macOS on arm64, Python 3.14.10 and Apple Clang 21. Other verification work was running concurrently. The comparison includes differences between Python and compiled C++ implementations. Cold starts, other distributions, hardware and compiler choices can change the times. The theorem makes no claim about elapsed time.

## How candidates are found

* [The native entry point](../solver/pancakes.cpp) first strips a sorted suffix. Removing the largest correctly placed labels projects any prefix reversal to a shorter prefix reversal or an identity. Conversely, a word for the shorter problem works without touching the suffix.
* For active prefixes through ten, a breadth-first table gives shortest paths. For eleven and twelve, [bounded search](../solver/dozen.hpp) uses a lower bound from missing adjacencies, increasing the budget until it finds a path. [An independent graph check](../solver/test_diameter.cpp) replays each path and checks that lengths differ by at most one across every edge. Since the identity has length zero, any path must be at least that long.
* On larger inputs [beam search](../solver/beam.hpp) retains promising partial words of equal length. Additional candidates come from trying different widths, special cyclic orders and the inverse permutation. Reversing the word for the inverse works because each prefix reversal is its own inverse. The beam scores only guide search.
* The [large-stack engine](../solver/scale.cpp) can reverse a prefix without moving each label in memory. It tracks oriented intervals and can use the [ordinary traversal](../solver/traverse.hpp). Every answer has to sort the original stack and fit the cap. The [Python wrapper](../solver/pancakes.py) can use the Lean executable as a fallback.

## Exact distances through twelve

The [complete histograms](distances.csv) cover 522,956,314 permutations, including the empty stack, and 2,852,032,243 undirected edges. A column `d` followed by a number counts stacks at that exact distance. Six of the 39,916,800 stacks of size eleven require 13 flips. At size twelve, 167 of 479,001,600 require 14. The [Lean diameter theorem](../lean/Direct/Diameter.lean) separately proves the maximum in each row. The individual frequencies come from the exhaustive native audit.

## Reproduction

Run from `proof85/`. The first command checks input hashes, totals, all paired comparisons and timing calculations using the recorded data. The second runs the exhaustive graph check. The last two commands regenerate the 3,724 paired comparisons with the 13/8 solver, including a pass through the Lean selector.

```sh
python3 audit/results.py
make all-distances
make verify-lean
python3 test_compare.py --through 0 --paired --lean
```

The [earlier 21/13 implementation](../../proof21/README.md), its experiments and the 13/8 sorter are bundled at the repository root. To regenerate the comparisons, stay in `proof85/`. All stacks here have at least ten labels, so 21/13 `fewer` is exactly the shortest of `dual`, `fallback` and 13/8. The replay reuses the recorded result for each of those methods.

```sh
BASELINE="$(cd .. && pwd)"
(cd "$BASELINE" && sh experiments/build.sh)
make benchmarks BASELINE="$BASELINE"
python3 solver/timing.py "$BASELINE" .build/timing.jsonl \
  --seed 0x374086bf --methods 79 80fast 80dual sprint balanced short --rounds 6
python3 audit/results.py .build/results.jsonl --timing .build/timing.jsonl
```

The seed determines all six groups in order. The families deliberately include structured cases. Pooling them gives a useful regression check but does not estimate an expectation over all permutations.
