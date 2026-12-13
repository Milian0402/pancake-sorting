[Overview](../README.md) · [Proof](../PROOF.md) · [History](../HISTORY.md) · [Benchmarks](../docs/BENCHMARKS.md)

# Reading the evidence

All CSV files have headers. Pancakes are numbered from 0, with the top first. Flip lengths count pancakes, including the top one. Times in columns ending in `_ns` are nanoseconds. Run `make verify-results` at the repository root to check the tables using Python 3.11 or later. No network access or packages are required.

## Mathematics and search

| Table | Unit of observation | How to check it |
|:---|:---|:---|
| [cases.csv](cases.csv) | One of 3,292 old words, indexed by state and word starting at zero | [Symbolic inputs and sequences](../proof85/history/history.jsonl) · [Case replay](../proof85/history/README.md) |
| [axioms.csv](axioms.csv) | One of 25 Lean declarations. A 1 marks a transitive dependency on the named axiom. | [Trust.lean](../proof85/lean/Trust.lean) · [Run the audit](../docs/VERIFY.md#complete-lean-proof) |
| [distances.csv](distances.csv) | One stack size from 0 through 12. Column `d7` counts permutations at distance 7, and likewise for the other distances. | [Graph audit](../proof85/solver/test_diameter.cpp) · [Exact diameter theorem](../proof85/lean/Direct/Diameter.lean#L93-L96) |
| [pairs.csv](pairs.csv) | One even size from 6 through 16. Here `d7` counts perfect matchings requiring 7 flips to bring all prescribed partners together. | [Pairing search](../archive/case-tree/research/2026-11-10/src/pairup.c) |
| [patterns.csv](patterns.csv) | A starting permutation and a shortest list of prefix lengths, each space-separated | [Repeated patterns](#repeated-patterns) |

In the case table, `prior_repair` and `prior_obstruction` are indicators from the earlier search. Let $s$ be `singles_used`, $b$ be `bars_added` and $k$ be `steps`. The old margin was $8s-11b-5k=-1$. The new margin is $8s-10b-5k$. Use the smallest new margin per state to reproduce the second count in the [history](../HISTORY.md#the-3218-cases).

The histogram checks compare row totals and maxima. The matching check also compares every distance count with one and four workers. To repeat the underlying searches, use `make -C proof85 all-distances` for the sorting graph, and `make verify-pairs` for the much smaller graph of matchings. A prescribed pair can be in either orientation, and the pairs can be in any order. That accounts for the different distances in the two tables.

## Repeated patterns

Start with `0 2 4 1 3` for S or `0 3 6 1 4 7 2 5` for T. Append copies with each label increased by the number of pancakes already present. The original [November notes](../archive/case-tree/research/2026-11-10/README.md) number the same pancakes starting at 1.

| Pattern | Copies | Distances in increasing order of copies |
|:---|:---|:---|
| S | 1 through 8 | 5, 11, 16, 22, 27, 33, 38, 44 |
| T | 1 through 5 | 9, 18, 27, 36, 44 |

`python3 scripts/check_history.py` replays the upper witnesses. For a full independent lower check, run `make verify-patterns`. The largest two cases can take tens of minutes. The [C++ checker](../scripts/check_patterns.cpp) counts gaps between nonconsecutive neighbors, including a fixed plate below the stack labeled $n$. Each flip can remove at most one gap. The checker tries all legal lengths that leave enough moves to remove the remaining gaps, starting with one fewer flip than the listed word. It reuses exclusions only on an exact stack match.

These finite searches support lower bounds on the pancake number at those sizes. They neither determine the diameter at 40 nor justify extrapolating the patterns indefinitely.

## Timing calculations

The main trial used [this plan](../proof85/benchmarks/classical/plans/uniform) and seed `0x438f2a67`. It covered 735 batches, 130,285 draws and 102,602 distinct input signatures. Each compiler run used the same stacks, plan and schedule, including repeated small permutations.

1. For each method in a batch, take the median elapsed time across the eight rounds and divide by the number of stacks in that batch.
2. Within each size, take the median of those batch times to obtain the displayed time. For a paired ratio, first divide each baseline batch time by the corresponding Quick time, then take the median. These two calculations generally give different ratios.
3. For the summary across sizes, give each size one vote. If the median paired ratio is $r$, the reduction in elapsed time is $1-1/r$.

The intervals are two-sided sign intervals for a median, with at least 95% nominal coverage under independent batches and no adjustment for multiple sizes. Blank interval fields indicate fewer than six batches.

| Table | Contents |
|:---|:---|
| [rounds.csv](rounds.csv) | 11,760 rounds with **total** checked time per batch. `Q`, `G`, `C` and `A` mark Quick, Gates, Chitturi and the alternate Gates priority. A dot marks a separate core-only measurement. |
| [planning.csv](planning.csv) | One row per compiler and size. Per-stack medians, paired ratios, intervals and batch wins. A ratio above 1 favors Quick. |
| [sensitivity.csv](sensitivity.csv) | Two compilers, three baselines, two ranges of sizes and three choices of which rounds to keep. [How to read the comparisons](#sensitivity-to-size-and-rounds). |
| [flips.csv](flips.csv) | Total flips and paired counts of fewer, equal or more flips, using the common inputs once. `supplemented` counts draws that used any extra 2009 rule. |
| [coverage.csv](coverage.csv) | Fresh comparison after excluding inputs requiring extra rules. |
| [other-inputs.csv](other-inputs.csv) | Repeat, validation, structured and large plans, kept separate. |
| [execution.csv](execution.csv) | Planning plus physical reversals. Per-stack median time, mean flips and mean exchanges. Ratios compare each method to Array. |
| [certification.csv](certification.csv) | Original and new Lean selector times with a fixed proposal, and the complete Quick pipeline with each selector. |
| [python-calls.csv](python-calls.csv) | Portable and CPython extension measurements with [matched adapters, direct calls and public dispatch](#python-entry-points). |
| [shorter.csv](shorter.csv) | Per-input lengths on a separate set of 3,724 stacks. `early` is 13/8, `intermediate` is 21/13 in `fewer` mode, and `short` uses the later search. |

[Original measurements](../proof85/benchmarks/classical/results/measurements.zip) contain the Clang trial and the supplementary plans. The [GCC repetition](gcc-times.csv.gz) provides all 47,040 corresponding raw timing rows, including the core-only phases. The common plan, flip counts and coverage matched byte for byte. The [table checker](../scripts/check_results.py) compares both schedules and reconstructs all ten timing and comparison tables. The [earlier paired corpus](../proof85/benchmarks/results.jsonl) supplies the lengths in `shorter.csv`.

### Sensitivity to size and rounds

Each row of [sensitivity.csv](sensitivity.csv) repeats the paired calculation above. The full range covers 31 sizes. The range starting at 16 excludes the eight smallest sizes, where Quick has several shortcuts. These ranges describe stack size. The [solver](../proof85/solver/quick.hpp#L628-L671) actually chooses its path using the prefix left after removing a sorted suffix.

`rounds_omitted` counts how many initial rounds to skip in **each batch** before taking its median. The original eight-round schedule places each checked method in each position once. The shorter schedules lose that balance. All three use the same inputs and timings. `sizes_favoring_quick` counts sizes with a paired median above 1. `time_saved_pct` is $100(1-1/r)$ using the unrounded median ratio.

### Python entry points

The [Python driver](../proof85/benchmarks/classical/python_cost.py) times five calls per round and rotates them through all five positions. Within a batch, take the median time per stack over the five rounds. Divide each baseline time by the matching Quick time **within that batch**, then take the median ratio across batches at that size.

| Ratio suffix | Quick time column | Call used for comparison |
|:---|:---|:---|
| `_over_adapter` | `quick_ns` | The same adapter as the historical solvers, in the same extension or portable library |
| `_over_direct` | `direct_quick_ns` | `quick(p)` |
| `_over_public` | `public_quick_ns` | `sort(p, "quick")` |

For each call, `gates` and `chitturi` are the baseline numerators. `adapter_over_direct` compares the two Quick entry points directly. In the archived `python_summary.csv` files, `gp` and `c09` denote Gates and Chitturi. The checker recomputes all six baseline ratios from `python_times.csv` and checks them against those summaries.
