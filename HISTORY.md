[Overview](README.md) · [Proof outline](PROOF.md) · [Exact example](docs/EXACT.md) · [Benchmarks](docs/BENCHMARKS.md)

# The search from August to December 2026

The project began with a question about the [2009 upper bound](https://doi.org/10.1016/j.tcs.2008.04.045). Could the same sequences of flips yield a smaller coefficient if we counted their progress differently? By December, the proof had changed both the sequences and the way it paid for them.

## August

**3–5 August · Replaying the published cases.** The [first check](archive/case-tree/PUBLISHED_18_11.md) followed 15,915 transitions in 2,296 records from the archived solution file. Of those records, 558 used their exact allowance. They were the first place to look for an improvement. Replaying a list of successful cases by itself says nothing about whether the list covers every stack.

**18–31 August · Testing different ways to count progress.** Charging for neighboring runs still left the fixed set of moves at 18/11. [Revealing neighbors only when needed](archive/case-tree/GAME_PROOF.md) recovered a 5/3 guarantee. A [more ambitious attempt at 1799/1100](archive/case-tree/RECORD_1799_1100_PROOF.md) found replacements for 306 cases, but a difficult configuration could recur after a reset. The argument never bounded its total cost.

**30 August · Trying to reuse nine patterns.** The [first test](archive/variants/README.md#a-shortcut-that-failed-on-30-august) matched only 9 of 302 ordinary cases. A second test tried to split each of six longer cases into two groups of six flips. None admitted the required split. After [installing the historical input](archive/case-tree/PUBLISHED_18_11.md#setup), run `python3 archive/variants/check_2009_attempts.py` to reproduce both counts. The final proof uses neither shortcut.

<details>
<summary>A rule that worked through size 12 and failed at 14</summary>

One proposed shortcut discarded the history of earlier moves. It allowed eight flips to turn the following stack into a single run of cyclic neighbors, in either direction.

`0 1 11 12 13 8 9 10 6 7 3 2 4 5`

It takes **nine**. The flip lengths `2 8 14 4 2 6 2 11 3` reach `11 12 13 0 1 2 3 4 5 6 7 8 9 10`. For the lower bound, enumerate all stacks at most four flips from the start (22,744) and all stacks at most four flips from the 28 acceptable cyclic endings (412,104). The two sets are disjoint. A path of length eight or less would meet in the middle.

This rules out one accounting shortcut. The [original rule](archive/case-tree/notebook/issue20-state-potential-refutation.md) kept information that the shortcut discarded.

</details>

## September

**2 September · The comb construction.** This attempt used a finite set of states to follow a chain of neighboring pancakes until a sequence of flips became available. The approach was later withdrawn. The archive keeps the [candidate certificate](archive/variants/data/comb_closure_certificates.json) and its [checker](archive/variants/src/verify_comb_closure.py) for comparison.

**11 September · Keeping part of the stack in order.** An [increasing segment](archive/case-tree/notebook/monotone-seed-sort.md) of $M$ pancakes anywhere in the stack gives a sorting sequence of at most $2(n-M)+2$ flips. A decreasing segment costs at most one more. The values in the segment can have gaps. This gives a useful guarantee on individual stacks, but the longest such segment can be short.

<details>
<summary>Why a long segment helps</summary>

Move the segment to the bottom in increasing order. For an increasing segment, flip through its end and then flip the whole stack. For a decreasing segment, also flip the segment itself while it is at the top, before flipping the whole stack.

Take the top pancake `x` next. Write the stack as `x R U V`, where `R` is the rest of the unsorted portion and `U V` is the increasing suffix. Split the suffix so every value in `U` is smaller than `x` and every value in `V` is larger.

1. Flip through the end of `U`. The stack becomes `reverse(U) reverse(R) x V`.
2. Flip one fewer pancake. The result is `R U x V`.

The ordered suffix has grown by one pancake. Skip flips of length zero or one. Repeating this insertion for the remaining $n-M$ pancakes proves the two bounds.

</details>

## October

**18–21 October · Giving the sorter a choice.** The search tried looking ahead before a difficult join, using either of the [two ways to pair neighbors](archive/case-tree/notebook/two-pairings.md) around a cycle, and [choosing a neighbor at random](archive/case-tree/notebook/randomized-run-game.md). On one deliberately difficult 240-pancake stack, switching the pairing took the same strategy from zero one-flip joins to 55. The experiments did not bound how often the difficult positions could return.

## November

**10 November · Separating hard stacks from hard strategies.** For the simpler task of bringing every prescribed pair together, an exhaustive search found worst-case costs of 4, 5, 6, 8, 9 and 10 flips for even sizes 6 through 16. The last search included all 2,027,025 matchings. A [separate search](archive/case-tree/research/2026-11-10/README.md) tested stacks built from repeated patterns. Some 32-pancake stacks require 36 flips, and some 40-pancake stacks require 44.

[Pairing counts](data/pairs.csv) · [Hard stacks and shortest solutions](data/patterns.csv) · [How to check them](data/README.md#repeated-patterns)

## December

**11–12 December · From 13/8 to below 8/5.** The first general improvement charged 13 points for a singleton, 17 for a longer run and eight for a flip. A more careful finish tightened the numerator from $13n+15$ to $13n+6$. The next proof let the sorter simulate moves before choosing which ones to perform.

| Stage | Outcome |
|:---|:---|
| [13/8](docs/13-8.md) | $\lfloor(13n+6)/8\rfloor$ for $n\ge2$. The Lean kernel checked the proof, including 494 finishing patterns. |
| [21/13](proof21/README.md) | $\lfloor(21n+22)/13\rfloor$. This improved the coefficient, but at size 85 it allowed 139 flips against the earlier 138. One finite check used Lean's native evaluator. |
| [71/44](experiments/README.md) | 3,410 of 3,453 ordinary cases verified. The remaining 43 prevented this approach from proving the proposed bound. |
| [8/5](experiments/search85/README.md) | A new price for a run resolved the old list below. The new decision tree also covered the cases outside that list. |
| 17327/10830 | [Repeated local savings](PROOF.md) lowered the coefficient by exactly $1/10830$ below 8/5, with a kernel-checked bound for every positive size. |

### The 3,218 cases

In the first 8/5 search, each saved sequence fell one point short. Searching for replacements repaired 658 of the 3,218 cases, leaving 2,560. A separate experiment left 60 open under different rules. Those counts describe different sets.

The [eventual fix](proof85/history/README.md) changed the price of a group from 11 points to 10. Every sequence in the original list created at least one more group than it consumed. That one-point change therefore paid off the deficit in every case.

| Points left over | Sequences | Cases by smallest surplus |
|---:|---:|---:|
| 0 | 985 | 952 |
| 1 | 2,305 | 2,264 |
| 2 | 2 | 2 |
| **Total** | **3,292** | **3,218** |

Some cases had several sequences. A lower price can hurt moves that *consume* groups, so this [replay](data/cases.csv) did not establish the theorem on its own. The [full argument](PROOF.md) checks the new branches and the small endings separately.

The final experiments separated [how few flips a stack needs](docs/EXACT.md), [how fast a computer finds them](docs/BENCHMARKS.md) and [how much data they move](docs/BENCHMARKS.md#applying-the-flips).

[Explore the archive by question](archive/README.md) · [Reproduce the checks](docs/VERIFY.md)
