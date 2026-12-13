> **Earlier experiments.** This directory records the 21/13 stage. The [later proof](../PROOF.md) gives a stronger bound with a different set of moves.

# Pancake sorting in fewer flips

12 December 2026 · Ordinary unsigned permutations · Prefix reversals only

These experiments use the same legal flips as the [formal 21/13 result](../proof21/README.md). The Lean theorem guarantees **⌊(21n + 22)/13⌋**. This directory also proposes **⌊(21n − 10)/13⌋** for n ≥ 2 using extra finishing tables. That stronger formula would allow 1,614 flips at n = 1,000. It depends on mathematical arguments outside the Lean proof. The tables and the beam search play no role in the Lean theorem.

## Guide to the results

| Stage | Result and evidence |
|---|---|
| [Early #79 review](review79/README.md) | Historical 13/8 checks, 3,379 targeted witnesses and exhaustive runs at sizes nine and ten |
| [Short finish](history/README.md) | Early ⌊(13n + 6)/8⌋ proposal and partial search. The merged #79 proof now covers this bound. |
| [Signed endings](base/signed.md) | Conditional ⌊(13n − 5)/8⌋ and the remaining examples from that stage |
| [Overlap argument](base/README.md) | Proposal for ⌊(21n − 6)/13⌋, with replacement plans and finite checks |
| [Second audit](audit/README.md) | Independent reimplementation of finite checks and an [opening](audit/opening.md) for a proposed −7 constant |
| [Extended endings](extension.md) | Proposed −10 constant, used as the search budget in `pancake.py` |
| [8/5](search85/README.md) and [71/44](open71.csv) | Partial replacement plans and unresolved cases, discussed below |

The experimental plans use the 3,453 ordinary leaves from [801e1e8](../archive/13-8-initial/README.md). Their indices refer to [that snapshot](base/), which differs from the 3,446 ordinary leaves in merged #79. Benchmark comparisons use the [merged sorter](../src/pancake_13_8_sorter.py). The historical notes describe the state of each search at the time.

## What to run

Run from `experiments/`. Use Python 3.11 or later with assertions enabled. To enable the fast path, run the build once with a C++17 compiler and a POSIX shell. The build writes beam.so in this directory. No Python packages are needed.

~~~sh
sh build.sh
python3 pancake.py 3 2 0 1 4
python3 pancake.py --mode dual 3 2 0 1 4
python3 pancake.py --mode fewer 3 2 0 1 4
~~~

Inputs are the integers 0 through n−1 in physical order, top first. Each output integer is the number of pancakes to reverse at the top. On the first example the fast path returned [4, 2]. The first reversal makes [1, 0, 2, 3, 4], then the second finishes.

| Mode | When to use it |
|---|---|
| fast | Default. Use this for speed. It runs the compiled search and checks the result by replay. If the library is absent or the search misses its limit, it calls fallback. |
| dual | Search both the original and inverse permutations at widths 12 and 32. It aims to improve flip counts without calling the PR for comparison. |
| fewer | Use this when each flip is costly. It gives exact solutions through nine pancakes. Above nine it chooses the shortest of the dual output, the bounded solver and the PR. It spends more CPU time. |
| fallback | Run the proposed bounded Python construction directly, without the compiled search. It can load substantial tables. |

For a batch, import fast, dual, fewer or fallback from pancake.py and pass a list. The fast mode needs the compiled library for the timings below. The package was tested on macOS arm64 with Python 3.14.10. The optional lookup tables are split into chunks. The earlier signed and exact Python tables can still consume several hundred MB. Leave endings.zip in place.

## Head-to-head comparison with #79

From the repository root, run `make bench-21`. The [comparison script](compare_all.py) replays each answer and checks its length against that method’s budget. The [recorded run](comparison.jsonl) used seed 38429381, macOS arm64 and Python 3.14.10. Here are the mean flip counts and the medians of the solve times for the same 100 uniform permutations of size 200.

| Method | Mean flips | Fewer / equal / more flips than #79 | Median ms |
|---|---:|---:|---:|
| #79, Python | 247.22 | — | 20.446 |
| 21/13, Lean traversal and validation | 245.70 | 55 / 7 / 38 | 2.637 |
| Fast, Python with compiled C++ search | 210.18 | 100 / 0 / 0 | 0.458 |

All six orders of the three methods are run with five warm-up inputs per batch. The table uses the median over stacks of each stack’s median time across orders. Startup, input parsing and printing are excluded. The [Lean benchmark](../proof21/Bench.lean) aborts if the candidate is invalid. No fast fallback occurred in the recorded groups. These measurements depend on language, compiler, hardware and inputs.

Two examples show why the new guarantee cannot predict the winner on individual stacks.

* Put `[0, 1, 3, 4, 2]` above the ordered suffix 5 through 199. The flip counts were **4 / 9 / 4** for #79, Lean and fast respectively.
* Use `p[i] = (99*i) % 200`. The counts were **204 / 227 / 232**. Over all 78 nontrivial coprime strides in the test, fast used more flips than #79 five times. It also lost on 124 of the 46,232 permutations of sizes two through eight.

The raw file also includes all permutations of the first five labels above an ordered suffix and 12 random stacks of size 1,000. The separate historical runs below use their own samples.

## Earlier measurements

I compared the default function with the Python program at [eaefb8d](../archive/13-8-revised/README.md). Both programs received the same permutations. I used fresh seeded uniform inputs, checked every result, warmed both programs, and alternated their execution order. Times are median milliseconds per stack over four to six batches, excluding startup and compilation. Other work was running on the machine. The compiled inner loop is part of the speed difference.

| Pancakes | Stacks | PR mean flips | Fast mean flips | PR ms | Fast ms |
|---:|---:|---:|---:|---:|---:|
| 20 | 240 | 23.60 | 19.04 | 0.257 | 0.025 |
| 100 | 80 | 122.34 | 104.23 | 5.50 | 0.181 |
| 300 | 24 | 370.17 | 316.08 | 50.44 | 0.989 |
| 1,000 | 10 | 1,232.5 | 1,053.1 | 591.25 | 7.86 |

Across those 354 stacks the fast method used fewer flips 352 times and tied twice. The 1,000-pancake comparison had a small sample. It averaged 14.6% fewer flips and about a 75× speedup in elapsed time per solve. No fallback was needed in these batches. These results give no worst-case runtime guarantee.

### How the new search handles difficult inputs

On 850 structured stacks, fast lost to the PR 12 times. Eleven losses came from arithmetic strides. For those patterns the inverse permutation also has a regular structure, often with a different stride. This suggested trying both directions. The remaining loss had long runs. In the wider search I also allowed setup flips when a direct join was available near the end. On that input the change reduced the answer from ten flips to nine. The dual mode combines the two ideas.

The 850 inputs influenced the design. I tested it again on a fresh set of 806 strides and 500 stacks built from shuffled intervals. These are counts of **wins / ties / losses** in flips against the PR.

| Test inputs | Fast | Dual |
|---|---:|---:|
| Original 850 structured stacks | 776 / 62 / 12 | 813 / 37 / 0 |
| New 1,306 structured stacks | 1,222 / 51 / 33 | 1,251 / 44 / 11 |

On the new structured set the mean counts were 118.78 flips for the PR, 107.80 for fast and 104.92 for dual. The slower fewer mode won 813 and tied 37 on the original 850. Since it also runs the PR and keeps the shortest result, its absence of losses is by construction.

On a fresh sample of 12 uniform 1,000-pancake stacks the PR averaged 1,233.08 flips, fast 1,054.58 and dual 1,039.83. The median per-stack times over three batches were 638.70 ms, 8.49 ms and 55.98 ms, respectively. All three methods saw the same stacks and took turns running first. This small follow-up tests the tradeoff between speed and flip count. See test_dual.py and dual.txt for the input generator and raw measurements. Equal scores can be ordered differently by different C++ libraries, so the exact search results can vary across platforms.

On all 409,113 permutations of sizes one through nine, fast returned a valid solution within the cap. It matched the exact shortest distance on 371,016 of them. The largest observed gap was four flips. Dual reached the shortest distance on 397,941 of them and its largest gap was one flip. It used fewer flips than fast on 28,086 permutations. See bench.txt, dual.txt, fewer.txt, test.txt and exact_dual.txt.

## How the fast path works

Append a fixed sentinel n to the stack and count neighboring pairs whose labels differ by more than one. A prefix reversal changes only the contact at its cut. Each move can remove at most one bad contact. This gives a lower bound on remaining flips and a safe way to reject candidates that would exceed the cap.

By default the search keeps up to twelve candidates per depth. It tries direct joins first. Where none are available it samples setup flips, giving preference to exposed endpoints that permit another join. At widths above twelve and with at most ten bad contacts it also samples setup flips alongside direct joins. A score uses the bad-contact count, the singleton count and immediate choices. A hash helps drop duplicates. These choices can discard a good path. The Python wrapper therefore checks the returned word and retains the earlier construction as a fallback. Only a verified sorting word under the cap can be returned. For inverse search, reversing the sequence of prefix lengths converts a solution of the inverse permutation to one for the original permutation, since every generator is an involution.

## Verification and further work

Run each check separately from the package directory. The old certificate in base is unchanged from the earlier proposal and uses the PR's [801e1e8 version](../archive/13-8-initial/README.md). See base/README.md for its full list of checks.

~~~sh
python3 base/verify21.py
python3 base/verify.py
python3 check_open.py
python3 check_short.py
python3 threshold.py 4
python3 threshold.py 5
python3 threshold.py 4 --output-order
python3 threshold.py 5 --output-order
python3 check_dispatch.py
python3 test.py
python3 bench.py
python3 test_dual.py
python3 exact_dual.py
python3 test_fewer.py
python3 frontier71.py
~~~

The first nine commands use standard Python. Run the build before the performance and compiled solver tests. The optional second opening check uses the commands below.

~~~sh
c++ -O3 -std=c++17 openproof.cpp -o openproof
./openproof
~~~

The new finishing checks verified 30,002 shorter small plans, then 198,861 and 805,510 exceptional signed keys. Two enumeration procedures matched the stored key sets. A separate routing test exercised 3,962 physical examples with nonuniform block lengths. The finite computations rely on the general reasoning in extension.md.

### Open coefficient searches

**71/44.** The potential 71S + 94B charges 44 per flip, with S counting singleton runs and B counting longer blocks. [The checker](frontier71.py) now verifies 3,410 of the original 3,453 ordinary leaves, including 1,270 [replacement trees](plans71.json.gz). It checks 53,929 words and replays 53,922 on concrete inputs. Seven have incompatible physical contacts. It also checks the [open list](open71.csv) and rewrites it only with `--write`.

Repairing leaf 124 leaves **43** ordinary leaves, split across families 3-1 (15), 8-1 (18) and 9-1 (10). Each removes five singletons and creates a block in six flips. That releases 261 points against a cost of 264. A direct singleton pair would earn four points above cost. The question is whether every realization admits enough savings.

**8/5.** The [original search](search85/README.md) repaired 658 of the 3,218 outstanding keys, leaving **2,560**. A separate restart with different weights repaired 1,253 of 1,313 leaves, leaving **60**. The two counts refer to different partitions and cannot be added. The [obstruction argument](search85/obstruction.md) concerns a restricted method that keeps the original runs intact. Neither coefficient is proved.
