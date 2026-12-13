# Comparing pancake solvers on identical stacks

[Results and exceptions](results/README.md) · [Timings at all 31 sizes](results/uniform.csv) · [Independent audit](results/verify.py)

This experiment asks two questions. How long does each method take to produce a checked sorting word? How many flips does it return? Time and flip count can favor different choices.

Call `pancakes.quick(stack)` or `pancakes.sort(stack, "quick")` in [the solver](../../solver/pancakes.py). The default remains `balanced`. The two historical implementations live only in this benchmark.

## What runs

* **Gates–Papadimitriou (1979)** implements [Algorithm A and Figures 1 and 2](https://doi.org/10.1016/0012-365X%2879%2990068-2). Labels are cyclic while joining blocks. We prefer the singleton case, then the lower modular neighbor when either side works. `gates-direct` also tests a different allowed priority, taking the first eligible neighbor starting with the larger modular neighbor and removing an already sorted suffix first. The ordinary `gates` column is the primary comparison.
* **Chitturi et al. (2009)** follows [Table 1 and Sections 2–4](https://doi.org/10.1016/j.tcs.2008.04.045) with the archived macro sequences described below. The same cyclic finishing step completes both historical methods. Redundant length-one cuts are omitted and adjacent equal cuts cancel.
* [**Quick**](../../solver/QUICK.md) uses ordinary consecutive labels and a fixed plate. It joins runs, tries the opposite preference or the inverse when necessary, and limits the word to the [existing cap](../../solver/limits.hpp). Small tables handle short inputs. For damaged half-strides a cycle decomposition can repair misplaced labels before the exact stride word runs. The solver independently replays the word and rejects an over-budget result. The timed wrapper includes a sprint fallback on a miss.
* **Array** uses the same checks as Quick and favors shorter physical reversals. It can return a different word. `pancakes.sort(stack, "array")` requests this policy.
* **Sprint, balanced and short** use the existing search policies. Names ending in `82` use a separate build of [the earlier source](../../../archive/baseline/README.md). The benchmark fails if the old and updated versions of a policy return different cuts on any paired input.

These are new C++ implementations of the two historical methods. The times are specific to the implementations, compiler, hardware and inputs. The papers concern worst-case flip bounds. No asymptotic runtime or instance-by-instance speed claim follows from these measurements.

## What the 2009 comparison covers

[The archived solution file](../../../archive/case-tree/PUBLISHED_18_11.md#pinned-source) has 2,296 records. The article reports 2,220 cases. The recovered file is a different artifact. [The compiler](make_cases.py) checks its decompressed SHA-256 digest and compiles 2,289 compound physical sequences. Six simple cases are implemented directly. The remaining record, `9-1c-p`, is an induction step with no physical cuts.

The driver classifies the top and the two neighbors in cyclic label order. For cases 3, 8 and 9 it first accounts for any extra contacts or a simple succeeding case. Otherwise it restores the initial configuration and tries the archived rules. Matching uses the actual runs, their order, touching boundaries, and required label contacts. Cuts are computed from the lengths of those runs and intervening regions.

Some concrete cases have no literal match. For example, two roles introduced at different stages can designate the same neighboring run. The [supplementary compiler](make_refinements.py) generates 577 further rules for cases 3–1, 8–1, 9–1 and 8–8. It specializes a symbolic description by extending a target contact and allowing runs to touch. A branch-and-bound search at build time scores only known adjacencies. The compiler checks each word against the potential before emitting it. It reads no timed inputs. These extra rules are a reconstruction choice and remain in a separate table.

Both tables contain actions ready to use. The benchmark stops on a miss. It never substitutes another solver for either historical method. The trace uses a separate stack representation and checks the actual change in 18 times the singleton count plus 24 times the block count. The target is 11 points per flip outside the terminal case. The implementations share the case dispatch, so these checks support correctness of the resulting words without establishing historical identity or exhaustive coverage for arbitrary sizes.

`coverage.csv` counts direct, already paid, terminal, simple-successor, table, alternate-table and supplementary steps. `c_refinement` counts uses of the added table and `stacks_refined` counts inputs needing it. `clean_speedup` restricts the 2009 comparison to whole batches with zero uses. It is empty if no such batch exists.

The separate `covered` plan samples fresh uniform permutations and excludes any that need the supplementary table, using the scalar or tree trace before timing. `excluded.csv` records each exclusion with the input signature and number of supplementary steps. This tests sensitivity to the reconstruction. Eligibility changes the input distribution, so the main unfiltered results remain the primary comparison.

## Reproduce

To **check the recorded measurements**, run `python3 results/verify.py` from this directory. It uses the Python 3.11+ standard library, reads the archived rows in place and needs no network, compiler or Lean installation.

To **produce fresh timings**, use a C++17 compiler, Make and Python 3.11+ on Linux or macOS. Install the [external case file](../../../archive/case-tree/PUBLISHED_18_11.md#setup) once. Run `make fetch-2009` from the repository root, or import a saved copy using the linked instructions. The [build helper](prepare_refs.py) checks the input, the [earlier solver sources](../../../archive/baseline/solver) and both generated table hashes. Once the source is installed, the build runs offline without Git history.

For a separate copy of either input, set `BASE_SOLVER` to its source directory or `PUBLISHED_CASES` to its gzip file. The optional `CASES_INC` accepts a byte-identical generated table. Use absolute paths.

Run from `proof85/benchmarks/classical/`. The first three commands build the drivers, test a small sample and check the existing policies against the [archived solver from before Quick](../../../archive/baseline/README.md). The remaining commands run the longer measurements.

```sh
sh run.sh build
sh run.sh smoke
sh run.sh equivalence
sh run.sh all
sh run.sh covered
sh run.sh execute
sh run.sh execute-check
sh run.sh delivery-checked
sh run.sh delivery
sh run.sh motion-checked
sh run.sh motion
sh run.sh python
sh run.sh footprint
```

Use `sh run.sh cpython` for the optional direct CPython trial. It requires the development headers for the running interpreter on macOS or Linux. Both Python trials use the same list conversion for all three adapters and separately time `pancakes.sort(stack, "quick")` and `pancakes.quick(stack)`. The results label these two calls `public_quick` and `direct_quick`. The `quick` column measures the matched adapter. The portable trial disables the optional extension in its own process. Each batch checks that the two public functions and Quick adapter return identical words. The Python measurements include converting labels, the native call and constructing the returned list.

Run `sh run.sh audit 12 0` for exhaustive scalar replay of both historical algorithms on every stack through size twelve. Use `sh run.sh audit 9 2500` for a shorter exhaustive and random check. The separate `sh run.sh refinements 3000000` test biases the input toward the four hard case groups and checks the actual potential on both sides of each supplementary word by scanning the whole stack. In `proof85`, `make test` exercises the updated solver, including the test for the 2,304-label perturbed stride. A longer independent check of Quick is available after `make native`.

```sh
cd ../../solver
c++ -O3 -std=c++17 -I.build test_quick.cpp pancakes.cpp scale.cpp -o .build/quick_exhaustive
.build/quick_exhaustive exhaustive
```

Run `make verify-lean` in `proof85` for the formal results. [FastReplay](../../lean/Direct/FastReplay.lean) preserves the old selector's answer on every input. [SplitStride](../../lean/Direct/SplitStride.lean) proves correctness, a flip cap and an exchange bound for the recursive half-stride plan. The native code and empirical speed measurements have separate checks.

After `sh run.sh python`, run `python3 lean_cost.py /path/to/old/certified /path/to/new/certified .build/lean` from this directory. The [baseline instructions](../../../archive/baseline/README.md#earlier-lean-selector) build both versions from this repository. The selector trial holds the proposed word fixed. The pipeline trial includes the Python call, native solver and persistent Lean process. The three historical-comparison columns use the same new selector for all proposals. Statistics include any cases in which the checker replaced a suggestion with a shorter word.

## Measurement protocol

The [plans](plans) fix family, size, batch count, stacks per batch, rounds, method IDs and phases. [The generator](families.hpp) derives each batch from the run seed, family, size and batch number. It uses a reproducible shuffle with rejection sampling. Inputs include uniform permutations, short random flip sequences, shuffled signed intervals and pairs, shuffled short prefixes, sparse swaps, modular progressions, shifted and perturbed strides, rotations, reflections and trivial orders. Repeated inputs are possible, especially for small sizes and structured families.

The validation plan has its own seed. It includes unsampled sizes near representation boundaries, new random inputs at selected sizes, already sorted stacks, shuffled runs of lengths two, three or eight, and mixed run lengths between one and five. The `multiswap` family applies between four and `3 + max(1, floor(n/50))` random transpositions to a shifted half-stride. A transposition can select the same position twice. The smoke and equivalence plans are correctness checks.

The native harness runs one thread. In the native checked comparison, the public Quick entry point also checks the size range, pointers and output capacity, enforces the cap and writes a source code. The historical benchmark adapters assume valid caller buffers and have no source field. These differences matter for very short calls, including a sorted stack that returns immediately. All methods see the same inputs in a batch and share the same compiler options. The historical implementations use the same compact arrays, prefix primitives, large position indexes, input check and replay routine as Quick. For long cyclic runs, a [missing-edge index](cyclic_gaps.hpp) replaces repeated scans after the number of scanned positions exceeds twelve times the stack length. Both historical controls use it where applicable. A separate scalar or tree implementation confirms every primary historical word. Replaying all proposals with the earlier plain-array or tree checker outside timing also guards against a common error in the faster replay path.

The checked clock includes validation, generating the word, any native fallback and final replay. The core clock skips input validation and replay. It records a separate run, so subtracting those clocks is only an estimate. Generating data, opening the proof book, building tables, preallocating caller buffers, cross-checks, Python conversion, Lean certification and process startup are outside native timing. The optional Python trial measures the common conversion adapters and actual public Quick API in a warm process.

The recorded native trials use `std::chrono::steady_clock`. On macOS with libstdc++, that clock can round a short batch to zero. The driver uses the monotonic `CLOCK_UPTIME_RAW` counter on that combination. The historical measurements used Apple Clang with libc++.

Method order is shuffled and rotated within each batch. Every timed repetition must reproduce the preflight word exactly. `words.csv` records a 64-bit input signature, gaps, flip counts, and route information. `times.csv` records the duration of one batch in nanoseconds. [The summary script](summarize.py) checks completeness, replay lower bounds, caps and paired counts. It divides elapsed time by batch size and takes the median over rounds and then over batches. The 95th percentile is across batch medians.

For each pair the speedup is the median of baseline time divided by candidate time within a batch. Higher than one favors the candidate. A two-sided sign interval gives at least 95% nominal coverage for the median under independent sampling. Fewer than six batches leave the interval blank. Intervals are descriptive, with no adjustment for multiple sizes or hardware drift. Repeated samples of a sorted input measure timing variation only.

The separate `execute` plan measures the complete checked call followed by actually applying its flips to an array of 32-bit integers. Before the clock starts the driver copies each input into the same reusable working storage for every contestant. It validates each cut and uses `std::reverse` during timing, then checks the word and sorted output after stopping the clock. The `apply` phase therefore includes both the solver's internal replay and literal execution on the user's array. `moves.csv` records total prefix lengths and the sum of the floor of half each length. This last number is an exact count of pair exchanges for literal reversals. It does not measure memory traffic. `execution.csv` summarizes the same quantities by input family, size and method.

The `execute-check` plan adds short sizes around the packed representations. The `delivery` plan measures the Array policy, Quick and both historical approaches on shuffled and structured inputs. The `motion` plan isolates half-strides and two levels of damage. The `-checked` partner of each uses identical inputs and omits the final array execution. `array_split` and `array_near` count the two special Array routes. The two clocks are independent measurements.

The footprint trial starts a fresh process for every method and stack. It records process peak resident memory before and after the first checked call with the same input and preallocated output buffer. The reported peak includes the process and touched storage. It is not a count of the solver's allocations. The first call includes loading the proof book for policies that need it. Stack generation, program startup and the separate replay are outside this clock. High-water marks are read with `getrusage` before the independent checker runs. System memory management can affect them.

Results go under `.build/<plan>`. A second argument to a plan invocation selects another output directory. To recompute the summary of a saved run, pass its directory to `python3 summarize.py`. The script accepts plain or gzipped raw CSV files.
