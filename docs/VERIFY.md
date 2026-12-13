[Overview](../README.md) · [Proof explained](../PROOF.md) · [Theorem in Lean](../proof85/lean/Direct/Diameter.lean#L76-L96) · [Data](../data/README.md)

# Verify the results

Run `make` at the repository root to list the checks. The [main proof](../proof85) is its own Lean project. Use `make -C proof85 verify-lean` for the bound below 8/5. Both `make verify-lean` and `lake build` at the root check the earlier 13/8 result.

| Goal | Command | Requirements |
|:---|:---|:---|
| Replay the examples and rebuild the numerical tables in memory | `make verify-results` | Python 3.11+ |
| Audit finite certificates and exercise the native solvers | `make -C proof85 smoke` | Python and C++17 |
| Check the full proof below 8/5 | `make -C proof85 verify-lean` | Python and Lean |
| Also replay the compiled proof from an empty environment | `make -C proof85 replay-lean` | Python and Lean |
| Find and check shortest solutions | `make -C exact test` | Python, C++17 and Lean |
| Run the 13/8 and 21/13 checks | `make verify-full verify-21` | Python, C++17 and Lean |

Use Make on Linux or macOS. The main checks use Python's standard library. The Lean projects use Lean core and its standard library. The root and `proof85/lean` both pin **Lean 4.30.0-rc2**. With [elan](https://lean-lang.org/install/) installed, run

```sh
elan toolchain install "$(cat lean-toolchain)"
lean --version
```

## First checks

```sh
make verify-results
make -C proof85 smoke
python3 proof85/solver/pancakes.py --mode quick 2 0 1 3
```

The last command prints `[3, 2]`. The first command checks the examples in the [history](../HISTORY.md), the margins of the 3,292 old words and the [benchmark tables](BENCHMARKS.md), including the size and round comparisons and all three Python entry points. The smoke test independently processes the [certificates](../proof85/CERTIFICATES.md) and exercises the solvers. These are useful ways to inspect the data before running the full proof.

## Complete Lean proof

```sh
make -C proof85 verify-lean
proof85/lean/.lake/build/bin/certified 2 0 1 3
```

Allow several hours for a fresh build. Use a 64-bit machine with ample memory and disk space. The default is two Lean threads. On a larger machine, `make -C proof85 verify-lean LEAN_NUM_THREADS=5` can check independent branches concurrently. Repeating the command reuses completed Lake modules.

The [build](../proof85/Makefile) generates Lean modules from the bundled data, checks the finite branches and their interpretation on physical stacks, then builds the solver and runs its tests. The generators supply candidate data. Lean checks the resulting mathematical statements. A generated module such as `Direct.History` appears after `make -C proof85 prepare`.

| Question | Lean source |
|:---|:---|
| What counts as a legal solution? | [Within and Sufficient](../proof85/lean/Direct/Diameter.lean#L13-L20) |
| Does the proof give actual prefix lengths? | [pancake_sorting_17327_10830](../proof85/lean/Direct/Bound.lean#L51) |
| Is the worst minimum attained? | [worst_case](../proof85/lean/Direct/Diameter.lean#L52) |
| Does the bound hold between arbitrary orders? | [Between](../proof85/lean/Direct/Between.lean) |
| What if a faster solver supplies a candidate? | [Selector](../proof85/lean/Direct/Compare.lean) · [Equivalent replay](../proof85/lean/Direct/FastReplay.lean) |

The final [axiom audit](../proof85/lean/Trust.lean) rejects dependencies outside `propext`, `Classical.choice` and `Quot.sound`. It checks the transitive dependencies of 25 statements. To compare a new report with the saved [axiom table](../data/axioms.csv), run the following after a successful build.

```sh
mkdir -p .build
(cd proof85/lean && lake env lean Trust.lean) > .build/trust.log
python3 scripts/check_history.py --trust-log .build/trust.log
```

The theorem covers every permutation size. The native C++ implementation has a two-million-label limit and uses runtime validation. For a native proposal checked by the Lean selector, run `python3 proof85/solver/pancakes.py --mode quick --certify 2 0 1 3`. See the [solver guide](../proof85/README.md#use-the-solver) for fallbacks, external proposals and other modes.

## Kernel replay

The [public verification runs](https://github.com/Milian0402/pancake-sorting/actions/workflows/full-lean.yml) show the exact commit checked. Open a run to see the certificate builds, the 25 axiom reports, the executable tests and the replay jobs. The [workflow](../.github/workflows/full-lean.yml) runs on demand. Ordinary push checks cover a smaller part of this proof.

To reproduce the whole replay in **one empty environment**, run this at the repository root.

```sh
make -C proof85 replay-lean
```

This runs `verify-lean` first. The last step, `lake env leanchecker -v --fresh Trust` in `proof85/lean`, loads the compiled declarations and checks them again with Lean's kernel. It includes the [diameter theorem](../proof85/lean/Direct/Diameter.lean#L76-L96), arbitrary target orders, the checked solvers and the historical results. Allow many hours for this step even with a completed build. The [checker](https://github.com/leanprover/lean4/blob/v4.30.0-rc2/src/LeanChecker.lean) uses the same Lean kernel as the build.

GitHub limits the duration of a single hosted job, so the public run divides the work.

1. Start with a clean checkout and check the SHA-256 of the pinned Linux toolchain. Regenerate the Lean sources and check their [fingerprint](../proof85/tools/generated.sha256). Build the shared modules and 13 independent certificate chains.
2. Assemble the proof using only [build products from this run](../proof85/tools/lean-ci.sh). Check their SHA-256 hashes before and after the full build, run the tests and compare the axiom audit with [the published table](../data/axioms.csv).
3. Run `leanchecker --fresh` on each chain and on `Direct.Small`, `Direct.History` and `Direct.Barriers`. These 16 runs cover 1,274 distinct proof modules. The [remaining check](../proof85/tools/Replay.lean) reads the actual import graph and calls Lean's `replayFromImports` for the other 23 proof modules, including the final theorem, and both executables. The run requires all jobs to pass.

## Exact solutions and independent searches

- `lean --run exact/ExactPancake.lean 5 9 8 2 11 3 12 4 10 1 0 7 6` returns the [11-flip solution](EXACT.md). This standalone example does not need the large proof build.
- `make -C exact verify` checks the [hard examples](../exact/README.md#particular-hard-stacks) and connects the exact distance to the general bound. Run it after the main proof. Some witness checks are expensive.
- `make -C proof85 verify` expands the independent case counts and checks agreement with the earlier flip evaluator. `make -C proof85 test-full` additionally audits all 522,956,314 permutations through twelve, performs a separate breadth-first search through ten and compares 3,724 solutions using Lean.
- `make verify-pairs` enumerates every matching of the six sizes in [pairs.csv](../data/pairs.csv) with one worker and again with four. It compares all histograms and up to three examples at maximum distance from each run. `make verify-patterns` independently rules out shorter solutions for [13 repeated patterns](../data/README.md#repeated-patterns). These checks use a C11 compiler with pthreads and a C++17 compiler, respectively.

## Earlier proofs and experiments

The complete [13/8 proof](13-8.md) covers $n\ge2$ and uses kernel checks. The [21/13 proof](../proof21/README.md#formal-proof-and-trust) relies on `native_decide` for one finite certificate, adding the compiler and native evaluator to its assumptions. The final result below 8/5 is independent of that assumption.

```sh
make verify-full
make verify-21
make verify-experiments
python3 proof85/history/extract.py .
make verify-archive-lean
```

The [earlier notebooks](../archive/README.md) are historical records. The August–November regression suite uses the [external case file](../archive/case-tree/PUBLISHED_18_11.md#setup). Once it is installed, run `make -C archive/case-tree verify` with pytest available. See the [variant notes](../archive/variants/README.md) for experiments from different revisions.

## Benchmarks and continuous checks

Run `python3 proof85/benchmarks/classical/results/verify.py` to audit the saved measurements offline. This check, the current solver, and the Lean proofs have no dependency on the 2009 case file.

To replay the 2009 leaf macros or build fresh comparisons, run these commands from the repository root.

```sh
make fetch-2009
make verify-2009
```

The first command downloads the [archived research input](../archive/case-tree/PUBLISHED_18_11.md#setup) if missing. A saved copy also works. The second runs offline. The earlier solver and Lean selector are included. For fresh timings follow the [benchmark protocol](../proof85/benchmarks/classical/README.md#reproduce). Timings depend on the machine and measurement protocol.

The [automatic workflows](../.github/workflows) check the data, earlier proofs, exact solver, a subset of the main Lean project and native regressions. On pushes and pull requests the comparison checks use recorded measurements and test the importer offline. Manually running [Check the prefix reversal certificates](../.github/workflows/prefix-bound.yml) also downloads the external input, verifies the leaves and runs the classical comparison checks. CI checks all the matching histograms and rules out shorter solutions for the repeated patterns through size 30. Run `make verify-patterns` locally for the larger patterns. The [full Lean workflow](#kernel-replay) runs separately and uses only the bundled proof data.
