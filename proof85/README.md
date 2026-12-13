# An upper bound below $8n/5$ for pancake sorting

Take any permutation of $n$ distinct labels. A flip reverses the first $k$ labels, for $2\le k\le n$. Let $f(n)$ be the largest minimum number of flips over all such permutations. For every $n\ge1$,

$$
\boxed{f(n)\ \le\ \left\lfloor\frac{17327n-5775}{10830}\right\rfloor}.
$$

The leading coefficient is $8/5-1/10830=1.59990766389658\ldots$. The empty stack needs zero flips. The proof covers all permutations and all sizes. Only the *number* of flips is bounded by this expression.

This is the ordinary unsigned problem studied by [Gates and Papadimitriou](https://www.sciencedirect.com/science/article/pii/0012365X79900682) and [Chitturi et al.](https://www.sciencedirect.com/science/article/pii/S0304397508003575). Numbering from zero preserves the problem. An increasing relabeling commutes with every prefix reversal.

- [Proof and counting argument](PROOF.md)
- [Exact definitions, general bound and small diameters in Lean](lean/Direct/Diameter.lean)
- [Constructive theorem with actual prefix lengths](lean/Direct/Bound.lean)
- [The stricter bound using the original 13/8 flip evaluator](Check79.lean)
- [The same bound from any initial order to any specified target](lean/Direct/Between.lean)
- [How the previous 3,218 cases are covered](history/README.md)
- [Choosing between Quick, Array and the search policies](solver/QUICK.md)
- [Timings against Gates–Papadimitriou and Chitturi et al.](benchmarks/classical/results/README.md)
- [Comparisons with the 13/8 and 21/13 solvers](benchmarks/README.md)
- [Certificate formats and review guide](CERTIFICATES.md)

## The integer bound

The solver uses a slightly stronger function $K$ than the displayed linear estimate. Define

$$
t(n)=\left\lfloor\frac{\max(0,n-724)}{2166}\right\rfloor,\qquad
K(n)=\min\left\{B(n),\ \left\lfloor\frac{\max(0,8n-4-t(n))}{5}\right\rfloor\right\}.
$$

The [base bound](lean/Direct/Seeds.lean) $B(n)$ for $n=0,\ldots,12$ is $0,0,1,3,4,5,7,8,9,10,11,13,14$. For $n>12$ use $2n-10$. The [complete algorithm](lean/Direct.lean) chooses the cheaper of placement and the repeated local strategy.

| Pancakes | [13/8](../docs/13-8.md) | [21/13](../proof21/README.md) | $\lfloor 8n/5\rfloor$ | Linear estimate | $K(n)$ |
|---:|---:|---:|---:|---:|---:|
| 12 | 20 | 21 | 19 | 18 | **14** |
| 86 | 140 | 140 | 137 | 137 | **136** |
| 100 | 163 | 163 | 160 | 159 | **159** |
| 1,000 | 1,625 | 1,617 | 1,600 | 1,599 | **1,599** |
| 2,888 | 4,693 | 4,666 | 4,620 | 4,620 | **4,620** |
| 2,889 | 4,695 | 4,668 | 4,622 | 4,621 | **4,621** |
| 10,000 | 16,250 | 16,155 | 16,000 | 15,998 | **15,998** |
| 1,000,000 | 1,625,000 | 1,615,386 | 1,600,000 | 1,599,907 | **1,599,907** |

The earlier columns use $\lfloor(13n+6)/8\rfloor$ and $\lfloor(21n+22)/13\rfloor$. Lean proves the following comparisons.

* $K(n)<\lfloor13n/8\rfloor$ and $K(n)<\lfloor(21n+22)/13\rfloor$ for every positive $n$. Thus the upper bound also improves on the minimum of the two earlier guarantees.
* $K(n)<8n/5$ at every positive size. Against the **rounded-down** value $\lfloor8n/5\rfloor$ the last tie is $n=2888$. The improvement is strict from 2,889 onward.
* $K(n)\le\lfloor(21n-10)/13\rfloor$ for positive $n$, strictly from 59 onward. This is just an arithmetic comparison with the earlier experimental formula.
* $f(n)=K(n)$ for $0\le n\le12$, with matching witnesses. General optimality beyond twelve remains open.

See [Select](lean/Direct/Select.lean), [Compare](lean/Direct/Compare.lean), [Bound](lean/Direct/Bound.lean) and [Diameter](lean/Direct/Diameter.lean). The file [Trust.lean](lean/Trust.lean) inspects the transitive axiom dependencies.

## Use the solver

The commands below start in `proof85/`. The native solver needs Python 3.11 or newer, Make, and a C++17 compiler such as GCC or Clang on Linux or macOS. It has no third-party Python dependencies.

```sh
make native
python3 solver/pancakes.py --mode short --stats 2 0 1 3
python3 compare79.py --stats 0 2 11 6 9 4 7 1 8 3 10 5
```

The first word is `[3,2]`. It sends `[2,0,1,3]` to `[1,0,2,3]`, then to `[0,1,2,3]`. The second stack requires 14 flips. A flip length includes the top element. Invalid input is rejected.

| Command or option | What it does |
|---|---|
| `--mode quick` | Prioritizes time to a checked answer, with `sprint` as fallback |
| `--mode array` | Favors shorter reversals for callers executing the cuts on a flat array |
| `--mode sprint` | Small beam search for short stacks, direct joins and traversal for larger ones |
| `--mode balanced` | Default search with more candidates |
| `--mode short` | Includes the narrower candidates and tries additional directions and widths |
| `--mode scale` | Uses the large-stack engine even on short inputs |
| `--mode book` | Uses the strategy tables without the optional beam search |
| `--mode lean` | Runs the extracted Lean solver and proposal checker |
| `--certify` | Passes candidate words through the Lean selector |
| `compare79.py` | Runs this solver and the repository's 13/8 sorter, then keeps a word no longer than either |

The native path accepts up to 2,000,000 labels. Above 4,096, `sprint`, `balanced` and `short` use the large-stack engine. A missing native library or larger input needs the Lean executable. The theorem quantifies over all natural numbers. The three search modes use exact distances through twelve. Quick guarantees shortest words through nine and can trade extra flips for lower latency on larger inputs.

Use `python3 solver/pancakes.py --mode quick --stats 2 0 1 3` or `pancakes.sort(stack, "quick")`. A successful proposal passes both the same $K(n)$ check and an independent replay. The native `pancake_quick` entry point can return `PANCAKE_MISS`. The Python interface then uses the existing solver. The `quick_fallback` field in the stats reports this path. Add `--certify` to submit the result to the Lean selector. [The faster Lean checker](lean/Direct/FastReplay.lean) provably returns the same answer as the original selector. [The array plan](lean/Direct/SplitStride.lean) has a separate proof for both shifted half-strides above 256 labels. Native C++ code still needs the checks. Read [how Quick joins runs and checks the result](solver/QUICK.md). See [the measured results](benchmarks/classical/results/README.md) and [the historical reconstructions](benchmarks/classical/README.md).

A better bound can coexist with a longer answer on a particular input. If that distinction matters, `compare79.py --certify` checks both answers. The [comparison theorem](lean/Direct/Compare.lean) guarantees that the selector uses no more flips than any supplied valid solution, including an already optimal one. Running two solvers costs extra time.

## Check the result

This directory contains a separate, pinned Lean 4 project with only Lean core and its standard library. The repository's root `lake build` continues to check 13/8. The final theorem, solver and tests are independent of the earlier 21/13 certificate.

| Target in this directory | Scope |
|---|---|
| `make audit` | Independent C++ and Python replay of the finite certificates, history, input digests and recorded benchmark totals |
| `make python-native` | Optional direct Quick calls for lists and tuples on CPython with development headers |
| `make smoke` | Audit, native build, comparison with the current 13/8 sorter, short regression suite |
| `python3 benchmarks/classical/results/verify.py` | Independently recompute timing, flip and movement summaries from the saved measurements |
| `make test` | Larger native suite, including direct traversal, signed endings, exceptional assignments and large stacks |
| `make prepare` | Deterministically expand the checked-in data into Lean source, including the standalone historical replay |
| `make small-lean` | Historical cases and exact small-size upper and lower bounds |
| `make verify-lean` | **Complete kernel proof**, transitive axiom check, extracted executable and its tests |
| `make replay-lean` | All of `verify-lean`, then [fresh kernel replay](../docs/VERIFY.md#kernel-replay) of `Trust` and all its imports |
| `make compare-model` | Full Lean check plus a proof that the 13/8 recursive evaluator agrees with the new left fold on every word |
| `make verify` | Full Lean check, evaluator comparison, independent expanded tree counts, native tests and comparisons through the Lean selector |
| `make sanitize` | Native tests with AddressSanitizer and UndefinedBehaviorSanitizer |
| `make all-distances` | Every permutation through twelve, including every undirected prefix edge |
| `make test-full` | Full verification, all distances, independent breadth-first search through ten and all 3,724 comparisons against the 13/8 solver using the Lean selector |

Install the version named in [lean/lean-toolchain](lean/lean-toolchain) with elan. The full proof is a multi-hour build. Use a 64-bit machine with ample memory and disk space. The Makefile defaults to two Lean threads and builds the three largest certificates in sequence. Repeating the same command reuses completed Lake modules. On a machine with sufficient memory, `make verify-lean LEAN_NUM_THREADS=8` can check up to eight independent chains of opening cases in parallel. The ordinary CI jobs run a subset and are named accordingly.

```sh
elan toolchain install "$(cat lean/lean-toolchain)"
make verify-lean
cd lean
.lake/build/bin/certified 2 0 1 3
printf '2 0 1 3|4 4|3 2\n0 0\n\n' | .lake/build/bin/certified --batch
```

Batch mode reads one stack per line, followed by any number of optional flip lists separated by `|`. It returns one JSON array or `null` per line. The sample returns `[3,2]`, `null` and `[]`. The empty line is the empty stack.

For repeated Python calls, load the Lean tables once. Pass the session to
`sort` to certify each result. The same session also works with `compare79.sort`.
Use one request at a time and keep calls inside the block. Run this from `proof85/`.

```python
from solver import pancakes

with pancakes.lean_session() as session:
    for stack in ([2, 0, 1, 3], [1, 0], []):
        print(pancakes.sort(stack, session=session))
```

## What to trust

The main theorem proves existence of legal prefix lengths, correct final order, and the bound directly from a permutation hypothesis. It uses no imported pancake theorem, custom axiom, `sorry` or `native_decide`. Some finite declarations lift heartbeat and recursion limits. Generated proof terms still pass through Lean's kernel. `Trust.lean` rejects dependencies outside `propext`, `Classical.choice` and `Quot.sound`.

The C++ code, Python code, table search and timings are outside that proof. Nothing about the correctness of a search heuristic, a runtime measurement, or an unverified comparison program is assumed. The package includes the winning witnesses and deterministic proof expansion. Replaying the proof does not require rerunning the exploratory searches.
