# Pancake sorting

## Burnt pancakes

Each flip reverses a prefix and turns every pancake in it over. The [worst case](burnt/BURNT.md) takes $(3/2+o(1))n$ flips. The [mean for a uniform signed stack](burnt/MEAN.md) is $n+(1+o(1))n/\log_2 n$.

[Read both proofs (PDF)](burnt/proofs.pdf) · [Verify in Lean 4](burnt/README.md#verify) · [Full Lean verification](https://github.com/Milian0402/pancake-sorting/actions/workflows/burnt-lean.yml)

## Ordinary pancakes in fewer than 1.6n flips

**Every stack of 100 distinct pancakes can be sorted in at most 159 flips.** For 1,000 pancakes, 1,599 flips suffice. Both guarantees follow from a bound proved in Lean 4 for every positive stack size.

[Illustrated summary (PDF)](docs/pancake-sorting.pdf) · [Proof explained](PROOF.md) · [Lean theorem](proof85/lean/Direct/Diameter.lean#L76-L96) · [Full Lean verification](https://github.com/Milian0402/pancake-sorting/actions/workflows/full-lean.yml) · [Research history](HISTORY.md) · [Benchmarks](docs/BENCHMARKS.md)

A flip reverses the top part of the stack. Number the pancakes from 0, the smallest, and read each stack from top to bottom. Here two flips put all four in order.

![Flip the first three pancakes of 2, 0, 1, 3 to get 1, 0, 2, 3. Flip the first two to finish at 0, 1, 2, 3.](docs/prefix-flips.svg)

## How many flips are enough?

For each starting order, count the fewest flips needed to sort it. The largest of those counts is the **pancake number** $f(n)$. For every $n\ge1$,

$$
f(n) \le \left\lfloor \frac{17327n - 5775}{10830} \right\rfloor < 1.6n.
$$

| Worst-case upper bound | Leading coefficient | Decimal |
|:---|---:|---:|
| [Gates and Papadimitriou, 1979](https://doi.org/10.1016/0012-365X%2879%2990068-2) | 5/3 | 1.666667 |
| [Chitturi et al., 2009](https://doi.org/10.1016/j.tcs.2008.04.045) | 18/11 | 1.636364 |
| [Charging for runs](docs/13-8.md) | 13/8 | 1.625000 |
| [Simulating moves before choosing](proof21/README.md) | 21/13 | 1.615385 |
| **[Repeated local savings](PROOF.md)** | **17327/10830** | **1.599908** |

The difference between 1.6 and the final coefficient is exactly $1/10830$. A saving at the start would only change the constant term. The key was to prove that a saving **can be repeated** as the stack grows.

The proof also covers [any starting order and any target order](proof85/lean/Direct/Between.lean). A [stronger integer bound](PROOF.md#the-integer-bound) is exact through size 12.

How much further can the bound fall? [Peczarski (2026)](https://doi.org/10.1016/j.ipl.2025.106597) proved that $f(n)\ge\lfloor(15n+9)/14\rfloor$ for every $n\ge6$. At 100 pancakes that puts the worst case between **107 and 159 flips**. The optimal coefficient for general $n$ remains open.

## Try it

With Python 3.11+, Make and a C++17 compiler on Linux or macOS, run the four-pancake example from the repository root.

```sh
make -C proof85 native
python3 proof85/solver/pancakes.py --mode quick 2 0 1 3
```

The answer `[3, 2]` gives the two flip lengths. For a shortest solution, try the [11-flip example](docs/EXACT.md). For the complete Lean proof, run `make -C proof85 verify-lean` with the [pinned toolchain](docs/VERIFY.md). A fresh build takes several hours. To also recheck the compiled proof in an empty Lean environment, see [Kernel replay](docs/VERIFY.md#kernel-replay).

[Solver options](proof85/README.md#use-the-solver) · [Verification guide](docs/VERIFY.md) · [Certificates](proof85/CERTIFICATES.md) · [Data and calculations](data/README.md)

## August to December 2026

The search began by replaying 15,915 transitions from the 2009 case analysis. It went through a failed shortcut, a way to exploit an ordered segment, and experiments on deliberately difficult stacks. In December, changing the cost of a group by one point resolved [3,218 outstanding cases](HISTORY.md#the-3218-cases). Proving coverage for arbitrary stacks took a separate argument.

[Read the short history](HISTORY.md) · [Explore the earlier attempts](archive/README.md)

## How fast is the solver?

On 130,285 shuffled inputs, **Quick** had the lowest paired median time to find and check a solution at all 31 sizes tested against reconstructions of the 1979 and 2009 methods. At size 1,000, the median times were **63.0 µs**, **68.9 µs** and **88.6 µs**, respectively, with Apple Clang 21.

These are [measurements on one computer](docs/BENCHMARKS.md). [Across the 23 tested sizes from 16 upward](docs/BENCHMARKS.md#how-much-do-the-smallest-stacks-matter), the median paired ratios with Apple Clang correspond to 10.6% less time than the 1979 reconstruction and 29.6% less than the 2009 reconstruction. Already sorted inputs sometimes favored the older methods. Finding a solution faster can also mean [executing more flips](docs/BENCHMARKS.md#applying-the-flips).

The proof, solver and [recorded measurements](proof85/benchmarks/classical/results/README.md) work without the 2009 case file. To replay that file or rerun the classical comparison, follow the [one-time setup](archive/case-tree/PUBLISHED_18_11.md#setup).

## Citation and license

If you use the proofs, code or measurements, please cite [Pancake sorting in fewer than 1.6n flips](CITATION.cff) and include the commit you used.

The original code, proofs, documentation and data are licensed under the [Apache License 2.0](LICENSE). The [2009 case file](archive/case-tree/PUBLISHED_18_11.md) is a separate third-party input. See [NOTICE](NOTICE) for attribution.
