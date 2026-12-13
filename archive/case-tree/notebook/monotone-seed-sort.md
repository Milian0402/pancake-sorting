# Sorting from a monotone seed

This is a complete constructive sorting algorithm with an input-dependent
budget. It does not establish a new universal sorting coefficient.

Let the input be a permutation of `0..n-1`, top first. A **monotone seed** is
a contiguous strictly increasing or decreasing block of `M` values. Its
values need not be consecutive: `(0, 2, 4)` is an increasing seed.

An increasing seed yields a sorting word of length at most

```text
2(n-M) + 2.
```

A decreasing seed yields at most `2(n-M) + 3`. The implementation counts
the actual setup allowance, which can be smaller. Only ordinary physical
prefix reversals are used, and the output includes every nonidentity cut.

## Construction and proof

Write `rev(W)` for reversal of a word and `F_k` for reversal of the first
`k` entries. Suppose the seed occupies the half-open interval `[a,b)`.

**Move the seed to an increasing suffix.** For an increasing seed, no setup
is needed if `b=n`; otherwise use `F_b F_n`. In word notation,

```text
A B C -> rev(B) rev(A) C -> rev(C) A B.
```

For a decreasing seed already at the top, `F_n` suffices. Otherwise use
`F_b F_M F_n`, giving the increasing suffix `rev(B)`. Thus setup costs at
most two flips for an increasing seed, or three for a decreasing seed.
Reversing zero or one entry is an identity and costs nothing.

**Grow the sorted suffix.** At each step write the stack as `x R U V`,
where `UV` is the increasing suffix and `U` consists exactly of its values
smaller than `x`. Put `k=1+|R|+|U|`. Then

```text
x R U V -> rev(U) rev(R) x V -> R U x V
             F_k                    F_(k-1)
```

The suffix grows by one and stays increasing. Every other value keeps its
relative order. After exactly `n-M` insertion steps the whole stack is
sorted, using at most two flips per insertion. This proves termination,
physical correctness, and the stated budgets for arbitrary inputs.

Adjacent identical flips cancel because `F_k F_k` is the identity. The
constructor still executes each physical step internally before simplifying
the returned word.

## Use

```sh
python3 src/monotone_seed_sort.py 0 2 4 1 3 5 --seed 0 3
```

This emits JSON with the selected seed, guaranteed budget, and the word
`[3, 5, 4, 3, 2]`, which sorts this input in five flips. For a decreasing
seed, add `--descending`. Without `--seed`, the program chooses the smallest
budget among maximal increasing and decreasing runs in linear time.

The Python entry point is `sort_from_seed(permutation, seed=None)` and
returns an immutable `SortingCertificate`. Explicit seeds use
`MonotoneSeed(start, stop, descending)`. Empty and singleton permutations
need no flips; malformed permutations and seeds are rejected.

The automatic choice minimizes a proved allowance, not the actual number
of flips or unrestricted pancake distance. On the example above it selects
the odd suffix, with allowance six and an actual six-flip word. Choosing
the even prefix has allowance eight but produces five flips after
cancellation. Explicit seed selection preserves that useful distinction.

Construction takes `O(n log n)` time and `O(n)` space, including the returned
word. Seed selection and validation take `O(n)` time and space. After setup,
the unprocessed prefix is `rev(C) A` for an input `A B C` with seed `B`.
Each insertion preserves the order of the remaining prefix, so the next
value is known without replaying the flips. A Fenwick tree tracks which labels
are already in the increasing suffix; their count below the next value gives
the same insertion cut as binary search on a physically reversed stack.

## Two exact families

**Shuffled odd banks.** Let `n=2m`, `m>=3`, and let `sigma` permute
`0..m-1` with `sigma(0)=0` and `sigma(m-1)=m-1`. The stack

```text
(0, 2, ..., 2m-2, 2 sigma(0)+1, ..., 2 sigma(m-1)+1)
```

has distance exactly `n-1`. Select the even prefix as the seed. Setup uses
two flips and the insertion allowance is `2m`. The initial top value after
setup is `n-1`, so its first insertion flip `F_n` cancels the preceding
setup flip `F_n`, saving two. The last pending value is `1`; its insertion
uses `F_2 F_1`, saving another. Hence the word has at most `n-1` flips.

Initially every internal target adjacency is missing. Within each bank,
differences are even, and the junction between banks has difference
`2m-3>=3`. A prefix reversal changes at most one unordered internal
adjacency. Sorting therefore needs at least `n-1` flips, proving equality.

**Sharp seed allowance.** For `r>=1` and `n>=2r+4`, let `C` be the
increasing list omitting `2,4,...,2r`, and let `W` be any ordering of these
omitted values. Then `d(CW)=2r+2`. The seed `C` gives the upper bound.

For the lower bound, append a fixed sentinel `n` below the stack and count
unordered target breakpoints, including the bottom-sentinel junction.
Inside `C` there are `r` gaps; between `C` and `W` there is one; inside
`W` there are `r-1`; and the sentinel contributes one. Total: `2r+1`.
Each flip changes just one counted junction, so it removes at most one
breakpoint. The initial top value is `0`. The only lower endpoint it could
join productively is `1`, at position two; reaching it uses the identity
`F_1`. Thus no nontrivial first flip reduces the count, and at least one
additional flip is required. This proves the matching lower bound.

## Verification and the remaining question

`tests/test_monotone_seed_sort.py`, included in `make verify-fast`, checks:

- Independent replay for all 46,234 permutations of sizes zero through eight.
- Every monotone subblock through size six, including interior and decreasing
  seeds, against a separate setup replay and seed-selection oracle.
- All 873 shuffled odd-bank cases through eight pairs with the explicit
  even seed, achieving the adjacency lower bound.
- Exact unrestricted BFS distances for the sharp family at sizes six
  through eight, plus structured replays through 5,000 values.
- Input validation, CLI JSON, immutability, and the allowance/length distinction.

The identities above prove the all-size results; the tests check their
implementation. No new Lean proof or global case-tree certificate is claimed.

The unresolved preprocessing target is to create a monotone block of size
`M` in `t` flips, uniformly over every input, with

```text
2M - t >= (4/11 + epsilon)n - C
```

for fixed `epsilon>0` and an absolute constant `C`. Combining that target
with this construction would give a coefficient below `18/11`. In
particular, a half-size block in `5n/8 + O(1)` flips would suffice for
`13n/8 + O(1)`. This implementation supplies the finish, not that missing
preprocessing guarantee. Existing global proof-status gates are unchanged.
