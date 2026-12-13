# Issue #20: breakpoint-graph closure of the simple all-block phase

## Status

This note proves an arbitrary-size part of the original `15/14` candidate and removes an incorrect extraction target from the version map.

The new theorem is under the original issue-#20 potential `P_15`:

> If an all-block stack contracts to a simple signed permutation, then it has a complete issue-#20-paying prefix-reversal sorting sequence.

The only finite cases are contractions with at most five runs. Every larger case follows symbolically from the exact Labarre-Cibulka distance formula for simple burnt permutations.

This does **not** settle non-simple contractions or mixed stacks. It narrows the all-block obstruction from all signed permutations to those whose breakpoint graph contains a cycle of length at least three.

It also does not discharge the `-176Q` debt in the separate `Phi_max`
candidate. Applying it to a ticketed state still requires a `Q=0` guard or an
explicit packing-preserving discharge argument.

## 1. Contract an all-block stack

Let the current stack have `B` maximal cyclic target-adjacency runs, all of length at least two. In cyclic target order, label these intervals

```text
A_1, A_2, ..., A_B.
```

Record a positive sign when a run is read in forward target order from top to bottom and a negative sign otherwise. Reading the runs in stack order gives a signed permutation

```text
sigma in S_B^+-.
```

Each `A_i` remains a contiguous oriented atom under every physical prefix reversal whose cut lies between two atoms. A signed prefix reversal of the first `k` atoms is therefore implemented by reversing the pancake prefix ending at the bottom of the `k`th atom in the current atom order. It reverses the atom order and every atom orientation exactly as required.

The lifted word never cuts inside an initial atom. It may cut a target adjacency created earlier between two different atoms, thereby splitting a temporary larger maximal run. That is legal in ordinary pancake sorting and is fully included in the potential change of the complete macro. The proof below charges the whole sorting word, not each intermediate signed reversal separately.

Consequently every signed-prefix sorting word for `sigma` lifts flip-for-flip to the original stack. Sorting `sigma` to the signed identity is sufficient to make the physical stack one cyclic target run.

## 2. Breakpoint graph

For a signed permutation `sigma` of size `B`, replace `+i` by

```text
(2i-1, 2i)
```

and `-i` by

```text
(2i, 2i-1),
```

then add sentinels `0` and `2B+1`. Its breakpoint graph has the standard black and grey perfect matchings. Alternating-cycle length means the number of black edges in the cycle.

Labarre and Cibulka call `sigma` **simple** when every breakpoint-graph cycle has length one or two. Their Theorem 3 gives the exact prefix signed reversal distance

```text
psrd(sigma) = B+1+c-2c1+t-delta,
```

where

- `c` is the number of alternating cycles;
- `c1` is the number of one-cycles;
- `t=1` exactly when the first atom is not `+1` and the leftmost breakpoint
  component is nonoriented, and is zero otherwise;
- `delta=0` when the first signed atom is `+1`, and `delta=2` otherwise;
- `t=0` when the first atom is `+1`.

Reference: Anthony Labarre and Josef Cibulka, *Polynomial-time sortable stacks of burnt pancakes*, Theoretical Computer Science 412 (2011), 695-702, Theorem 3, DOI `10.1016/j.tcs.2010.11.004`.

The retained verifier reconstructs the paper's breakpoint graph and compares
the weakened formula with exact identity distances on all simple signed
permutations through six atoms. The finite cyclic-terminal base is checked by a
separate exact prefix-signed BFS. These checks catch graph, sign, sentinel, and
target-convention mismatches before the symbolic bound is used.

## 3. A closed distance bound for every simple contraction

Since a simple breakpoint graph has only one- and two-cycles,

```text
B+1 = c1 + 2c2,
c   = c1 + c2 = (B+1+c1)/2.                         (1)
```

There are two cases.

### The first atom is `+1`

The black edge incident to the left sentinel is then already a trivial cycle, so `c1>=1`. The exact formula and `(1)` give

```text
psrd(sigma)
 = 3(B+1)/2 - 3c1/2
 <= 3B/2.                                             (2)
```

### The first atom is not `+1`

Here `t<=1` and `delta=2`, hence

```text
psrd(sigma)
 <= 3(B+1)/2 - 3c1/2 - 1
 <= (3B+1)/2.                                        (3)
```

Because the distance is integral, `(2)` and `(3)` imply the uniform bound

```text
psrd(sigma) <= ceil(3B/2).                           (4)
```

This is an arbitrary-size theorem, not a finite extrapolation.

## 4. The issue-#20 potential pays the entire word

For an all-block state with `B>=2`,

```text
S=0,
BB=B-1,
T=2,
E=1,
U=0,
```

and therefore

```text
P = 27B - 24 - H.                                    (5)
```

A terminal cyclic run has `P=-2`, so the available drop is

```text
P(start)-P(terminal) = 27B - 22 - H.                 (6)
```

Always `H<=B-1`. Thus

```text
P(start)-P(terminal) >= 26B-21.                      (7)
```

For even `B=2m>=6`,

```text
14 ceil(3B/2) = 42m <= 52m-21 = 26B-21.              (8)
```

For odd `B=2m+1>=7`,

```text
14 ceil(3B/2) = 42m+28 <= 52m+5 = 26B-21.            (9)
```

Equations `(4)` and `(6)` to `(9)` prove that the complete lifted Labarre-Cibulka word pays under the original issue-#20 potential for every simple contraction with `B>=6`.

For `B=2,3,4,5`, complete signed-prefix search gives maximum cyclic terminal distances

```text
1, 3, 5, 7.
```

Even under the worst possible hard-link count `H=B-1`, the corresponding issue-#20 budgets are

```text
2, 4, 5, 7.
```

Thus the finite base is valid for arbitrary positive atom lengths, not merely for the retained domino realization. The exact scanner additionally filters to contracted states and checks all signed states in these four sizes.

### Simple-contraction theorem

Every all-block stack whose signed contraction is simple reaches one cyclic run by a complete issue-#20-paying prefix-reversal word, for arbitrary run lengths and arbitrary `B`.

## 5. Why the proposed `2k-3` interior extraction is false

The prior version map proposed consolidating `k=5,6,7` target-consecutive dominoes in `2k-3` flips, independently of spectators. That target mistakenly inherits the two-flip saving available when the selected atoms form the entire target cycle.

Inside a larger stack, a selected target interval is **linear**. Its two ends are not target-adjacent to each other. Model the remaining stack by one opaque spectator atom. An exact signed-prefix BFS gives:

| selected interval | complete states | exact worst distance | proposed target |
|---:|---:|---:|---:|
| 5 atoms | 46,080 | 9 | 7 |
| 6 atoms | 645,120 | 11 | 9 |
| 7 atoms | 10,321,920 | 13 | 11 |

The extremal witnesses are

```text
(+1,-2,-3,-4,-5, W),
(+1,-2,-3,-4,-5,-6, W),
(-1,-2,-3,-4,-5,-6,-7, W),
```

where `W` is the opaque spectator. The retained words of lengths `9,11,13` show achievability, while complete reverse BFS proves that no shorter word exists.

Therefore none of the literal spectator-independent extraction claims

```text
5 -> 1 in 7,
6 -> 1 in 9,
7 -> 1 in 11
```

can be used as the arbitrary-size all-block lemma.

This does not refute macros that merge spectator material as well, cut inside a non-owned spectator, exploit an external anchor, or operate on a larger breakpoint component. It proves that the earlier isolated-chain reduction was too strong.

## 6. Exact remaining all-block lemma

The ticket-free all-block phase now has a clean structural split.

1. **Simple breakpoint graph:** completely proved above under `P_15`.
2. **Non-simple breakpoint graph:** at least one alternating cycle has length at least three.

The smallest remaining all-block statement is therefore:

> From every contracted non-simple signed permutation, exhibit a prefix signed macro whose issue-#20 drop pays its physical flips and which either lowers the number of maximal runs or decreases a separately checked long-cycle rank.

The relevant operations are no longer isolated consecutive-domino extraction. They are breakpoint-cycle splitting, component orientation, and any resulting multi-adjacency prefix macro.

## 7. Reproduction

```sh
python3 src/verify_issue20_breakpoint_simple.py \
  --json-out data/issue20_breakpoint_simple.json

c++ -std=c++20 -O3 \
  -Wall -Wextra -Wpedantic -Wconversion -Wshadow -Werror \
  src/issue20_linear_extraction.cpp \
  -o issue20_linear_extraction

./issue20_linear_extraction 5
./issue20_linear_extraction 6
./issue20_linear_extraction 7
```
