# Issue #20: exact flip ledger and the remaining continuation lemma

Status: the local algebra, bounded opening, equality arithmetic, and a
post-opening falsifier for the unguarded charging statement are closed. The
universal `15/14` theorem is **not** proved.

The candidate is

```text
P = 15S + 30B + 2 - H - 3BB - 17T + 5E + 31U,
```

where:

- `S` is the number of singleton maximal cyclic target-adjacency runs;
- `B` is the number of nonsingleton runs;
- `T` is the number of stack ends occupied by blocks;
- `BB` counts adjacent block-block run interfaces;
- `H` counts equal-orientation block pairs with facing signed target gap 3;
- `E=1` when both ends are blocks and `B>=2`;
- `U=1` when `B=0`.

A macro of `d` prefix reversals pays when

```text
14d + P(after) <= P(before).
```

## 1. Global envelope and terminal value

Set

```text
M = S + 2B,
C = 2 - H - 3BB - 17T + 5E + 31U.
```

Then `P=15M+C`. Every nonsingleton run contains at least two pancakes, so

```text
M = S + 2B <= n.
```

Also `C<=33`. If `U=1`, then `B=T=E=H=BB=0`, hence `C=33`. If `U=0`, all
positive terms other than the constant are bounded by the end penalty. In
particular, `E=1` forces `T=2`, so its net contribution is negative. Therefore

```text
P <= 15n + 33.                                      (1)
```

A terminal cyclic block has `S=0`, `B=1`, `T=2`, and all other correction
features zero, hence

```text
P_terminal = 30 + 2 - 34 = -2.                     (2)
```

If universal paying coverage were proved, telescoping would give

```text
14F <= P(initial)-P_terminal <= 15n+35,
```

before the constant-cost conversion of a terminal cyclic block to the identity.

## 2. Run-interface form

Let `SS`, `SB`, and `BB` count adjacent run interfaces by type, and write `top`
and `bottom` for block indicators at the two stack ends. For any run word with
at least two runs,

```text
2B - T     = 2BB + SB,
2S + T - 2 = 2SS + SB.                              (3)
```

Substituting (3) into the original potential gives

```text
P = 17S + 24B - H - 13 top - 13 bottom
    + 5E + 31U - 2SS + 2SB + 3BB.                  (4)
```

The one-run cases are checked directly. Equation (4) is useful because a
prefix reversal preserves all run atoms and interfaces strictly inside the
reversed prefix, up to reversing their order and orientations. Only the top,
the cut, a split run, and a new merged run can change the value.

## 3. Exact classification of every prefix flip

For a proper prefix flip `F_k`, define

```text
c = 1 if (p[k-1],p[k]) is a target adjacency,
j = 1 if (p[0],p[k])   is a target adjacency.
```

All adjacencies internal to the prefix survive reversal. The old cut adjacency
is the only one destroyed, and the new cut adjacency is the only one created.
Consequently, with `R=S+B`,

```text
R(after)-R(before) = c-j.                           (5)
```

This yields four exhaustive classes.

| `(c,j)` | class | effect |
|---|---|---|
| `(0,1)` | productive join | one join, `R` decreases by one |
| `(0,0)` | restart or transport | no split and no join |
| `(1,0)` | pure split | one block splits, `R` increases by one |
| `(1,1)` | exchange | one split and one join |

A full-stack reversal has no cut. It reverses every run and every interface,
so every feature in `P` is preserved.

## 4. Exact potential change for all four classes

Write every feature delta below as `after-before`. From the definition of `P`,

```text
D := P(before)-P(after)
   = 15(S_before-S_after) + 30(B_before-B_after)
     + kappa,                                       (6)

kappa = Delta H + 3 Delta BB + 17 Delta T
        - 5 Delta E - 31 Delta U.                   (7)
```

Equations (6) and (7) are exact for every prefix flip.

### Productive joins

| event | `Delta S` | `Delta B` | raw drop |
|---|---:|---:|---:|
| `S+S -> B` | -2 | +1 | 0 |
| `S+B -> B` | -1 | 0 | 15 |
| `B+B -> B` | 0 | -1 | 30 |

The exact drop is the raw drop plus `kappa`.

### Pure splits

| event | `Delta S` | `Delta B` | raw drop |
|---|---:|---:|---:|
| `B -> S+S` | +2 | -1 | 0 |
| `B -> S+B` | +1 | 0 | -15 |
| `B -> B+B` | 0 | +1 | -30 |

### Restarts and full reversals

A proper restart has raw drop zero, so its drop is exactly `kappa`. A full
reversal has both raw drop and `kappa` equal to zero.

### Exchanges

When the split run and joined top run are distinct, the raw exchange drop is
the sum of one split row and one join row.

| split \ join | `SS -> B` | `SB -> B` | `BB -> B` |
|---|---:|---:|---:|
| `B -> SS` | 0 | 15 | 30 |
| `B -> SB` | -15 | 0 | 15 |
| `B -> BB` | -30 | -15 | 0 |

A self-exchange is still covered exactly by (6), using its net `Delta S` and
`Delta B`. No exchange is treated as a restart without checking those deltas.

## 5. The all-singleton opening

Suppose `U=1`. Let `x` be the top pancake. Neither cyclic target neighbour of
`x` can be directly below it, since the stack has no block. Choose either
neighbour at position `r>=2` and flip the prefix ending immediately before it,
namely `F_r` in zero-based position notation.

The new junction is a target adjacency, so this is an `SS -> B` productive
join. Its raw drop is zero. It changes `U` from one to zero and can only gain
additional end credit, so its total drop is at least 31. One flip costs 14.
Thus the opening always pays by at least 17.

The recurrent obstruction can therefore be studied after `B>0` and `U=0`.

## 6. Exact no-split boundary formulas

Consider a proper flip at a run boundary after at least two complete prefix
runs. Write the old run order as

```text
A, X, ..., L | C, D, ...
```

Here `A` is the old top run, `X` is the second prefix run, `L` is the final
prefix run, `C` is the first suffix run, and `D` is the next suffix run when it
exists. Lower-case letters denote block indicators. Reversing a run is denoted
by a star. Let `h(Y,Z)` be the hard-link indicator for adjacent runs `Y,Z`.

### Restart formula

A restart preserves all run types. Only the old `L|C` interface, the new
`A*|C` interface, and the top end can affect the correction.

Let

```text
epsilon = 1 if the bottom is a block and B>=2, else 0.
```

Then

```text
kappa_restart
 = h(A*,C) - h(L,C)
   + 3c(a-l)
   + (l-a)(17-5 epsilon).                           (8)
```

The first term is `Delta H`, the second is `3 Delta BB`, and the final term is
`17 Delta T - 5 Delta E`.

If `a!=l`, the end term has magnitude at least 12 and cannot be cancelled by
the hard-link and `BB` terms. Hence every correction-neutral restart satisfies

```text
a=l.                                               (9)
```

If both are singletons, the hard terms vanish automatically. If both are
blocks, correction neutrality additionally requires

```text
h(A*,C)=h(L,C).                                     (10)
```

### Productive-join formula

Let `M=A*+C` be the merged block. Put `d=0` when `D` does not exist, and let

```text
r = 1 if C is the bottom singleton, else 0.
```

The exact interface changes are

```text
Delta BB = x(1-a) + d(1-c) - lc,                   (11)

Delta H  = h(X*,M) - h(A,X)
           + h(M,D) - h(C,D)
           - h(L,C),                               (12)

Delta T  = l-a+r.                                  (13)
```

Missing `D` terms in (12) are zero. Therefore

```text
kappa_join
 = Delta H + 3 Delta BB + 17(l-a+r)
   - 5 Delta E - 31 Delta U.                       (14)
```

Equation (14) includes the bottom-end special case explicitly. Omitting `r`
would incorrectly classify joins that absorb the bottom singleton.

The formulas follow by comparing the only changed interfaces. The independent
checker verifies (8) and (14) on every applicable concrete boundary flip
through `n=8`, a total of 178,020 checks.

## 7. Correction-neutral singleton-block joins

After the opening, consider a no-split `S+B -> B` productive join with raw drop
15 and `kappa=0`.

Away from the bottom endpoint, equations (11) to (14) force exactly two forms:

1. `A=S, C=B`, with `L=S` and `X=S`;
2. `A=B, C=S`, with `L=B` and an actual following singleton `D`.

The first form may have any run after `C`. The second requires `D` to exist and
be a singleton. These conditions are exhaustive for the interior boundary
model.

There is one extra bottom-end form:

```text
A=B, C=S, C is bottom, L=S.
```

Here losing the top block and creating the bottom block cancel in `T`. This is
an endpoint case and must be handled by an entry or exit macro rather than
silently counted as the recurrent interior atom.

Define a **critical join** to be one of the correction-neutral singleton-block
joins above. Its exact drop is 15, so it earns one unit over the flip cost.
Define a **critical restart** by (9) and (10). Its exact drop is zero, so it
incurs fourteen units of debt.

A segment containing only `J` critical joins and `R` critical restarts has
exact surplus

```text
J - 14R.                                            (15)
```

Thus, inside this guarded language only,

```text
segment pays if and only if J>=14R.                 (16)
```

## 8. Refutation of the unguarded charging statement

The literal phrase "fourteen productive joins per setup flip" is false because
positive correction changes can pay a setup before fourteen joins have
occurred. The failure is not confined to the `U=31` opening.

At `n=7`, with `U=0` throughout,

```text
(0,3,5,4,2,1,6)
  --F2 restart-->
(3,0,5,4,2,1,6)
  --F4 productive join-->
(4,5,0,3,2,1,6).
```

The restart has drop zero. The join has

```text
raw drop        = 15,
correction drop = 14,
total drop      = 29.
```

The macro costs 28 and pays with surplus one. It contains one setup and one
productive join.

This does not refute the potential. It proves that (16) cannot be applied to
arbitrary productive joins. The interface must be guarded and correction
neutral.

## 9. Macro ledger and equality arithmetic

For any macro of `d` flips define

```text
G = M(before)-M(after),
K = C(before)-C(after),
N = d-G.
```

Since `P=15M+C`, its exact surplus is

```text
P(before)-P(after)-14d
 = 15G + K - 14d
 = G + K - 14N.                                    (17)
```

This identity is global and telescopes. It does not depend on a local move
classification.

For a correction-neutral equality macro, `K=0` and the surplus is zero. Hence

```text
15G=14d.                                            (18)
```

Since `gcd(14,15)=1`,

```text
d=15t,
G=14t                                               (19)
```

for an integer `t>=1`. The smallest possible correction-neutral equality cell
therefore has fifteen flips and fourteen units of `M` progress.

Suppose a `t`-cell equality segment also returns with the same number of blocks.
Let `p`, `s`, and `z` count productive, pure-splitting, and run-neutral flips.
Then

```text
p-s=14t,
p+s+z=15t,
```

so

```text
2s+z=t.                                             (20)
```

For the smallest case `t=1`, necessarily

```text
p=14,
s=0,
z=1.                                              (21)
```

Thus the smallest same-block-count equality cell has fourteen productive
joins, no pure split, and exactly one run-neutral flip. The neutral flip may be
a restart, transport, full reversal, or exchange. Arithmetic alone does not
identify it.

If `a,b,c` count productive `SS`, `SB`, and `BB` joins and `e` is the block
count change of the unique run-neutral flip, a `t=1` same-block-count cell also
satisfies

```text
a+b+c=14,
a-c+e=0,
e in {-2,-1,0,1,2}.                               (22)
```

Equations (19) to (22) classify numerical equality patterns. They do not prove
geometric rigidity.

## 10. Attempted reduction to Amano's guarded family

The arithmetic in (19) matches a 15-flip, 14-progress induction cell. Amano's
published construction for the Heydari-Sudborough family has the required
asymptotic shape and, according to the retained issue evidence, pays under the
bounded opening credit.

What is still missing is the implication in the other direction. Nothing in
(19) to (22) proves that an arbitrary zero-slack cell has:

- Amano's target-label order;
- Amano's cut order;
- one of the four parity interfaces;
- a return map preserving the same named attachments;
- no hidden exchange or endpoint branch.

The six retained `n=11` zero-slack kernels are finite seeds only. Their physical
macros replay exactly, but they do not identify a unique arbitrary-length
family. No reduction to Amano is claimed.

## 11. Smallest unresolved lemma

### Guarded critical-cell dispatch and rigidity lemma

For every reduced, nonterminal stack after the bounded opening phase, prove
that one of the following holds:

1. there is a paying macro whose exit has strictly fewer maximal runs; or
2. there is entry into an attachment-aware guarded interface such that every
   recurrent zero-slack cell:
   - has `d=15`, `G=14`;
   - has fourteen productive joins, no pure split, and one run-neutral flip;
   - treats the bottom endpoint and one-run-prefix cases by explicit bounded
     entry or exit macros;
   - preserves all named attachment and orientation data needed for the next
     cell;
   - returns to the same interface with a strictly smaller integer parameter;
   - is target-dihedrally and parity equivalent to an Amano induction cell, or
     belongs to a second explicit parameterized family with the same verified
     return map.

This lemma contains the remaining chain-entry, continuation, exit, equality
rigidity, and attachment-preservation obligations. It is the smallest current
obstruction within this proof strategy.

## 12. Termination if the lemma closes

Induct on the number of maximal runs, with the guarded cell parameter as a
secondary rank when needed.

- Case 1 pays and lowers the run count.
- Case 2 pays exactly, consumes fourteen units of progress, and returns to the
  same interface with a lower parameter.
- The all-singleton opening occurs at most once.
- Bottom-end and terminal conversions are bounded explicit exits.

The rank is well founded, so termination is separate from potential
accounting. Telescoping then combines with (1) and (2) to give
`15n/14+O(1)`.

Because the dispatch and rigidity lemma is not proved, this is a conditional
argument only.

## 13. Finite validation and reproduction

The finite checks are not used as an arbitrary-n theorem. They serve to
falsify incorrect formulas and replay retained macros.

```sh
python3 -m pytest -q tests/test_issue20_audit.py

python3 src/issue20_local_audit.py \
  --local-max-n 8 --direct-max-n 9 \
  --out-json /tmp/issue20_local_audit.json \
  --out-md /tmp/issue20_local_audit.md

python3 src/search_issue20_short_charge.py \
  --max-n 8 --raw 15 --kappa 14 \
  --out /tmp/issue20_short_charge_witness.json

python3 src/verify_issue20_kernel.py \
  --kernel data/issue20_n11_kernel.tsv \
  --out /tmp/issue20_n11_kernel_replay.tsv \
  --summary /tmp/issue20_n11_kernel_summary.json
```

Strict bounded scanner build:

```sh
c++ -std=c++20 -O2 \
  -Wall -Wextra -Wpedantic -Wconversion -Wshadow -Werror \
  src/issue20_frontier.cpp -o issue20_frontier
./issue20_frontier 8 8
```

Full retained scanner run:

```sh
c++ -std=c++20 -O3 -DNDEBUG -march=native \
  src/issue20_frontier.cpp -o issue20_frontier
./issue20_frontier 11 12 /tmp/issue20_n11_kernel.tsv
cmp data/issue20_n11_kernel.tsv /tmp/issue20_n11_kernel.tsv
python3 src/verify_issue20_kernel.py \
  --kernel /tmp/issue20_n11_kernel.tsv \
  --out /tmp/issue20_n11_kernel_replay.tsv \
  --summary /tmp/issue20_n11_kernel_summary.json
```

OpenMP is optional. Add `-fopenmp` when the compiler and runtime support it.

The direct unquotiented depths for `n=4,...,9` are

```text
cost 14: 1,3,3,6,7,8
cost 10: 1,2,3,3,5,5.
```

The second vector is the one quoted in issue #20. It must not be used as the
cost-14 depth vector.
