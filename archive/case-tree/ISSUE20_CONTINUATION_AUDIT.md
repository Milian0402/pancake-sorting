# Issue #20: continuation audit for the 15/14 potential

## Status

The arbitrary-n theorem is **not proved**, and no repeatable counterexample to
the potential has been found. This audit reaches a precise remaining geometric
lemma. It does not claim a new pancake-sorting record.

The candidate is

```text
P = 15S + 30B + 2 - H - 3BB - 17T + 5E + 31U,
```

where `E=1` exactly when both stack ends are blocks and `B>=2`, and `U=1`
exactly when `B=0`. A macro of `d` prefix reversals pays when

```text
14d + P(after) <= P(before).
```

## What is proved

### Global accounting

Put

```text
M = S + 2B,
C = 2 - H - 3BB - 17T + 5E + 31U.
```

Then `P=15M+C`, `M<=n`, and `C<=33`. Hence

```text
P <= 15n + 33.
```

A terminal cyclic block has `P=-2`.

The equivalent run-interface form is

```text
P = 17S + 24B - H - 13 top - 13 bottom
    + 5E + 31U - 2SS + 2SB + 3BB.
```

### The opening is bounded and paying

In an all-singleton stack, choose a target neighbour of the top pancake below
position one and reverse the prefix ending immediately before it. This creates
the first block. Losing `U=31` gives a potential drop of at least 31, so the
one-flip opening pays by at least 17.

### Every prefix flip has an exact ledger

For a proper flip `F_k`, let `c` indicate that the old cut pair is a target
adjacency and `j` indicate that the new junction is a target adjacency. All
other adjacencies survive reversal, so

```text
R(after)-R(before) = c-j,
```

where `R=S+B`. The four possibilities are exhaustive:

| `(c,j)` | class | run effect |
|---|---|---|
| `(0,1)` | productive join | `R` decreases by one |
| `(0,0)` | restart or transport | `R` is unchanged |
| `(1,0)` | pure split | `R` increases by one |
| `(1,1)` | exchange | one split and one join |

A full-stack reversal preserves every feature in `P`.

For every flip, writing feature deltas as `after-before`, the exact drop is

```text
P(before)-P(after)
 = 15(S_before-S_after) + 30(B_before-B_after)
   + Delta H + 3 Delta BB + 17 Delta T
   - 5 Delta E - 31 Delta U.
```

The raw drops of productive `SS`, `SB`, and `BB` joins are respectively
`0`, `15`, and `30`. Splits have the opposite raw drops. Exchanges are the
corresponding split-plus-join sums.

### The local no-split formulas are exact

At a run-boundary cut after at least two complete prefix runs, write

```text
A, X, ..., L | C, D, ...
```

for the old run order. The detailed note derives exact formulas for restart and
productive-join correction changes using only these runs, the two stack ends,
and the phase indicators. The independent checker verifies those formulas on
178,020 concrete boundary flips through `n=8`.

Away from the bottom endpoint, the correction-neutral singleton-block joins
are exactly:

1. `A=S, C=B`, with `L=S` and `X=S`;
2. `A=B, C=S`, with `L=B` and an actual following singleton `D`.

There is one additional bottom-end form, `A=B, C=S`, with `C` the bottom
singleton and `L=S`. It is an endpoint case, not an interior recurrent atom.

A correction-neutral singleton-block join drops exactly 15. A
correction-neutral restart drops zero. Therefore a segment consisting only of
these critical moves has exact surplus

```text
critical joins - 14 * critical restarts.
```

## The unguarded charging lemma is false

The literal claim that every setup flip requires fourteen productive joins is
false even after the opening credit has disappeared. Here `U=0` throughout:

```text
(0,3,5,4,2,1,6)
  --F2 restart-->
(3,0,5,4,2,1,6)
  --F4 productive join-->
(4,5,0,3,2,1,6).
```

The restart drops zero. The join has raw drop 15 and correction drop 14, for a
total drop of 29. The two flips cost 28, so the macro pays with surplus one
after one setup and one productive join.

This refutes the unguarded charging statement, not the potential. The
fourteen-for-one rule is valid only inside a correction-neutral guarded chain.

## Equality arithmetic

For a macro define

```text
G = M(before)-M(after),
K = C(before)-C(after),
N = d-G.
```

Its exact surplus is

```text
15G + K - 14d = G + K - 14N.
```

For a correction-neutral zero-slack macro, `K=0`, so

```text
15G = 14d.
```

Consequently

```text
d = 15t,
G = 14t
```

for an integer `t>=1`. The smallest possible correction-neutral equality cell
has fifteen flips and fourteen units of progress.

If such a smallest cell also returns with the same block count, and `p`, `s`,
and `z` count productive, splitting, and run-neutral flips, then

```text
p-s=14,
p+s+z=15.
```

Thus

```text
p=14,
s=0,
z=1.
```

For a `t`-cell equality segment with unchanged block count, the general count
relation is `2s+z=t`. This is a numerical classification only. It does not yet
identify the geometry of the unique neutral flip or the target-label order.

## Smallest unresolved lemma

### Guarded critical-cell dispatch and rigidity

For every reduced, nonterminal stack with `B>0`, prove that either:

1. a paying macro strictly lowers the number of maximal runs; or
2. the stack enters an attachment-aware critical interface whose recurrent
   zero-slack cell has fifteen flips, fourteen productive joins, no pure split,
   and one guarded run-neutral flip, then returns to the same interface with a
   strictly smaller parameter.

In case 2, prove that every equality cell is, up to target dihedral symmetry and
parity conventions, one of Amano's guarded Heydari-Sudborough induction cells,
or give a second explicit parameterized family with the same verified return
interface.

The unresolved content is geometric:

- chain entry;
- preservation of the named attachment interface;
- treatment of the bottom endpoint and one-run-prefix cases;
- exclusion or absorption of exchange equality cases;
- reduction to Amano's four parity families;
- a separately checked exit macro.

If this lemma holds, induction on the number of maximal runs terminates and the
paying inequalities telescope to `15n/14 + O(1)`. Since the lemma is open, that
implication is not a theorem claim.

## Finite audit

The retained checks are evidence only:

- independent local identities and boundary formulas through `n=8`;
- direct unquotiented paying depths through `n=9`;
- a corrected target-dihedral scanner through `n=11`;
- independent flip-by-flip replay of all six zero-slack last-closing `n=11`
  kernel macros.

The direct depth vectors are

```text
cost 14: 1,3,3,6,7,8
cost 10: 1,2,3,3,5,5
```

for `n=4,...,9`. The second vector is the one quoted in issue #20, but it uses
flip cost 10 rather than the candidate's cost 14.

The existing 11/10 frontier code intentionally defines its two-end phase bit as
`B==2`. It must not be reused unchanged here. Issue #20's `E` means `B>=2`,
and `src/issue20_frontier.cpp` implements that separate semantics.

## Reproduction

Fast checks:

```sh
python3 -m pytest -q tests/test_issue20_audit.py
python3 src/issue20_local_audit.py \
  --local-max-n 8 --direct-max-n 9 \
  --out-json /tmp/issue20_local_audit.json \
  --out-md /tmp/issue20_local_audit.md
python3 src/search_issue20_short_charge.py \
  --out /tmp/issue20_short_charge_witness.json
python3 src/verify_issue20_kernel.py \
  --out /tmp/issue20_n11_kernel_replay.tsv \
  --summary /tmp/issue20_n11_kernel_summary.json
```

Strict scanner build and a bounded parity run:

```sh
c++ -std=c++20 -O2 \
  -Wall -Wextra -Wpedantic -Wconversion -Wshadow -Werror \
  src/issue20_frontier.cpp -o issue20_frontier
./issue20_frontier 8 8
```

Full retained `n=11` run:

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

The full mathematical development is in
`notebook/issue20-continuation-theorem.md`.
