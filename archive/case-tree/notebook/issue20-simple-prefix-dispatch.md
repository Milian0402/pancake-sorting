# Issue #20: paying dispatch from simple top intervals

## Theorem

Let an all-block stack have `B` maximal cyclic target runs. Suppose its first
`k` runs, with `6<=k<B`, have label union equal to one proper cyclic target
interval. Relabel those runs in target order and read their orientations as a
signed permutation `tau` of size `k`.

If the breakpoint graph of `tau` is simple, then a prefix-reversal macro acts
only on those first `k` atoms, consolidates them to one maximal run, leaves the
suffix atoms unchanged, and pays under the original issue-#20 potential.

The theorem is arbitrary-size and independent of the positive lengths of the
selected runs. It pays under the original `P_15`; a caller using `Phi_max` must
also preserve or discharge any packed tickets.

## Proof

Labarre and Cibulka's exact formula for simple signed permutations gives

```text
psrd(tau) <= ceil(3k/2).                              (1)
```

Every signed prefix reversal in their word lifts to a physical pancake prefix
ending at an initial-atom boundary inside the selected top interval. Initial
atoms remain contiguous. Temporary joins between them may later be split, which
is legal. The suffix below the selected interval is never moved.

At the end, the `k` selected runs form one target run. It may additionally
merge with the first suffix run, so

```text
Delta B <= -(k-1).                                   (2)
```

For an all-block state with at least two runs,

```text
P = 27B - 24 - H.                                    (3)
```

Only `k` old interfaces can contribute to a decrease in `H`:

- the `k-1` interfaces internal to the selected prefix;
- the one interface between the selected prefix and the untouched suffix.

Every suffix-suffix interface is unchanged, while the new selected-suffix
interface can only increase the final `H`. Therefore

```text
H_before - H_after <= k.                             (4)
```

If at least two runs remain, equations `(2)` to `(4)` give the potential drop

```text
P_before-P_after
 >= 27(k-1) + H_after-H_before
 >= 27(k-1)-k
 = 26k-27.                                           (5)
```

The only other case is `B=k+1` and a boundary merge leaves one terminal cyclic
run. Then `H_before<=k` and the exact terminal value `P=-2` give drop at least
`26k+5`, which is stronger than `(5)`.

If `k=2m` is even, the cost bound from `(1)` is

```text
14 ceil(3k/2) = 21k,
```

and `26k-27 >= 21k` for every even `k>=6`.

If `k=2m+1` is odd, the cost is

```text
14 ceil(3k/2) = 21k+7,
```

and `26k-27 >= 21k+7` for every odd `k>=7`.

Thus every `k>=6` allowed by parity pays. The suffix remains unchanged and the
number of maximal runs falls by at least `k-1`, so repeated applications
terminate.

## Consequence

The unresolved all-block obstruction can be required to satisfy both:

1. its full signed contraction is non-simple;
2. no top prefix of six or more runs whose labels form a proper target interval
   has a simple induced signed permutation.

This is strictly smaller than the unrestricted non-simple class. It also gives
a sound replacement for the false spectator-independent extraction proposal:
the selected interval must be physically at the top, rather than scattered
through opaque spectators.

## Reference

Anthony Labarre and Josef Cibulka, *Polynomial-time sortable stacks of burnt
pancakes*, Theoretical Computer Science 412 (2011), 695-702, Theorem 3, DOI
`10.1016/j.tcs.2010.11.004`.
