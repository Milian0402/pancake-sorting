# Issue #20: the exact fastest equality mechanism

## Status

The fastest possible asymptotic coefficient is `15/14`, because the
Heydari-Sudborough family supplies the matching lower-bound coefficient. This
note does **not** prove that coefficient for arbitrary stacks. It proves the
exact parameterized equality mechanism inside Amano's sorting construction and
replaces the previous vague continuation target by a smaller guarded LIFO
obligation.

For the candidate

```text
P = 15S + 30B + 2 - H - 3BB - 17T + 5E + 31U,
```

put

```text
M = S + 2B,
C = 2 - H - 3BB - 17T + 5E + 31U,
```

so `P = 15M + C`. A segment of `d` flips has exact surplus

```text
15 * (M_before - M_after)
+ (C_before - C_after)
- 14d.                                               (1)
```

PR #21 showed arithmetically that a correction-neutral equality segment must
have 15 flips and 14 units of `M` progress. The result below identifies the
physical mechanism that realizes those numbers.

## Amano's word

Use the seven-pancake blocks

```text
xi_k = (1_k, 7_k, 5_k, 3_k, 6_k, 4_k, 2_k),
where x_k = x + 7k.
```

For an even number `m >= 4` of such blocks, let

```text
phi_m = xi_0 xi_1 ... xi_(m-1).
```

Amano's physical sorting word has two phases. The first phase repeatedly uses

```text
S0   = 6,2,4,3,2
S1_k = 4_k,6_k,5_k,4_k,3_k,7_k,5_k
S2   = 3,5,4,3,2,6
```

and the second phase performs a parity-dependent fixed prefix, a descending
sequence of two-flip block discharges, and a fixed suffix. The independent
compiler in `src/verify_issue20_amano_cells.py` implements the published word
without importing any issue #20 scanner code.

## Exact parameterized decomposition

### Theorem

For every even `m >= 4`, Amano's word on `phi_m` decomposes into:

1. one fixed boundary package with ledger

   ```text
   flips = 32,
   M-progress = 26,
   C-drop = 65,
   surplus = 7;
   ```

2. exactly `m/2 - 2` recurrent tickets, each with ledger

   ```text
   flips = 15,
   M-progress = 14,
   C-drop = 0,
   surplus = 0.
   ```

Consequently the full word has

```text
flips       = 32 + 15(m/2 - 2) = 15m/2 + 2,
M-progress  = 26 + 14(m/2 - 2) = 7m - 2,
C-drop      = 65,
surplus     = 7.                                      (2)
```

Since `n=7m`, this is exactly Amano's `(15/14)n + 2` construction, with seven
units of potential surplus.

### Proof of one recurrent ticket

A ticket has a 13-flip build in phase one and a two-flip discharge in phase
two. These two pieces are physically disjoint and need not be consecutive.

For every even build layer `k` with `4 <= k <= m-2`, the guarded entry feature
vector is

```text
S  = 7(m-k) + 6,
B  = k + 1,
H  = 0,
T  = 1,
E  = U = 0,
SS = 7(m-k) + 5,
SB = 1,
BB = k.
```

Applying `S1_k,S2` gives the next guarded entry, at layer `k+2`:

```text
Delta S  = -14,
Delta B  = +2,
Delta H  = 0,
Delta T  = Delta E = Delta U = 0,
Delta BB = +2.
```

Therefore the build has

```text
M-progress = 14 - 2*2 = 10,
C-drop     = 3*2 = 6,
P-drop     = 15*10 + 6 = 156,
flip cost  = 14*13 = 182,
surplus    = -26.                                    (3)
```

After the parity-dependent second-phase prefix, a discharge indexed by odd
`i` enters with

```text
S = 0,
B = i + 2,
H = 0,
T = 2,
E = 1,
U = 0,
BB = i + 1.
```

Its two prefix reversals are both productive block-block joins. They give

```text
Delta S  = 0,
Delta B  = -2,
Delta BB = -2,
all other correction features unchanged.
```

Thus the discharge has

```text
M-progress = 4,
C-drop     = -6,
P-drop     = 15*4 - 6 = 54,
flip cost  = 28,
surplus    = +26.                                    (4)
```

Adding (3) and (4) gives exactly

```text
flips = 15, M-progress = 14, C-drop = 0, surplus = 0.
```

This is the missing physical realization of the arithmetic equality cell from
PR #21.

## The tickets are LIFO

Build layers occur in increasing order

```text
4, 6, 8, ..., m-2.
```

Second-phase discharges occur in decreasing odd order

```text
m-3, m-5, ..., 3.
```

The exact pairing is

```text
build k  <->  discharge m+1-k.                       (5)
```

Hence the newest build is discharged first. Amano's equality mechanism is not
a bag of independent future credits. It is a nested continuation stack with a
canonical last-in-first-out custody order.

For example, at `m=12` the builds `4,6,8,10` are discharged at `9,7,5,3`.
This order matters because the two-flip surplus is not immediately available
at the corresponding build exit.

## Boundary package

The nonrecurrent pieces are constant in number and have the following exact
ledger.

| piece | flips | M-progress | C-drop | surplus |
|---|---:|---:|---:|---:|
| `S0` | 5 | 3 | 51 | 26 |
| exceptional build `k=2` | 13 | 9 | 9 | -38 |
| second-phase prefix, `m mod 4 = 2` | 12 | 10 | 6 | -12 |
| second-phase suffix, `m mod 4 = 2` | 2 | 4 | -1 | 31 |
| second-phase prefix, `m mod 4 = 0` | 11 | 10 | 6 | 2 |
| second-phase suffix, `m mod 4 = 0` | 3 | 4 | -1 | 17 |

For either parity the selected four pieces sum to `(32,26,65,7)`. Thus every
quantity not assigned to a recurrent ticket is genuinely bounded.

## Why the earlier immediate-macro formulation was too strong

The build itself does not pay. It has deficit 26. Its repayment appears only
in the later all-block phase. Exhaustive two-flip continuation search from the
actual guarded build exits at `m=12`, for layers `4,6,8,10`, finds no immediate
segment with the required `(M-progress,C-drop)=(4,-6)` ledger.

Therefore a theorem requiring every critical state to expose a contiguous
paying 15-flip macro is stronger than Amano's own equality construction and is
not the correct continuation abstraction.

The 13-flip word also fails without its guarded entry interface. The fixed
counterexample retained by the verifier has

```text
flips = 13,
M-progress = 9,
C-drop = 6,
surplus = -41,
```

rather than the guarded `(-26)` ledger. Merely seeing the three trailing
`xi` blocks is insufficient. The prefix interface and its endpoint relations
must be part of the certificate.

## Smallest unresolved universal lemma

### Guarded LIFO ticket-stack theorem

For every reduced nonterminal stack after the bounded opening, prove that one
of the following holds:

1. an immediately paying macro strictly lowers the number of maximal runs; or
2. the stack enters a guarded ticket interface in which:
   - a 13-flip push has the exact build ledger `(d,G,K)=(13,10,6)`;
   - every pushed ticket owns the endpoint relations needed by its future
     discharge;
   - pushes preserve all older tickets;
   - tickets are popped in LIFO order by two productive block-block joins with
     ledger `(d,G,K)=(2,4,-6)`;
   - an unmatched prefix and suffix contain only `O(1)` flips and credit;
   - each push or pop lowers a well-founded geometric rank;
   - every zero-slack infinite family is target-dihedrally equivalent to the
     Amano interface above, or to another explicitly verified ticket family.

This statement is sufficient: summing every push with its unique pop gives a
zero-slack 15-flip, 14-progress cell, while the unmatched boundary contributes
only a constant. It is also necessary for this route in the sense that the
Amano family itself accumulates linearly many 26-unit debts before discharging
them.

The remaining unknown is now **dispatch and preservation**, not the equality
arithmetic and not the hard-family construction.

## Reproduction

```sh
python3 src/verify_issue20_amano_cells.py \
  --max-blocks 64 \
  --json-out data/issue20_amano_cells.json \
  --tsv-out data/issue20_amano_cells.tsv

python3 src/verify_issue20_amano_cells.py \
  --max-blocks 12 --check-no-immediate-discharge \
  --json-out /tmp/issue20-amano-immediate.json \
  --tsv-out /tmp/issue20-amano-immediate.tsv

python3 -m pytest -q \
  tests/test_issue20_audit.py \
  tests/test_issue20_amano_cells.py
```

The first command replays every even family size through 448 pancakes by
default in this note's retained run. Larger values use the same parameterized
word. The second command is a bounded falsifier for the immediate-discharge
shortcut, not an arbitrary-size theorem.

No new general upper bound is claimed until the guarded LIFO ticket-stack
theorem closes for every arbitrary stack.
