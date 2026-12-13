# Amano's 15/14 mechanism as a guarded FIFO escrow pipeline

## 1. Purpose

The issue #20 potential has the correct arithmetic scale for the optimal
coefficient, but a direct proof must explain how temporary negative-surplus
segments are owned and repaid.

PR #21 proved the global potential identities and reduced a correction-neutral
zero-slack cell to the numerical ledger

```text
d = 15,  M-progress = 14,  correction drop = 0.
```

PR #22 found that ledger inside Amano's construction, but called the delayed
custody LIFO. Exact labels show that conclusion is reversed. The mechanism is a
FIFO pipeline. This note gives the corrected physical theorem and removes the
nonlocal accounting by augmenting the potential with an escrow counter.

The candidate is

```text
P = 15S + 30B + 2 - H - 3BB - 17T + 5E + 31U.
```

Write

```text
M = S + 2B,
C = 2 - H - 3BB - 17T + 5E + 31U,
P = 15M + C.
```

A `d`-flip segment pays when its potential drop is at least `14d`.

## 2. Amano's word

For an integer layer `j`, write `x_j=x+7j` and define

```text
xi_j = (1_j, 7_j, 5_j, 3_j, 6_j, 4_j, 2_j).
```

For even `m>=4`, the Heydari-Sudborough stack used here is

```text
phi_m = xi_0 xi_1 ... xi_(m-1).
```

The first-phase words are

```text
S0   = (6,2,4,3,2),
S1_k = (4_k,6_k,5_k,4_k,3_k,7_k,5_k),
S2   = (3,5,4,3,2,6).
```

Thus each generic first-phase layer uses the 13-flip word

```text
B_k = S1_k S2.
```

The second phase has one fixed parity prefix, a sequence of two-flip steps, and
one fixed suffix. The exact cuts are implemented in
`src/verify_issue20_amano_fifo.py`.

## 3. Why equal ledgers do not prove custody

For every generic even `k`, `B_k` has the same feature ledger. Every two-flip
second-phase step also has the same inverse ledger. Consequently an aggregate
program can pair any build row with any discharge row and obtain the same sum.

That proves arithmetic only. It does not prove which physical endpoints are
consumed.

The execution orders are

```text
build k:      4, 6, 8, ..., m-2,
discharge i: m-3, m-5, ..., 3.
```

The physical index relation is

```text
k = m+1-i.
```

As `i` runs downward, `k` runs upward:

```text
4, 6, 8, ..., m-2.
```

Hence the queue is FIFO.

## 4. The reusable interior two-flip identity

While a next queued batch exists, the FIFO step is clearer as a word identity
with an arbitrary spectator.

Put

```text
a = 7(k-2).
```

Define the current ready batch, the two fragments of the next batch, and the
accumulated anchor by

```text
Q  = (a+1, a+2, ..., a+14),
H  = (a+28, a+27, ..., a+21),
L  = (a+15, a+16, ..., a+20),
A  = (a, a-1, ..., 1).
```

For the `m mod 4 = 0` parity, append `7m` to `A`; it is cyclically adjacent to
`1`, so `A` remains one descending cyclic run.

Let `W` be any spectator word of the required length. At a guarded FIFO entry,
the whole stack has the factorization

```text
Q  W  H  L  A.                                      (1)
```

Flip the prefix ending immediately before `A`. Since a prefix reversal reverses
both object order and every object internally, (1) becomes

```text
rev(L) rev(H) rev(W) rev(Q) A.                      (2)
```

The new junction between `rev(Q)` and `A` is

```text
(a+1, a),
```

so those two runs merge into

```text
A' = (a+14, a+13, ..., 1)                           (3)
```

with the same optional `7m` endpoint.

Now reverse the first six pancakes. This changes `rev(L)` back to `L`. The new
junction between `L` and `rev(H)` is

```text
(a+20, a+21),
```

and they merge into the next ready batch

```text
Q' = (a+15, a+16, ..., a+28).                       (4)
```

The resulting stack is exactly

```text
Q'  rev(W)  A'.                                     (5)
```

Equations (1) to (5) prove the physical pipeline cell. The first flip consumes
the current batch; the second prepares the next. The spectator is preserved
exactly, up to reversal. No arithmetic matching assumption is involved.

In the original layer notation the two created junctions are

```text
(7(k-2), 7(k-2)+1),
(7k+6,    7k+7).
```

## 5. Parameterized FIFO invariant

For the generic layer `k`, define

```text
Q_k = {7(k-2)+1, ..., 7k}.
```

After all generic first-phase builds, each `Q_k` exists as two guarded runs. The
second-phase parity prefix creates `Q_4` as one ascending run.

Inductively, immediately before the step for `k`:

1. the anchor is exactly

   ```text
   (7(k-2), 7(k-2)-1, ..., 1),
   ```

   with the extra final `7m` exactly when `m mod 4=0`;
2. `Q_k` is exactly the ascending run

   ```text
   (7(k-2)+1, ..., 7k);
   ```

3. the next batch `Q_(k+2)` is represented by the guarded fragments

   ```text
   (7k+14, ..., 7k+7),
   (7k+1,  ..., 7k+6).
   ```

For `k<m-2`, applying the identity in Section 4 gives the same three statements
with `k` replaced by `k+2`. This is an induction on the number of consumed
batches that still have a successor. The last layer `k=m-2` has no next batch,
so it is not covered by that induction. Its custody and suffix are the two
explicit parity factorizations below.

### The parity-final factorization

Put `N=7m`, and write `I(a,b)` for the increasing word from `a` through `b`
and `D(a,b)` for the decreasing word from `a` through `b`. Direct substitution
in Amano's parity words gives the following complete states immediately before
and after the last two-flip step.

If `m mod 4=2`, the last word is `(26,6)` and the state is

```text
before:
I(N-27,N-14) D(N-2,N-7) I(N-13,N-8) D(N-28,1) (N-1,N)

after flip 26:
D(N-8,N-13) I(N-7,N-2) D(N-14,1) (N-1,N)

after flip 6:
I(N-13,N-2) D(N-14,1) (N-1,N).
```

The suffix `(12,N-2)` first turns the leading 12-run into
`D(N-2,N-13)`, which joins `D(N-14,1)`, and then reverses the resulting
`D(N-2,1)`. The result is `I(1,N)`.

If `m mod 4=0`, the last word is `(27,6)` and the state is

```text
before:
I(N-27,N-14) (N-2,N-1) D(N-3,N-7) I(N-13,N-8) D(N-28,1) (N)

after flip 27:
D(N-8,N-13) I(N-7,N-3) (N-1,N-2) D(N-14,1) (N)

after flip 6:
I(N-13,N-3) (N-1,N-2) D(N-14,1) (N).
```

The suffix `(13,2,N-1)` changes this successively into a stack beginning
with `(N-2,N-1)D(N-3,1)`, then `D(N-1,1)`, and finally `I(1,N)`.

These are word identities in the parameter `N`, not an extrapolation from
small examples. They prove custody of the last queued batch and an empty queue
for both parity classes. The `m=4` base case has no generic queue and is checked
as part of the fixed boundary word.

Together, the interior invariant and parity-final factorizations prove
ownership:

- the anchor after step `k` contains every label from every earlier batch;
- the current `Q_k` is a separate maximal run before its step;
- the step cannot consume a later batch;
- no queued label is lost or duplicated.

Therefore the physical order is exactly

```text
Q_4, Q_6, Q_8, ..., Q_(m-2).
```

## 6. Exact ordinary-potential ledger

A generic build has feature deltas

```text
Delta S  = -14,
Delta B  = +2,
Delta H  = 0,
Delta T  = 0,
Delta E  = 0,
Delta U  = 0,
Delta BB = +2.
```

Hence

```text
G = 14 - 2*2 = 10,
K = 3*2 = 6,
P-drop = 15*10 + 6 = 156,
14d = 14*13 = 182,
surplus = -26.                                      (6)
```

A two-flip FIFO step performs two productive block-block joins and has

```text
Delta S  = 0,
Delta B  = -2,
Delta H  = 0,
Delta T  = 0,
Delta E  = 0,
Delta U  = 0,
Delta BB = -2.
```

Thus

```text
G = 4,
K = -6,
P-drop = 15*4 - 6 = 54,
14d = 28,
surplus = +26.                                      (7)
```

Adding (6) and (7) gives

```text
(d,G,K) = (15,14,0),
surplus = 0.                                        (8)
```

This is the smallest correction-neutral equality ledger forced by the
coprimality of 14 and 15.

## 7. The boundary package

The pieces not assigned to a generic batch are:

- `S0`;
- the exceptional `k=2` build;
- the parity prefix;
- the parity suffix.

For either parity, their total ledger is

```text
(d,G,K) = (32,26,65),
surplus = 15*26 + 65 - 14*32 = 7.                  (9)
```

The number of boundary flips is independent of `m`.

With `m/2-2` generic batches, (8) and (9) give

```text
F = 32 + 15(m/2-2) = 15m/2 + 2,
G = 26 + 14(m/2-2) = 7m - 2,
K = 65,
surplus = 7.                                       (10)
```

Since `n=7m`, equation (10) is

```text
F = 15n/14 + 2.                                     (11)
```

## 8. Escrow makes the proof local

The ordinary potential temporarily loses 26 units on every build and receives
those units later. Introduce an algorithmic queue length `q` and define

```text
P_hat = P - 26q.                                    (12)
```

For an enqueue, `q_after=q_before+1`. Combining (6) and (12),

```text
P_hat(before)-P_hat(after)
 = 156 + 26
 = 182
 = 14*13.                                          (13)
```

For a dequeue, `q_after=q_before-1`. Combining (7) and (12),

```text
P_hat(before)-P_hat(after)
 = 54 - 26
 = 28
 = 14*2.                                           (14)
```

Thus both operations pay exactly when executed. There is no deferred inequality
and no arbitrary pairing.

The queue starts empty and is empty after the last FIFO step, so

```text
P_hat(initial)=P(initial),
P_hat(final)=P(final).                              (15)
```

Equations (9), (13), (14), and (15) are a local amortized proof of the complete
Amano word.

## 9. General FIFO escrow theorem

The same argument is independent of Amano's labels.

### Theorem

Let a prefix-reversal algorithm carry a FIFO queue `Q`, with `q=|Q|`. Suppose:

1. `Q` is empty initially and finally;
2. every ordinary transition with `Delta q=0` satisfies

   ```text
   P-drop >= 14d;
   ```

3. every enqueue satisfies

   ```text
   P-drop + 26 >= 14d;
   ```

4. every dequeue satisfies

   ```text
   P-drop - 26 >= 14d;
   ```

5. dequeue operations consume the oldest valid item and all queue mutations are
   physically replayed;
6. unmatched boundary work has total cost and credit `O(1)`;
7. the execution terminates.

Then

```text
F <= 15n/14 + O(1).
```

### Proof

Conditions 2 to 4 say exactly that every nonboundary transition pays under
`P_hat=P-26q`. Summing over the execution telescopes `P_hat`. By condition 1,
the queue terms cancel at the two ends. The boundary contributes only `O(1)`.
Issue #20 gives

```text
P(initial) <= 15n+33
```

and a terminal cyclic block has constant potential. Therefore

```text
14F <= 15n+O(1),
```

which proves the theorem.

## 10. A fail-closed certificate contract

A future universal proof should not store only `(d,G,K)` rows. Each queued item
must record enough data to replay custody:

```text
batch id,
ordered target interval,
orientation,
left attachment endpoint,
right preparation endpoint,
queue position,
creation transition,
consumption transition.
```

A verifier must reject the certificate unless:

- every enqueue uses a fresh batch id;
- every dequeue id equals the FIFO head;
- the stored label interval is one or two explicitly allowed guarded runs at
  every intermediate state;
- no flip splits an owned interval unless the transition declares and verifies
  the replacement ownership;
- the two expected junctions are created physically;
- all remaining queue entries survive;
- `q` never becomes negative and is zero at termination;
- every local `P_hat` inequality holds;
- a separately checked rank proves termination.

This contract would have rejected the LIFO interpretation immediately.

## 11. The remaining arbitrary-state theorem

The optimal upper bound is now reduced to dispatch and preservation.

### Guarded FIFO dispatch theorem

For every reduced nonterminal permutation after the bounded `U=31` opening,
prove that either:

1. an ordinary paying macro lowers a well-founded structural rank; or
2. a bounded entry reaches a factorization supporting a FIFO queue such that:
   - a 13-flip enqueue claims 14 previously unprocessed labels and has ledger
     no worse than (6);
   - the two-flip identity of Section 4 consumes the oldest batch and has ledger
     no worse than (7);
   - spectator reversals preserve every later batch's ownership data;
   - endpoint, parity and exchange branches have paying macros or bounded
     boundary treatment;
   - all enqueued items are eventually consumed.

A natural termination rank is lexicographic:

```text
(number of unprocessed labels, queue length, residual interface rank).
```

An enqueue lowers the first coordinate by 14. A dequeue leaves the first fixed
and lowers the second. Ordinary reductions lower the residual rank.

Amano supplies a complete witness for the critical lower-bound family. The
missing result is a dispatcher that reaches one of these certified outcomes
from every arbitrary run interface. Until that theorem is proved, the record is
unchanged.

## 12. Independent verification

`src/verify_issue20_amano_fifo.py` does not import the issue #20 scanner. It
independently implements:

- exact prefix reversal;
- cyclic maximal runs and orientations;
- all ten potential features;
- ordinary and escrow ledgers;
- Amano's parameterized words;
- exact ordered anchor and batch sequences;
- the generic interior FIFO cell while a next batch exists;
- both exact parity-final factorizations and suffix identities;
- FIFO queue and escrow-ledger replay;
- both created junctions;
- final identity.

The retained run checks every even `m<=64` and `m=1000`. The focused regression
also checks the two smallest final-layer cases, every even `m<=100`, and
`m=998,1000`. The last case represents 7,000 pancakes and 498 generic batches.

```sh
python3 src/verify_issue20_amano_fifo.py \
  --max-blocks 64 --extra-blocks 1000 \
  --json-out data/issue20_amano_fifo.json \
  --tsv-out data/issue20_amano_fifo.tsv
```

## Reference

Kazuyuki Amano, “(15/14)n Flips are (Almost) Sufficient to Sort Heydari and
Sudborough’s Pancake Stack,” *IEICE Transactions on Information and Systems*,
E108.D(3), 263–265, 2025. DOI: `10.1587/transinf.2024FCL0002`.
