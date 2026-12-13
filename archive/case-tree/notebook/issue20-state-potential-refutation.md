# Refutation of the queue-free issue #20 potential

## Status

The state-only potential introduced in `issue20-state-potential.md` is
**rigorously false**. It covers every permutation through `n=12`, but an exact
`n=14` counterexample has one flip less potential budget than its true cyclic
terminal distance.

This does not refute the original issue #20 potential. On the same stack, the
original potential has one flip of slack. The conclusion is narrower and useful:
the FIFO debt cannot be erased by this state correction.

## 1. Candidate being refuted

The queue-free proposal was

```text
Psi = 30S + 47B + 28H - 19BB - 82T + 84E + 62U + 4,
```

with cost 28 per prefix reversal. A terminal cyclic run has

```text
Psi_terminal = -113.
```

## 2. Exact counterexample

Consider

```text
pi = (0,1,11,12,13,8,9,10,6,7,3,2,4,5).
```

Its maximal cyclic target runs are

```text
(0,1),
(11,12,13),
(8,9,10),
(6,7),
(3,2),
(4,5).
```

Therefore

```text
S=0,
B=6,
H=0,
BB=5,
T=2,
E=1,
U=0.
```

Substitution gives

```text
Psi(pi) = 111.
```

The total available budget to a cyclic terminal is

```text
(Psi(pi)-Psi_terminal)/28
  = (111+113)/28
  = 8 flips.                                            (1)
```

However the exact cyclic terminal distance is nine.

### Upper bound

The physical word

```text
2,8,14,4,2,6,2,11,3
```

maps `pi` to

```text
(11,12,13,0,1,2,3,4,5,6,7,8,9,10),
```

which is one ascending cyclic run. Hence

```text
d_terminal(pi) <= 9.                                  (2)
```

### Lower bound

`src/refute_issue20_state_potential.py` exhausts the target-dihedral quotient
from both ends.

From `pi`, the exact quotient level sizes through depth four are

```text
1, 13, 155, 1,856, 20,388,
```

for 22,413 distinct quotient states.

From the terminal orbit, the exact level sizes are

```text
1, 11, 121, 1,363, 13,222,
```

for 14,718 distinct quotient states.

Every forward level `i` is disjoint from every backward level `j` with

```text
i+j <= 8.
```

Prefix reversals commute with target rotations and reflections. Thus quotient
exhaustion cannot remove a path. No path of length at most eight exists, so

```text
d_terminal(pi) >= 9.                                  (3)
```

Equations (2) and (3) prove exact distance nine. Comparing with (1) kills the
potential.

## 3. Why this is enough

Suppose a terminating strategy consisted entirely of `Psi`-paying macros.
Summing their inequalities would telescope to a complete sorting word of at
most eight flips from `pi`. The exact-distance certificate proves that no such
word exists. Therefore no universal paying-and-terminating theorem for `Psi`
can hold, even if `pi` happens to admit an isolated paying macro.

## 4. The original issue #20 potential survives this obstruction

For

```text
P = 15S + 30B + 2 - H - 3BB - 17T + 5E + 31U,
```

we have

```text
P(pi)=138,
P_terminal=-2.
```

Hence the original issue #20 budget is

```text
(138+2)/14 = 10 flips,
```

while the exact distance is nine. This counterexample refutes only the
queue-free correction, not issue #20.

## 5. The obvious endpoint repair also fails

The smallest constant repair of the `n=14` obstruction raises the coefficient
of `E` from 84 to 112. That gives the counterexample nine flips of budget and
makes it tight.

It does not solve the structural problem. Consider seven consecutive target
intervals of length three, each written backwards but placed in increasing
target order:

```text
rho = (2,1,0, 5,4,3, 8,7,6, 11,10,9,
       14,13,12, 17,16,15, 20,19,18).
```

Here

```text
n=21,
S=0,
B=7,
H=0,
BB=6,
T=2,
E=1.
```

With endpoint weight 112 the budget is ten flips. The explicit word

```text
3,18,3,12,15,12,21,12,6,18,3
```

sorts in eleven. A second target-dihedral meet-in-the-middle exhaustion proves
there is no word of length at most ten:

```text
forward quotient states:  2,011,415,
backward quotient states: 1,741,763.
```

Thus simply adding one constant endpoint flip moves the obstruction from
`n=14` to `n=21`.

## 6. Structural consequence

Amano's generic build and discharge force the queue-free coefficients to
satisfy

```text
singleton weight = 30,
block weight + BB weight = 28,
```

when both operations are required to pay exactly at cost 28. In an all-block
state, `BB=B-1`, so these terms provide only one flip of budget per block. Any
additional budget from `E` is constant, and `H` can be made zero by taking all
target intervals to have length three.

The refutations above show the resulting weakness concretely. A universal
state-only replacement must add a genuinely global block-order feature, not
another endpoint constant. Equivalently, the original FIFO proof must retain
ownership or continuation state that is absent from `(S,B,H,BB,T,E,U)`.

The strongest surviving route in PR #23 is therefore:

1. the exact physical FIFO equality kernel;
2. the local escrow potential `P-26q`;
3. a guarded arbitrary-state dispatcher that creates, preserves and consumes
   valid queue items;
4. separate termination.

The queue-free potential and its finite tables are retained as a falsified
experiment, not as the current theorem target.

## 7. Reproduction

Fast `n=14` certificate:

```sh
python3 src/refute_issue20_state_potential.py
python3 -m pytest -q tests/test_issue20_state_potential_refutation.py
```

Extended endpoint-repair certificate:

```sh
python3 src/refute_issue20_state_potential.py \
  --extended \
  --json-out data/issue20_state_potential_refutation.json
```

The extended run is intentionally outside the focused test suite because it
stores about 3.75 million quotient states.
