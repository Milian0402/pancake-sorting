# A queue-free structural potential for issue #20

## Status

This note strengthens the `15/14` route but does **not** prove the universal
bound. It replaces the history-dependent FIFO escrow counter from PR #23 by a
state function, proves its envelope and its exact behavior on Amano's equality
cell, and tests the resulting potential on every permutation through `n=12`.

The remaining work is now a direct mathematical coverage theorem for one
ordinary state potential. No queue history is needed.

## 1. Candidate

For the issue #20 features, define the integer-valued potential

```text
Psi = 30S + 47B + 28H - 19BB - 82T + 84E + 62U + 4.    (1)
```

A macro of `d` prefix reversals pays when

```text
28d + Psi(after) <= Psi(before).                         (2)
```

The factor two avoids fractions. The asymptotic coefficient represented by
(1) and (2) is still `30/28 = 15/14`.

In terms of the original issue #20 potential

```text
P = 15S + 30B + 2 - H - 3BB - 17T + 5E + 31U,
```

we have the exact identity

```text
Psi = 2P - 13B - 13BB + 30H - 48T + 74E.               (3)
```

Thus `Psi` uses no feature outside the existing issue #20 state.

## 2. Why this removes FIFO escrow

PR #23 localized Amano's delayed debt using the algorithmic potential

```text
P_hat = P - 26q,
```

where `q` was a history-dependent FIFO queue length. A natural first attempt
was to infer `q` from `B` and `BB`, because a generic build changes both by
`+2` and a discharge changes both by `-2`. The symmetric state correction

```text
2P - 13(B+BB)
```

makes both generic operations pay exactly, but exact search kills it already at
`n=6` on all-block states. The queue cannot be replaced by that term alone.

The additional `H`, endpoint and two-end corrections in (3) repair precisely
those boundary regimes while leaving every generic Amano build and discharge
unchanged. The resulting vector is not claimed unique or optimal inside a
larger feature class. It is the first simple state-only vector found here that
survives the full exact scan through `n=12`.

## 3. Global envelope

### Proposition

For every stack of `n` pancakes,

```text
Psi <= 30n + 66.                                        (4)
```

### Proof

If `B=0`, every maximal run is a singleton. Hence `S=n`, `U=1`, and all other
features vanish. Therefore

```text
Psi = 30n + 66.
```

Now suppose `B>0`. Put `M=S+2B<=n`. Then

```text
30S + 47B = 30M - 13B <= 30n - 13B.
```

Also

```text
H <= BB <= B-1,
```

so

```text
28H - 19BB <= 9BB <= 9B-9.
```

Finally,

```text
-82T + 84E <= 0:
```

when `E=1`, necessarily `T=2`, giving `-80`; when `E=0`, the term is
nonpositive. Since `U=0`,

```text
Psi <= 30n - 13B + 9B - 9 + 4
    = 30n - 4B - 5
    < 30n.
```

This proves (4).

A terminal cyclic block has

```text
S=0, B=1, H=BB=E=U=0, T=2,
```

and therefore

```text
Psi_terminal = 47 - 164 + 4 = -113.                    (5)
```

If universal paying coverage and termination are proved, (2), (4), and (5)
telescope to

```text
28F <= 30n + 179,
F <= 15n/14 + O(1),                                    (6)
```

before the constant conversion of a terminal cyclic run to the identity.

## 4. The opening is strictly paying

In an all-singleton state choose a target neighbor of the top pancake below
position one and reverse the prefix ending immediately before that neighbor.
This creates the first block.

The `S,S -> B` change contributes

```text
2*30 - 47 = 13
```

units of drop, and losing `U=1` contributes another `62`. Endpoint changes can
only increase the drop. Hence the one-flip opening drops `Psi` by at least

```text
75 > 28.                                               (7)
```

The independent checker exhausts every all-singleton state through `n=8` and
confirms (7).

## 5. Amano's critical cell becomes local

A generic 13-flip Amano build has

```text
Delta S  = -14,
Delta B  = +2,
Delta BB = +2,
Delta H = Delta T = Delta E = Delta U = 0.
```

Therefore

```text
Psi(before)-Psi(after)
  = 14*30 - 2*47 + 2*19
  = 364
  = 28*13.                                            (8)
```

A two-flip FIFO discharge has

```text
Delta B  = -2,
Delta BB = -2,
```

with every other feature unchanged. Thus

```text
Psi(before)-Psi(after)
  = 2*47 - 2*19
  = 56
  = 28*2.                                             (9)
```

Both operations pay exactly when executed. The algorithmic queue counter from
PR #23 is no longer required for accounting, although the FIFO label invariant
remains the physical proof that Amano's word is valid.

The fixed boundary package has 32 flips and `Psi` surplus `123`. Consequently,
for every even `m>=4`, the complete Heydari-Sudborough word sorts `n=7m`
pancakes in

```text
15m/2 + 2 = 15n/14 + 2
```

flips with 123 units of `Psi` surplus. This is a proof for that parameterized
family, not arbitrary-state coverage.

## 6. Exact collapse of the all-block phase

Suppose `S=0` and the state is nonterminal. Then `B>=2`, every run interface is
block-block, both stack ends are blocks, and

```text
BB = B-1, T=2, E=1, U=0.
```

Substitution into (1) gives the exact identity

```text
Psi = 28(B+H) - 57.                                    (10)
```

Together with (5), the complete available terminal budget is

```text
(Psi - Psi_terminal)/28 = B + H + 2.                  (11)
```

Thus the all-block part of the universal theorem is equivalent to the clean
geometric statement:

> Every nonterminal all-block stack reaches one cyclic target run in at most
> `B+H+2` prefix reversals.

This is substantially smaller than the previous FIFO dispatch statement. It
contains no potential bookkeeping at all.

The exact terminal-distance audit verifies (11) through `n=12`. Equality first
appears at `n=11`:

```text
n=11: 4 target-dihedral equality orbits,
n=12: 46 target-dihedral equality orbits.
```

At `n=12` those 46 equality orbits split as follows:

```text
32 orbits: B=5, H=0,
14 orbits: B=6, H=0.
```

Their run-length multisets are

```text
28 orbits: (2,2,2,3,3),
14 orbits: (2,2,2,2,2,2),
 4 orbits: (2,2,2,2,4).
```

The retained equality file contains an exact shortest flip word for every
orbit. These are the smallest current obstruction family for a direct proof of
(11).

## 7. Exact finite coverage

Two independent implementations were used:

1. `src/check_issue20_state_potential.py`, an unquotiented Python model;
2. `src/issue20_state_potential.cpp`, a target-dihedral C++ quotient.

The quotient scanner covers every permutation through `n=12`:

| `n` | exact orbits | represented permutations | closing depth | failures |
|---:|---:|---:|---:|---:|
| 4 | 3 | 24 | 1 | 0 |
| 5 | 12 | 120 | 3 | 0 |
| 6 | 60 | 720 | 3 | 0 |
| 7 | 360 | 5,040 | 5 | 0 |
| 8 | 2,520 | 40,320 | 6 | 0 |
| 9 | 20,160 | 362,880 | 8 | 0 |
| 10 | 181,440 | 3,628,800 | 9 | 0 |
| 11 | 1,814,400 | 39,916,800 | 10 | 0 |
| 12 | 19,958,400 | 479,001,600 | 11 | 0 |

No last-closing orbit through `n=12` is zero-slack under `Psi`.

This is stronger finite evidence than PR #23's special-family replay, but it is
still not an arbitrary-`n` theorem.

## 8. Remaining theorem

The queue-free candidate reduces the record attempt to two geometric lemmas.

### All-block lemma

Prove (11) for arbitrary target-interval lengths and orientations:

```text
d_terminal(pi) <= B(pi) + H(pi) + 2,  when S(pi)=0.   (12)
```

The 46 retained `n=12` equality orbits are the bounded local cases that a proof
must explain, not evidence that finite enumeration is sufficient.

### Mixed-phase coverage lemma

For every state with `S>0` after the paying opening, exhibit a bounded or
parameterized prefix-reversal macro satisfying

```text
28d + Psi(after) <= Psi(before),                       (13)
```

and lowering a separately proved well-founded rank, or entering the all-block
phase covered by (12).

A complete proof of (12), (13), and termination would establish the optimal
asymptotic coefficient. None is claimed here.

## 9. Reproduction

Fast independent checks:

```sh
python3 src/check_issue20_state_potential.py \
  --max-n 8 --max-amano-blocks 16

python3 -m pytest -q \
  tests/test_issue20_audit.py \
  tests/test_issue20_amano_fifo.py \
  tests/test_issue20_state_potential.py
```

Strict native build:

```sh
c++ -std=c++20 -O3 -DNDEBUG -march=native -fopenmp \
  -Wall -Wextra -Wpedantic -Wconversion -Wshadow -Werror \
  src/issue20_state_potential.cpp -o issue20_state_potential
```

Full retained scan and all-block equality extraction:

```sh
./issue20_state_potential 12 14 \
  --all-block \
  --all-block-equality /tmp/issue20-all-block-equality.tsv
```

Retained artifacts:

- `data/issue20_state_potential.tsv`
- `data/issue20_all_block_equality_n12.tsv`
