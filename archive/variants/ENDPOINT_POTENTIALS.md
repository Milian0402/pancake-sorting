# Endpoint-corrected pancake potentials

## Status

This document records research candidates, exact finite certificates, and one
proved infinite obstruction family. It does **not** claim a new general pancake
sorting upper bound.

The published general upper bound remains

```text
f(n) <= (18/11)n + O(1).
```

The strongest candidate below that is the endpoint-corrected `5/4` potential.
It has exact paying macros for every permutation of every size `4 <= n <= 12`.
The fastest candidate found in the same local invariant family is `10/9`. It
has exact finite exceptions at `n=8,9`, then closes at `n=10,11,12`. Finite
exceptions can be base cases in an asymptotic proof, but the nonmonotone result
is also why a pass at `n=12` must not be called a theorem.

## The invariant family

Split a stack into maximal **cyclic runs**. Consecutive values in a cyclic run
differ by one modulo `n`; consequently a one-run stack is a rotation of the
identity or its reverse.

Let:

- `S` be the number of singleton cyclic runs;
- `B` be the number of cyclic runs of length at least two;
- `T_top` be one when the top run is a block and zero otherwise;
- `T_bottom` be one when the bottom run is a block and zero otherwise.

For integer parameters `(A,Bw,E_top,E_bottom,C)`, use

```text
Phi = A*S + Bw*B - E_top*T_top - E_bottom*T_bottom
```

and charge `C` units per prefix reversal. A macro of `d` flips pays when

```text
C*d + Phi(after) <= Phi(before).
```

The three retained presets are:

| preset | potential | flip cost | asymptotic envelope |
| --- | --- | ---: | ---: |
| `five-fourths` | `5S + 8B - T_top - T_bottom` | 4 | `5n/4` |
| `nine-eighths` | `9S + 17B - 4T_top - 4T_bottom` | 8 | `9n/8` |
| `ten-ninths` | `10S + 20B - 5T_top - 5T_bottom` | 9 | `10n/9` |

For each preset, the block weight is at most twice the singleton weight. Since
a block contains at least two pancakes,

```text
Phi <= A*n.
```

A terminal one-run stack has potential `Bw-E_top-E_bottom`. If every
nonterminal stack admitted a paying macro, at most four final flips would turn
the cyclic run into the identity. The resulting conditional bounds would be

```text
five-fourths: f(n) <= 5n/4  + 5/2
nine-eighths: f(n) <= 9n/8  + 23/8
ten-ninths:   f(n) <= 10n/9 + 26/9.
```

The word *conditional* is essential. Universal macro coverage is the missing
theorem.

## Hidden merges are safe

A run-boundary flip can create one extra cyclic adjacency that a symbolic case
did not explicitly require. Such an accidental merge cannot increase any of
the retained potentials.

Ignoring endpoint discounts, the possible merges are

```text
singleton + singleton -> block
singleton + block     -> block
block + block         -> block.
```

Their before/after base weights are respectively

```text
2A -> Bw,   A+Bw -> Bw,   2Bw -> Bw.
```

All presets satisfy `Bw <= 2A`. If a merge changes an endpoint singleton into
an endpoint block, the endpoint discount only lowers the result further. If an
endpoint block already existed, its discount is preserved. Thus a symbolic
proof may conservatively omit extra merges without claiming progress that a
concrete stack lacks.

The independent tests exhaustively check this statement through `n=8` for all
three presets.

## Exact finite dynamic program

`src/exhaustive_endpoint_potential.cpp` checks the full permutation space, not
a random sample. It quotients by rotations and reflections of the target cycle.
The quotient contains

```text
(n-1)! / 2
```

orbits, each representing `2n` concrete permutations. At `n=12` this is
19,958,400 orbits and all 479,001,600 permutations.

For an orbit `x`, let `P(x)=Phi(x)`. The exact min-plus recurrence is

```text
D_0(x) = P(x)
D_d(x) = C + min_k D_(d-1)(flip_k(x)),   2 <= k <= n.
```

The checker retains the minimum over depths at most `d`. A nonterminal orbit
has a paying macro exactly when that minimum is at most `P(x)`.

The search is complete after

```text
floor((max_x P(x) - min_x P(x)) / C)
```

depths. Beyond that point, even a final state of minimum potential cannot pay
for another flip. Therefore, a reported failure at the completeness depth is
an exact rejection for that fixed `n` and potential.

### Results

The complete rows are committed in `data/endpoint_potential_exact.csv`.

| preset | exact failures for `4 <= n <= 12` | `n=12` closure |
| --- | --- | --- |
| `five-fourths` | none | all orbits by depth 11 |
| `nine-eighths` | 2 orbits at `n=8` | all orbits by depth 12 |
| `ten-ninths` | 2 orbits at `n=8`, 30 at `n=9` | all orbits by depth 12 |

The plain potential `5S+8B`, without endpoint correction, has one exact
obstruction orbit at `n=11` and three at `n=12`, all with deficit one. Those
rows and witnesses are in `data/plain_five_fourths_obstructions.csv`. The
one-unit endpoint correction removes the entire obstruction set through
`n=12`.

The direct next rung

```text
11S + 22B - e(T_top+T_bottom),   cost 10
```

does not close `n=11` for any tested natural discount `0 <= e <= 10`. Once
`e >= 6`, exactly six orbits remain, each with deficit one. The complete rows
are in `data/eleven_tenths_barrier.csv`. More endpoint discount is therefore
not the next ingredient. Any `11/10` attempt needs a new structural statistic
or a compound-case debt argument.

## An infinite hard family is closed

The previous research isolated the family

```text
P_r = (1,2,2r,2r+1,2r-2,2r-1,...,4,5,3),   r >= 4,
```

where `n=2r+1`. Define the first six flips

```text
F_r = (2,n-3,n,3,2,n-2).
```

They produce

```text
(9,8,11,10,...,n,n-1,1,2,3,4,5,6,7).
```

For `r>=5`, after `j` repetitions of `(n,n-2)` the stack is

```text
(2j+9,2j+8,2j+11,2j+10,...,n,n-1,1,2,...,2j+7).
```

This identity is immediate for `j=0`; applying `(n,n-2)` moves the first
reversed pair behind the increasing suffix and gives the formula for `j+1`.
At `j=r-5` the state is

```text
(2r-1,2r-2,2r+1,2r,1,2,...,2r-3).
```

The final flips `(3,4,3)` produce the single cyclic run

```text
(2r-2,2r-1,2r,2r+1,1,2,...,2r-3).
```

For `r=4`, the continuation is the single flip `(2)`. Thus the full macro is

```text
M_4 = F_4,(2)
M_r = F_r,(n,n-2)^(r-5),(3,4,3),   r >= 5,
```

and always has `n-2=2r-1` flips.

Initially `P_r` has one singleton, `r` blocks, a top block and no bottom block.
The final stack is one block at both endpoints. For a general endpoint
potential, the surplus is

```text
(Bw-2C)r + A-Bw+E_bottom+C.
```

Consequently:

```text
five-fourths surplus = 2
nine-eighths surplus = r+4
ten-ninths surplus   = 2r+4.
```

The hard family therefore pays for every `r>=4` under all three candidates.
`src/verify_endpoint_hard_chain.py` checks the closed forms, the induction
states, the final run and the potential arithmetic. The proof is parametric;
the finite loop in the verifier is a regression test, not the logical basis of
the proposition.

## What remains for a theorem

The endpoint term fixes a genuine defect in the run-count potential and the
hard-chain obstruction is no longer open. The remaining task is still global:
construct a finite compound-case transition system that covers every stack and
show that every transition either pays immediately or carries bounded debt.

A complete certificate would contain:

1. a finite exhaustive set of endpoint-aware compound cases;
2. a concrete macro for every outgoing transition;
3. independent replay of every macro;
4. integer case credits `q` satisfying
   `slack(u,v)+q(u)-q(v)>=0` on every transition;
5. a coverage checker showing that every nonterminal stack matches a case.

Until that graph closes, `5/4`, `9/8` and `10/9` are candidates rather than
upper-bound theorems. The strongest published theorem remains `18/11`.

## Reproduction

```sh
c++ -std=c++20 -O3 -DNDEBUG -march=native -fopenmp \
  src/exhaustive_endpoint_potential.cpp -o endpoint_scan

./endpoint_scan 12 --preset five-fourths
./endpoint_scan 12 --preset nine-eighths
./endpoint_scan 12 --preset ten-ninths
./endpoint_scan 11 --preset plain-five-fourths

python src/check_endpoint_results.py ./endpoint_scan \
  data/endpoint_potential_exact.csv --max-n 11
python src/verify_endpoint_hard_chain.py --rmax 300
python -m unittest discover -s tests -v
```

References:

- W. H. Gates and C. H. Papadimitriou, *Bounds for sorting by prefix
  reversal*, Discrete Mathematics 27 (1979), 47-57.
- B. Chitturi et al., *An (18/11)n upper bound for sorting by prefix
  reversals*, Theoretical Computer Science 410 (2009), 3372-3390.
