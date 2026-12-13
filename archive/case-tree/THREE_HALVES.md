# The corrected 3/2 route

**Status: the record is unchanged.** The best proved general prefix-only bound
remains

```text
f(n) <= 18n/11 + O(1).
```

The route below targets `3n/2 + O(1)`. It does not yet contain the two
arbitrary-size lemmas needed to claim that bound.

## Correction

A merged experiment used ordinary linear runs and distance to the identity.
Hunter's potential instead uses fixed partner pairs inside maximal **cyclic**
target-adjacency runs, and its phase ends at any one cyclic run.

The regression is

```text
1 0 5 4 3 2.
```

At `n=6` it is already one Hunter block. The old checker incorrectly assigned
it four flips of remaining work. The old `d <= nu + 1/2` table, descending-run
tight-set classification, and claims derived from them are withdrawn.

See
[`notebook/hunter-potential-correction.md`](notebook/hunter-potential-correction.md).

## Hunter's potential

For even `n`, pair

```text
(0,1), (2,3), ..., (n-2,n-1).
```

Let `S` be the number of values whose partner lies outside their maximal cyclic
target-adjacency run, and let `B` be the number of partner-covered runs. Then

```text
nu = 3S/2 + 2B <= 3n/2.
```

Hunter's prefix-plus-suffix proof reaches one cyclic target run within `nu-2`
reversals. The prefix-only problem is to replace the suffix-dependent case
without losing linear credit.

## Rigorously established

### 1. Batched bad joins

The recursive whole-block sequence

```text
P_1 = (1,3,2),
P_r = (P_{r-1}+2, r+3, r+1)
```

consolidates a spatially monotone chain of `r` bad joins in `2r+1` prefix
reversals without splitting a block. It is a word identity, independently
replayed on concrete chunk lengths.

```bash
PYTHONHASHSEED=0 python3 src/check_three_halves_batching.py
```

### 2. Correct unrestricted finite audit

Let `D` be prefix-only distance to the complete one-cyclic-run terminal set.
For every even `n <= 10`, exact complete-graph search gives

```text
D(pi) <= nu(pi) - 2.
```

Every checked nonterminal state satisfies `D <= nu-3`.

| n | states | max `D` | frontier states |
| ---: | ---: | ---: | ---: |
| 4 | 24 | 2 | 8 |
| 6 | 720 | 5 | 54 |
| 8 | 40,320 | 8 | 216 |
| 10 | 3,628,800 | 10 | 700 |

At `n=10`, the shortest paying optimal macros have depths

```text
180 at depth 1,
490 at depth 2,
30 at depth 3.
```

The 700 states compress under the matching-preserving dihedral group to 70
exact orbits: 18, 49, and 3 at depths 1, 2, and 3 respectively.

```bash
cc -O3 -std=c11 -Wall -Wextra -Wpedantic \
  src/exhaust_potential_gap.c -o exhaust_potential_gap
./exhaust_potential_gap 10
```

This is finite evidence, not arbitrary-`n` coverage.

### 3. Correct directed no-splitting audit

`src/hunter_cells.py` separately restricts every move to a cut outside the
source state's Hunter block cores. Reverse BFS is directed because legality is
tested in the predecessor.

For every state through `n=8`,

```text
d_ns(pi) <= nu(pi) - 2,
```

and every checked nonterminal state satisfies `d_ns <= nu-3`.

| n | states | max `d_ns` | nonterminal frontier |
| ---: | ---: | ---: | ---: |
| 4 | 24 | 2 | 8 |
| 6 | 720 | 5 | 54 |
| 8 | 40,320 | 8 | 232 |

This confirms that the finite budget does not rely on breaking previously
formed Hunter blocks.

### 4. One free pair is constructively removable

When exactly one partner pair is free, at most two legal prefix reversals make
the state all-block:

1. deliver one free endpoint to the top;
2. stop if that already joins the two cyclic runs;
3. otherwise reverse the prefix ending immediately before its mate.

The early stop is essential. The construction has been checked on all 4, 138,
and 2,296 one-free-pair states at `n=4,6,8`.

### 5. Whole-cycle two-pair audit through five blocks

The finite model contains `q` intact signed target intervals, two split partner
pairs, and a designated interval `A` on top. Existing blocks are atomic signed
chunks, so every certificate lifts to arbitrary positive even block lengths
when the model is the whole stack.

For every placement of the two pair units in the target cycle, exact BFS covers
every physical atom order and block orientation. The start set is then filtered
to states where `A` is on top and Hunter's counts are exactly `S=4, B=q`, so
both pairs are genuinely split and the `q` existing intervals are blocks.

| blocks `q` | target placements | full states per placement | valid A-top starts | exact worst |
| ---: | ---: | ---: | ---: | ---: |
| 1 | 1 | 240 | 16 | 4 |
| 2 | 3 | 2,880 | 184-192 | 6 |
| 3 | 6 | 40,320 | 2,408-2,592 | 8 |
| 4 | 10 | 645,120 | varies | 10 |
| 5 | 15 | 11,612,160 | varies | 11-12 |

Thus the checked whole-cycle maximum is

```text
D_cycle(q,2) = 2q + 2       for q = 1,2,3,4,5.
```

The Hunter-potential drop to one terminal block is `2q+4`, so every checked
model has two flips of slack. The retained table includes one worst witness and
one exact cut sequence for each target placement through `q=3`.

Full definitions, proof accounting, and the remaining lemmas are in
[`notebook/hunter-cell-kernel.md`](notebook/hunter-cell-kernel.md).

This does not define a reusable local cell. The terminal test accepts cyclic
rotations and reversed rotations of the entire target. With a fixed local
target path instead, exact worst costs are `5` for `q=1`, `7,7,8` for the three
`q=2` placements, and `9,9,10,9,10,10` for the six `q=3` placements. That uses
or exceeds the two units of slack needed for composition.

## Refuted two-lemma shortcut

The earlier draft reduced the proof to an extension lemma and a composition
lemma. Exact checks refute both statements as written.

### Extension lemma

Preserving the same active block on top already exceeds the claimed budget. The
exact active-top exit maxima for `q=1,2,3,4` are `5,8,9,11`, respectively. A
nontrivial two-flip extension cannot keep the same top atom: the only second
prefix reversal that returns it to the top undoes the first.

Even without the top requirement, delete/lift/reinsert fails at `q=4`. For
target `A-Q-X-B1-B2-B3`, the valid state

```text
A+,B1-,q,B3-,q',x,B2-,x'
```

has exact distance `6`. Its only valid `q=3` deletion has distance `3`, so the
extension overhead is at least three, not two.

### Composition lemma

The literal “two fewer free pairs” statement is also false. For

```text
0 1 3 5 2 7 4 6
```

an exhaustive search of all 10,080 reachable states that never split a Hunter
block finds no paying active-top exit that removes exactly two of the three
free pairs. This remains false under a relaxed exit test that omits cell
custody and spectator-preservation requirements. A four-flip path can remove
all three pairs, so a future theorem may need “at least two” retirement with
explicit accounting for incidental pairs.

The scalar whole-cycle pattern remains interesting, but these two lemmas do not
imply `3n/2 + O(1)`. A replacement proof needs a target-path entry/exit
contract, transferable active endpoints, arbitrary-state coverage, and global
custody and potential accounting.

## Reproduction

```bash
PYTHONPATH=src python3 src/hunter_cells.py \
  --max-n 8 --max-cell-blocks 3 --write-data-dir data

c++ -O3 -std=c++20 src/hunter_two_pair_cells_exact.cpp \
  -o hunter_two_pair_cells_exact
./hunter_two_pair_cells_exact 4
./hunter_two_pair_cells_exact 5

python3 -m pytest -q \
  tests/test_hunter_potential.py \
  tests/test_hunter_cells.py
```

Retained artifacts:

- `data/hunter_potential_gap_exact.tsv`
- `data/hunter_frontier_exact.tsv.gz`
- `data/hunter_frontier_orbits.tsv`
- `data/hunter_nosplit_exact.tsv`
- `data/hunter_two_pair_cells.tsv`
- `data/hunter_paying_depth_exact.tsv`
- `data/hunter_paying_depth_max.tsv`
- `data/hunter_paying_depth_max_orbits.tsv`

## All-state paying depth and lifted relay cells

The frontier's depth-three behavior does not extend to every state. An
independent exhaustive search over all nonterminals gives:

| n | maximum shortest paying depth | states at maximum | exact orbits |
| ---: | ---: | ---: | ---: |
| 4 | 1 | 16 | 4 |
| 6 | 3 | 42 | 7 |
| 8 | 4 | 24 | 3 |
| 10 | 6 | 20 | 2 |

At `n=10`, 1,260 states need five flips and 20 need six. Thus a universal
three-flip or four-flip coverage lemma is false in the checked range.

The useful positive result is that both deepest `n=10` orbits lift to legal
arbitrary-length six-flip word identities:

- a two-pair absorption cell whose potential drop pays all six flips;
- a nested three-pair relay whose potential drop is seven, leaving one unit of
  surplus.

The full finite distribution, exact symmetry quotient, word proofs, and
replay checks are in
[`notebook/hunter-paying-depth-and-relays.md`](notebook/hunter-paying-depth-and-relays.md).

```bash
cc -O3 -std=c11 src/audit_hunter_paying_depth.c \
  -o audit_hunter_paying_depth
./audit_hunter_paying_depth 10 \
  --dump-max /tmp/hunter_paying_depth_max.tsv
PYTHONPATH=src python3 src/summarize_hunter_paying_depth.py \
  /tmp/hunter_paying_depth_max.tsv \
  /tmp/hunter_paying_depth_max_orbits.tsv
python3 src/check_hunter_relay_macros.py
```

## Other surviving facts

- The signed-strip arbitrary-order and free-pair-boundary probes remain valid as
  finite results in their explicitly stated abstract model.
- The two-pair handoff remains a valid four-flip word identity.
- The old shuttle and reversed-pair sequences remain correct concrete sorting
  sequences, but they are no longer classified as Hunter-tight families.

## What is open

The exact remaining task is to replace finite optimal paths by an `n`-uniform
symbolic strategy:

> For every nonterminal Hunter state, exhibit a bounded or parameterized
> prefix-only macro whose physical cuts are legal, whose endpoint relations are
> preserved, and whose potential drop pays its flips, up to one global
> `O(1)` residue.

The corrected frontier isolated short setup macros, while the all-state audit
shows that bounded depth three is not the right global statement. The next
proof target is a coverage theorem: every hard state must either admit a
shorter paying macro or expose one of the parameterized relay cells, possibly
after controlled setup. The two known deepest finite obstructions now have
physical arbitrary-length realizations; coverage for arbitrary `n` remains
open.

## Claim discipline

Before a new upper bound is stated, the repository requires:

1. an arbitrary-`n` strategy and soundness proof;
2. independent replay of every symbolic transition;
3. complete small-state model checking under Hunter's actual equivalence;
4. retained and reproducible proof artifacts.

No coefficient below `18/11` has passed those gates.
