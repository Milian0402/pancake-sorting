# The `11/10` potential frontier

This note records the strongest finite potential found in this repository. It
is a candidate route to a new general pancake-sorting upper bound, not a proved
arbitrary-`n` theorem.

## Candidate

Write a permutation as its maximal cyclic runs, where consecutive values are
adjacent on the target cycle

```text
1 - 2 - ... - n - 1.
```

Let:

- `S` be the number of singleton runs.
- `B` be the number of nonsingleton runs, called blocks.
- `SB` be the number of adjacent run pairs with one singleton and one block.
- `BB` be the number of adjacent block-block run pairs.
- `T` be the number of stack ends occupied by blocks, so `T` is 0, 1 or 2.
- `H` be the hard-link count already used in `RESEARCH.md`: adjacent blocks of
  equal orientation whose facing target endpoints have cyclic signed distance
  three.
- `U` be 1 when `B = 0`, and 0 otherwise. This is a bounded credit for the
  phase before the first block exists.
- `J` be 1 when `B = 2` and both stack ends are blocks, and 0 otherwise. This
  is a second bounded phase credit.

The candidate potential is

```text
P = 11S + 18B + 3H + 2SB + BB - 4T + 2U + J.
```

A macro of `d` prefix reversals pays when

```text
10d + P(after) <= P(before).
```

The two phase credits contribute at most three units in total. They do not
change the asymptotic coefficient.

## Envelope lemma

For every run-type word,

```text
H <= BB
2B - T = 2BB + SB.
```

Therefore

```text
P
<= 11S + 18B + 4BB + 2SB - 4T + 2U + J
 = 11S + 22B - 6T + 2U + J
<= 11S + 22B + 2
<= 11n + 2.
```

The penultimate inequality separates three cases. If `U = 1`, then `B = T =
J = 0`, so the correction is two. If `J = 1`, then `T = 2`, so the correction
is `-11`. Otherwise the correction is nonpositive.

A terminal cyclic block has potential ten. If every nonterminal permutation
admitted a paying macro, telescoping would give at most

```text
floor((11n - 8) / 10)
```

macro flips. A one-run cyclic permutation can be converted to the identity in
at most four additional prefix reversals. Complete arbitrary-`n` coverage would
therefore prove

```text
f(n) <= floor((11n - 8) / 10) + 4 = 11n/10 + O(1).
```

That leading coefficient is below both the published `18/11` general upper
bound and the earlier candidates in this repository. It remains above the
`15/14` general lower bound.

## Exact finite result

`src/potential_frontier.cpp` performs exact dynamic programming on the complete
prefix-reversal graph, quotiented only by rotations and reflections of the
target cycle. The potential is invariant under those symmetries. The scanner
checks every prefix reversal, including flips that break existing blocks.

The candidate covers every permutation through `n = 12`. At `n = 12`, the
quotient contains 19,958,400 exact orbits representing all 479,001,600
permutations. Every nonterminal orbit has a paying macro of depth at most 12.

| `n` | exact orbits | represented permutations | first covering depth |
| ---: | ---: | ---: | ---: |
| 4 | 3 | 24 | 1 |
| 5 | 12 | 120 | 4 |
| 6 | 60 | 720 | 5 |
| 7 | 360 | 5,040 | 6 |
| 8 | 2,520 | 40,320 | 8 |
| 9 | 20,160 | 362,880 | 9 |
| 10 | 181,440 | 3,628,800 | 10 |
| 11 | 1,814,400 | 39,916,800 | 11 |
| 12 | 19,958,400 | 479,001,600 | 12 |

The machine-readable table is `data/potential_frontier_exact.tsv`.
`src/check_potential_frontier.py` independently reproduces the unquotiented
result through `n = 9`, exhaustively checks all target-cycle rotations and
reflections through `n = 8`, and cross-checks the quotient scanner on 40
unrelated coefficient vectors through `n = 7`.

## Abstract block-length stress result

`src/compact_potential_frontier.cpp` tests fixed multisets of already formed
block lengths. It enumerates every order and orientation and permits every
prefix flip that does not cut a currently joined run. This is a narrower move
model than ordinary pancake sorting, but it reaches total sizes beyond the
`n!` concrete scanner.

The deterministic, parallel and shardable stress suite in
`src/run_potential_stress.py` was reproduced from scratch on all 1,115
block-length multisets with:

- up to ten atomic blocks;
- up to 48 pancakes;
- up to 3,628,800 exact abstract states per multiset;
- exhaustive multisets of up to six blocks with lengths from one through six;
- homogeneous families, all-singleton families through ten runs, and seeded
  seven- and eight-block stress systems.

No case failed by depth 32. The retained summary is
`data/potential_frontier_stress.json`. The runner partitions the ordered suite
by index modulo the shard count, so 16 shards cover all 1,115 patterns exactly
once. The retained validation also includes regeneration of the complete
`n <= 12` table and runs both C++ state representations under AddressSanitizer
and UndefinedBehaviorSanitizer.

## Uniform hard-chain macro

For the parameterized family

```text
(1,2,2r,2r+1,2r-2,2r-1,...,4,5,3),  r >= 4,
```

the six-flip macro

```text
2, n-3, n, 3, 2, n-2
```

pays uniformly. Before the macro its feature vector is

```text
(S,B,H,T,J,U,SS,SB,BB) = (1,r,r-1,1,0,0,0,1,r-1),
```

so `P_before = 22r + 5`. At `r = 4`, the after-vector is

```text
(0,2,0,2,1,0,0,0,1),
```

with potential 30 and drop 63. For every `r >= 5`, the after-vector is

```text
(0,r-2,r-4,2,0,0,0,0,r-3),
```

with `P_after = 22r - 59` and drop 64. Both drops cover the six-flip cost
60. The independent checker verifies the exact vectors through `r = 128`; the
formulas above establish the calculation for the whole parameterized family.

## Why this is the current frontier

The natural next rung keeps the same structural features but uses

```text
P' = 12S + 20B + 3H + 2SB + BB - 4T + 2U + J
```

at cost 11. Its envelope is `12n + O(1)`, corresponding to `12/11`. Exact
search through depth 30 leaves 19 unresolved target-dihedral orbits at `n =
11`, each with deficit one. The result is retained in
`data/potential_frontier_next_rung.csv`.

Thus `11/10` is the strongest recorded rung in this experiment that survives
both complete `n <= 12` search and the abstract block-length suite. The tested
`12/11` scaling cannot be rescued by more search depth on that fixed potential.
This does not prove that `11/10` is optimal over every coefficient assignment in
the feature family; a different bounded credit, structural invariant or
repeatable macro could still improve it.

## Proof status

The following statements are verified:

1. The envelope `P <= 11n + 2`.
2. Complete finite coverage through `n = 12`.
3. Independent unquotiented coverage through `n = 9`, plus exhaustive symmetry
   and randomized coefficient-parity checks.
4. Zero failures in the 1,115-case block-length stress suite.
5. A uniform paying macro for the recorded hard-chain family.
6. A concrete 19-orbit obstruction set for the next `12/11` rung.

What is not yet proved is the universal coverage statement:

> Every nonterminal permutation, for arbitrary `n`, admits a paying macro under
> `P`.

Until that statement is closed by a finite structural case system or a direct
constructive argument, `11/10` is a computationally supported candidate rather
than a new published upper bound.

## Reproduction

```sh
c++ -std=c++20 -O3 -DNDEBUG -march=native -fopenmp \
    src/potential_frontier.cpp -o potential_frontier
c++ -std=c++20 -O3 -DNDEBUG -march=native -fopenmp \
    src/compact_potential_frontier.cpp -o compact_potential_frontier

python3 src/check_potential_frontier.py --binary ./potential_frontier
python3 src/run_potential_exact.py --binary ./potential_frontier \
    --out data/potential_frontier_exact.tsv
python3 src/run_potential_stress.py --binary ./compact_potential_frontier \
    --out data/potential_frontier_stress.json

# The full suite can be split deterministically across workers.
for shard in $(seq 0 15); do
  python3 src/run_potential_stress.py --binary ./compact_potential_frontier \
    --shard "$shard:16" --out "stress-$shard.json" &
done
wait
```

The `n = 12` concrete scan needs roughly 1.4 GB of memory on the machine used
for this snapshot. The full stress suite is much smaller per case and can be
run concurrently or sharded by stable block-length index.

## Validation matrix

The retained package was rechecked with:

- strict GCC builds with `-Wall -Wextra -Wpedantic -Wconversion -Wshadow -Werror` and independent Clang builds with `-Wall -Wextra -Wpedantic -Wshadow -Werror`;
- serial and OpenMP output comparisons;
- AddressSanitizer and UndefinedBehaviorSanitizer smoke runs;
- exhaustive target-symmetry checks through `n = 8`;
- independent direct dynamic programming through all `9!` permutations;
- complete target-dihedral scans through `n = 12`;
- all 1,115 compact stress systems through depth 32; and
- the `12/11` obstruction scan through depth 30.

The full validation consists of the concrete table and all 1,115 compact
systems in sixteen exact shards, followed by a check that the shard indices form
a disjoint complete partition. These checks are run manually.
