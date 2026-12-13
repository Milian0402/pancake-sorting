# Hunter cells: the corrected local kernel

Status: **no new arbitrary-size upper bound is claimed here.** The best proved
prefix-only bound remains `18n/11 + O(1)`.

This note consolidates the strongest results that survive the correction to
Hunter's paired cyclic equivalence. An earlier version proposed extension and
composition lemmas as the remaining proof. Exact checks now refute both lemmas
as stated.

## 1. Correct object

For even `n`, partners are

```text
(0,1), (2,3), ..., (n-2,n-1).
```

A pancake is free when its partner is outside its maximal cyclic
target-adjacency run. A Hunter block is a partner-covered run. The potential is

```text
nu = 3S/2 + 2B.
```

The terminal set for this phase is every one-cyclic-run state, not only the
identity. The correction and withdrawn claims are documented in
`notebook/hunter-potential-correction.md`.

## 2. Directed no-splitting audit

`src/hunter_cells.py` also studies the directed graph in which a prefix cut is
legal only when it does not pass through a Hunter block core in the source
state. Reverse BFS is therefore directed: a candidate predecessor is generated
by the involutive flip, then legality is checked in that predecessor.

For every state through `n=8`,

```text
d_ns(pi) <= nu(pi) - 2.
```

Every checked nonterminal state satisfies the stronger

```text
d_ns(pi) <= nu(pi) - 3.
```

| n | states | maximum `d_ns` | nonterminal frontier |
| ---: | ---: | ---: | ---: |
| 2 | 2 | 0 | 0 |
| 4 | 24 | 2 | 8 |
| 6 | 720 | 5 | 54 |
| 8 | 40,320 | 8 | 232 |

This is stronger finite evidence than unrestricted shortest paths because every
retained move respects the intended block calculus. It remains finite evidence.

## 3. One-free-pair reduction

### Lemma

If exactly one partner pair is free, there is a sequence of at most two legal
prefix reversals after which no pancake is free.

### Construction

Choose one free endpoint `x`.

1. If `x` is not already on top, reverse the prefix ending at `x`. Because `x`
   lies outside every block core, the cut is legal.
2. Recompute the Hunter decomposition. The first flip may already have joined
   the two cyclic runs containing `x` and its partner. If so, stop.
3. Otherwise reverse the prefix ending immediately before the partner of `x`.
   The partner is still free, so this cut is also outside every block core.

The second flip places the two partner endpoints in one cyclic run. No original
block is split, `S` becomes zero, and the number of blocks increases by at most
one.

The early-stop clause is load-bearing. An earlier version incorrectly insisted
on physical adjacency even when the first reversal had already made the state
all-block.

The construction has been replayed exhaustively on every one-free-pair state
through `n=8`:

| n | states | one flip | two flips |
| ---: | ---: | ---: | ---: |
| 4 | 4 | 4 | 0 |
| 6 | 138 | 96 | 42 |
| 8 | 2,296 | 1,160 | 1,136 |

## 4. Exact whole-cycle two-pair model

Consider a finite model containing:

- `q` intact signed target intervals;
- two split partner pairs `Q=(q,q')` and `X=(x,x')`;
- a designated interval `A` on top.

A move reverses a prefix of whole atoms and toggles the orientation of every
signed interval in that prefix. The target accepts every cyclic rotation and
reversed rotation of the complete target. Because cuts are at atom boundaries,
every certificate lifts to arbitrary positive even physical lengths when this
model is the whole stack.

For every target-cycle placement of `Q` and `X`, exact BFS covers every physical
atom order and every orientation of the `q` intervals. The start set is filtered
to states where `A` is on top and Hunter's counts are exactly `S=4, B=q`; this
excludes arrangements where a nominally split pair is already joined or two
existing intervals have already fused.

| existing blocks `q` | target placements | complete states per placement | valid `A`-top starts | exact worst |
| ---: | ---: | ---: | ---: | ---: |
| 1 | 1 | 240 | 16 | 4 |
| 2 | 3 | 2,880 | 184-192 | 6 |
| 3 | 6 | 40,320 | 2,408-2,592 | 8 |
| 4 | 10 | 645,120 | varies | 10 |
| 5 | 15 | 11,612,160 | varies | 11-12 |

Thus, through five existing blocks, the maximum satisfies

```text
D_cycle(q,2) = 2q + 2.
```

The available Hunter-potential drop from `q` blocks and four free pancakes to
one terminal block is

```text
(2q + 6) - 2 = 2q + 4.
```

Every checked whole-cycle model therefore has two flips of slack. The retained
catalog in `data/hunter_two_pair_cells.tsv` stores a worst witness and an exact
cut sequence for every target placement through `q=3`. These are complete
signed-atom searches, not three hand-selected examples.

## 5. Why this is not a local cell

The cyclic terminal test treats the selected atoms as the entire target cycle.
It can rotate or reverse the whole target and does not preserve an entry/exit
interface for embedding the sequence in a larger stack.

With a fixed target path instead, the exact worst costs are:

| existing blocks `q` | fixed-path worst by placement |
| ---: | --- |
| 1 | 5 |
| 2 | 7, 7, 8 |
| 3 | 9, 9, 10, 9, 10, 10 |

Requiring the designated block `A` to remain on top gives exact maxima
`5,8,9,11` for `q=1,2,3,4`. These costs use or exceed the two units of slack
that the proposed composition needed for boundary work.

The difficulty is global addressability. In a general mixed state, material
belonging to other cells may lie between the atoms used by a certificate.
Silently deleting those spectators would redirect later cuts. A proof must
transport them as whole objects and preserve a certified active endpoint.

## 6. Refuted shortcut and replacement obligations

The following two statements appeared in the earlier draft. Neither is a valid
remaining lemma.

### Extension lemma

The same-`A` active interface is algebraically incompatible with a nontrivial
two-flip extension. After a first cut of length `k>1`, `A` is at position `k`;
the only second cut that returns it to the top is another length-`k` reversal,
which undoes the first.

A first inductive obstruction also occurs at `q=4`. For target
`A-Q-X-B1-B2-B3`, the valid state

```text
A+,B1-,q,B3-,q',x,B2-,x'
```

has exact distance `6`. Deleting `B1` gives the only valid `q=3` projection,
which has exact distance `3`; deleting either other block leaves the induction
domain. The per-state extension overhead is therefore at least three.

### Composition lemma

For state

```text
0 1 3 5 2 7 4 6
```

an exhaustive search of all 10,080 reachable no-block-splitting states finds no
paying active-top exit that removes exactly two of its three free pairs, even
under a relaxed exit predicate. A four-flip path can remove all three pairs.

A replacement theorem must therefore define:

1. a fixed target-path entry and exit contract;
2. when the active endpoint may transfer to another block;
3. whether retirement means at least two pairs and how incidental pairs are
   charged;
4. exterior-object custody and disjoint target arcs;
5. arbitrary-state coverage, re-anchoring cost, residue handling, and a
   strictly decreasing recursive measure.

The checked scalar whole-cycle bound does not supply these properties.

## 7. Reproduction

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

The retained tables are:

- `data/hunter_nosplit_exact.tsv`
- `data/hunter_two_pair_cells.tsv`

## 8. Referee status

Proved or exhaustively checked here:

- the corrected Hunter decomposition used by the checks;
- directed no-splitting reachability and potential inequality through `n=8`;
- the one-free-pair construction through every state at `n<=8`;
- complete whole-cycle two-pair signed-atom models through `q=5`, with
  arbitrary block lengths.

Not proved:

- a composable target-path cell contract;
- arbitrary-state composition and accounting;
- any coefficient below `18/11`.

The next mathematical attack should target a transferable entry/exit contract
or an at-least-two-pair accounting theorem. The same-active two-flip extension
should not be used again.
