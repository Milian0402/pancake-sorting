# Sound feature-potential laboratory

This branch now separates three claims that were previously easy to conflate:

1. a potential has the right `13/8` envelope;
2. a symbolic search finds a path under that potential;
3. the path is valid for every concrete filling of every symbolic gap.

Only paths passing all three layers are retained. The full arbitrary-`n` tree
is still open, so this is not yet a `13/8` theorem.

## Strongest sound end-aware candidate

For a concrete partition into cyclic runs, let

- `S` be the number of singleton parts;
- `B` be the number of nonsingleton parts;
- `T` be the number of stack ends occupied by nonsingleton parts, so
  `T in {0,1,2}`.

The default feature potential is

```text
Phi = 13 S + 26 B - 2 T
```

and a flip costs `8`.

The coefficient envelope is immediate. Every nonsingleton part contains at
least two pancakes, hence

```text
S + 2 B <= n
Phi <= 13 S + 26 B <= 13 n.
```

A terminal one-run cyclic permutation has `B=1` and `T=2`, so `Phi=22`.
If a closed tree supplied a paying macro at every nonterminal leaf, the macro
phase would use at most

```text
(13 n - 22) / 8
```

flips. The cyclic rotation/reversal correction in `CYCLIC_PROOF.md` costs at
most four more, giving

```text
f(n) <= 13 n / 8 + 5 / 4.
```

That conclusion is conditional on tree closure. The present tree is not closed.

## Why the abstraction is sound

After the first flip, a symbolic token need not remain a maximal concrete run.
It can instead be treated as one part of a partition of a larger run. This is
conservative:

- two singleton parts have base weight `26`, equal to one block;
- a singleton plus a block has weight `39`, above one block's `26`;
- two blocks have weight `52`, above one block's `26`.

If a partition part known to be a block occupies an end, the concrete maximal
run at that end is also a block. If an end singleton accidentally joins another
part, the concrete state receives an additional end credit. Therefore the
partition potential is an upper bound on the concrete potential. Ignoring an
undeclared accidental merge cannot make a certificate easier.

Runs hidden inside a gap retain their base contribution under reversal and
reordering unless an extra merge occurs, which again only helps. The difficult
term is `T`: the same gap can move to an end and reverse, so its initial and
final endpoint types are correlated.

`verify_gap_end_certificates.py` handles that term independently. Each relevant
gap is checked as

```text
empty, SS, SB, BS, or BB,
```

while preserving gap identity and orientation through every flip. A candidate
is accepted only if its worst assignment has nonnegative slack.

## A caught false positive

The three-flip macro on

```text
0,1 ; gap ; 2,3 ; gap
edge 0-3
path 1,3,2
```

has worst-case end change `-1`. It is exactly paying with end credit `2`, but
fails by one unit with end credit `3`. The regression test records both facts.
This is why the earlier, larger end-credit experiment is not used as evidence.

## Verified fixed-corpus result

The previous `(13,18,8)` experiment produced two exact-rejection corpora. On
those fixed files, the new candidate generator and the independent gap verifier
report:

| corpus | cases | candidate passes | independently verified | minimum slack | generated states |
| --- | ---: | ---: | ---: | ---: | ---: |
| old round 5 exact frontier | 738 | 738 | 738 | 0 | 1,277,413 |
| old round 6 exact frontier | 8,223 | 8,223 | 8,223 | 0 | 27,170,495 |

These numbers show that the stronger potential removes the old local
obstructions. They do not prove closure because changing the potential changes
which parents are expanded.

## Regenerated sound tree

Regenerating from the universal cyclic roots and accepting only independently
verified paths gives the current bounded regression:

| round | frontier | terminal | verified | unresolved | rejected optimistic paths |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 0 | 2 | 0 | 0 | 2 | 0 |
| 1 | 7 | 1 | 4 | 2 | 0 |
| 2 | 9 | 0 | 6 | 3 | 0 |
| 3 | 30 | 0 | 20 | 10 | 0 |
| 4 | 130 | 0 | 68 | 62 | 4 |

The four rejected paths at round four are useful: the candidate search is
intentionally independent and optimistic, while the verifier is authoritative.
The remaining frontier is now a reproducible obstruction set for richer local
features or an amortized debt invariant.

## Commands

```sh
c++ -std=c++20 -O3 -DNDEBUG -march=native \
  src/end_potential_exact.cpp -o end_potential_exact

python src/run_feature_tree.py \
  --search ./end_potential_exact \
  --out feature-tree \
  --rounds 4 \
  --allow-open

python src/verify_gap_end_certificates.py \
  feature-tree/round_4_search.tsv \
  feature-tree/round_4_candidates.tsv \
  --end-credit 2
```

The last direct verifier command checks every candidate marked `pass`; the tree
driver additionally turns any rejected candidate back into an unresolved leaf.

## Frozen compound-transition phase

Further endpoint-tree expansion is superseded by `PROOF_STATUS.md`. The sound
62-case frontier compresses to five graph topologies. A bounded whole-token
search found 1,077 independently replayed depth-three transition instances, but
32 states remain trapped in negative transition components; 1,358 exact
depth-four additions do not change that set. This only rules out the regenerated
bounded corpus. The most useful next experiments are block-interior or
parameterized chain macros, discharged with the action/outcome credit certificate
machinery.
