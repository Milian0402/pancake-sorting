# Independent pass, 2026-11-10: hard families, pair-up worst case, one missing lemma

**Status: no new upper bound.** `18n/11` stands. This folder records exact computations
and a reduction; nothing here is a proof of a better general bound.

Stack notation: top first, values 1..n, plate n+1 below. `b` = breakpoints (pairs of
stack neighbours that are not consecutive values, plate included). Every flip removes at
most one breakpoint, so `d >= b`. Waste = `d - b`.

## Not achieved

No upper bound below `18n/11` for general stacks. The published record stands.

## New exact values (computer-verified, two independent solvers where noted)

Family S_k: k shifted copies of `1 3 5 2 4` (n = 5k).

| k | n | exact d | waste | published lower bound for f(n), floor((15n+9)/14) |
| --- | --- | --- | --- | --- |
| 2 | 10 | 11 | 1 | 11 |
| 4 | 20 | 22 | 2 | 22 |
| 6 | 30 | 33 | 3 | 32 |
| 7 | 35 | 38 | 3 | 38 |
| 8 | 40 | 44 | 4 | 43 |

So `d(S_k) = 5k + floor(k/2)` for k <= 8, i.e. `11n/10` at even k.
Upper side for every k: `src/family_word.py` gives an explicit word of length
`floor(11k/2)`, replayed for k = 1..400.

Family T_k: k shifted copies of `1 4 7 2 5 8 3 6` (n = 8k).

| k | n | exact d | published lower bound |
| --- | --- | --- | --- |
| 3 | 24 | 27 | 26 |
| 4 | 32 | 36 | 34 |
| 5 | 40 | 44 | 43 |

Consequences: `f(24) >= 27`, `f(30) >= 33`, `f(32) >= 36`, `f(40) >= 44`.

Heydari-Sudborough stack (copies of `1 7 5 3 6 4 2`): exact d = 8, 16, 24, 31, 39 at
n = 7, 14, 21, 28, 35, and d >= 46 at n = 42. Amano's published bound is
`15n/14 + 2` (32 at n = 28).

## Structure found

- In S_k the largest number of adjacencies reachable with w wasted flips is exactly
  `10w + 5` (checked w <= 2 at n = 60, w <= 3 at n = 40). T_k gives `10w + 4`.
- Among all gadgets of size <= 8 and all "step t mod s" stacks with s <= 16 that the
  search could resolve, none gains fewer than 10 adjacencies per wasted flip.
- Direct sums of the hardest 6-stacks cost one wasted flip in total; of the hardest
  11-stacks about one per two copies. Small hard stacks are mostly boundary effects.
- `floor((9n+5)/8)` equals f(n) for every n from 6 to 19.

## Proved here (short argument)

Sealing lemma. Let m be a value such that all values <= m lie above all values > m,
m is the lowest of the upper group, and m, m+1 are not neighbours. Then no sequence of
adjacency-creating flips can ever make m and m+1 neighbours: the top stays in the upper
group, every such flip cuts strictly inside the upper group, so m never moves and never
reaches the top. In S_k this holds at m = 5j+1 for every j >= 1, so each of these k-1
adjacencies needs an earlier wasted flip. What is missing for `f(n) >= 11n/10` is that
one wasted flip can unseal at most two of them.

## A fast sorter without a guarantee

`src/chain.c` glues whenever it can and, when stuck, plays the wasted flip that is followed
by the longest chain of glues (depth 12). It sorts S_k in exactly `11n/10` and the repo's
stored attack stacks of 120 to 200 pancakes in `0.99n` to `1.10n` (the players they were
grown against need up to `1.8n`). Stacks grown against it (`src/attack_chain.c`) push it
to about `1.37n` at 40 pancakes, so it proves nothing.

## Repo check

All 16 stored attack stacks of size <= 60 in `data/unit_game` have exact waste 0 or 1
(for example `myopic-annealed-n40`: optimum 38 flips, the repo's players need 44 to 66).

## Upper-bound attempt (second pass): what is settled and what is missing

Still no proof below `18n/11`.

Settled by exhaustive computation:

- Pair-up problem (fix partner pairs, make every pair adjacent, formed pairs inert):
  worst case is exactly `n/2 + floor(n/6)` flips for every even n from 6 to 16
  (`src/pairup.c`, BFS over all `(n-1)!!` matchings). Worst diagrams are copies of
  `a b c a c b`.
- The two natural pairings `(0,1),(2,3),..` and `(1,2),(3,4),..` can be worst-case at the
  same time for n = 8, 10, 12, 14 (`src/twopair.c`).
- So "pair everything, then merge blocks at 2 flips each" cannot beat `5n/3`. Any
  record needs merges cheaper than 2 flips on average, or single-into-block moves.
- No closed tile of at most 10 consecutive values traps a glue chain: from its top a
  chain either leaves the tile or collects published slack of at least 31
  (`src/tiletrap.c`).

Reduction that would give a rigorous (tiny) improvement:

- Black box: the 2009 proof gives `d(stack) <= (18 S + 24 K)/11 + C` for every stack
  with S singles and K blocks. In units of 1/11 flip, a flip costs 11, a single-single
  glue pays 12, single-block 18, block-block 24.
- Missing lemma: from a single whose surroundings contain no block, one restart flip
  followed by glues only always collects at least 12 units of surplus. Repeating this a
  linear number of times and then running the 2009 algorithm would give
  `(18/11 - eps) n` with a very small eps.
- The lemma holds trivially when the surroundings are tree-like (12 pair glues in a
  row), and when they are an interval of 7 to 19 consecutive values in consecutive
  positions (sort the window optimally). The general case is unproven; annealing found
  no counterexample.

Players, measured under hill climbing and annealing (not proofs):

- `src/hybrid3.c`, two-step lookahead over "glue now" and "one waste then glue"
  anywhere in the stack: worst found `1.29n` at n = 24, `1.28n` at n = 32.
- `src/phase1.c`, restart only when the best glue run after it pays for the restart:
  `1.03n` to `1.10n` on random stacks up to n = 300 and on the repo's attack stacks.

## Reproduce

```bash
cc -O3 -o ida src/ida.c && cc -O3 -o pida src/pida.c -lpthread
python3 src/fam.py "1 3 5 2 4" 6 6 | ./ida 5 24
python3 src/fam.py "1 4 7 2 5 8 3 6" 4 3 | ./pida 0 6 26 16
python3 src/family_word.py 400

cc -O3 -o pairup src/pairup.c -lpthread && ./pairup 16 8 3      # pair-up worst case
cc -O3 -o twopair src/twopair.c -lpthread && ./twopair 14 12    # both pairings worst at once
cc -O3 -o tiletrap src/tiletrap.c && ./tiletrap 10              # no closed-tile trap
cc -O3 -o hybrid3 src/hybrid3.c -lm && ./hybrid3 24 2 40000 1 1 0.6   # attack the lookahead player
cc -O3 -o phase1 src/phase1.c && ./phase1 300 10 3 2            # restart-when-it-pays player
```
