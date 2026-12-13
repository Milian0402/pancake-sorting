# Second pass, 2026-11-10: the record as one finite lemma, and why brute force does not reach it

**Status: no new upper bound.** `18n/11` stands. This folder proves a reduction, settles which
form of the "missing lemma" of `research/2026-11-10/README.md` can be true, and measures how far
an exhaustive proof of it is from feasible. Nothing here is a proof of a better general bound.

Notation: stack top first. Two stack neighbours are *adjacent* if their values differ by 1. A
*single* is adjacent to neither stack neighbour, a *block* is a maximal group of at least two
consecutive positions each adjacent to the next. `S`, `K` count singles and blocks,
`Phi = 18 S + 24 K`. Units are 1/11 of a flip, so a flip costs 11.

## 1. What is proved here

### 1.1 The record follows from a local statement about clean regions

**Black box (2009).** There is a constant `C0` with `d(sigma) <= Phi(sigma)/11 + C0` for every
stack `sigma`. (This is how the published bound is proved: every macro of the case tree pays for
its flips with the drop of `Phi`. See `PUBLISHED_18_11.md` and `AUDIT.md`.)

A flip is a *glue* if it creates an adjacency and cuts none. A glue lowers `Phi` by 12
(single onto single), 18 (single and block) or 24 (block onto block), so it is worth `+1`, `+7`
or `+13` after paying for itself. A flip that creates and cuts nothing is *wasted* and is worth
`-11`. A *chain* is a sequence of glues; its *value* is the sum of these numbers.

`G(sigma)` is the graph on the pancakes whose edges join value neighbours and stack neighbours.
A pancake `y` is *R-clean* if every pancake within distance `R` of `y` in `G(sigma)` is a single
with both value neighbours present, and none of them is the top pancake or a value neighbour of
the top pancake. A *restart at* `y'` is the flip of the prefix that ends at `y'`.

**Statement H(R, L).** In every stack, for every R-clean pancake `y`, there is a pancake `y'`
within distance `R - 1` of `y` such that, after the restart at `y'`, some chain of at most `L`
glues has value at least 12.

**Theorem (reduction).** If H(R, L) holds for some `R`, `L`, then
`f(n) <= (18/11 - delta) n + C` with `delta = 1 / (88 * 3^R * L)`.

*Proof.* Let `beta = 2 * 3^R`; a ball of radius `R` in a graph of degree at most 4 has at most
`beta` pancakes. Fix a stack with `S` singles.

If `S <= (1 - 1/(2 beta)) n`, then `Phi <= 18 S + 12 (n - S) <= 18 n - 3 n / beta`, and the
black box already gives `d <= 18n/11 - 3n/(11 beta) + C0`.

Otherwise play rounds. A round picks an R-clean pancake `y`, restarts at the `y'` of H and plays
its chain. The restart cuts nothing because `y'` is a single, and creates nothing because the
pancake below `y'` lies in the ball and is therefore not a value neighbour of the top; so it is a
wasted flip and the round is worth at least `-11 + 12 = +1`. A round turns at most `2L` singles
into block members. Call a pancake *dirty* if it is not a single, has value 1 or `n`, or is the
top or a value neighbour of the top. After `m` rounds there are at most
`n/(2 beta) + 5 + 2 L m` dirty pancakes, and a pancake fails to be R-clean only if a dirty pancake
lies in its ball, so at most `beta (n/(2 beta) + 5 + 2 L m)` pancakes are not R-clean. While this
is below `n` another round exists; that allows `m >= n/(4 beta L) - 4` rounds. Their flips
`t` and the drop of `Phi` satisfy `11 t <= Phi(start) - Phi(end) - m`, so by the black box
`d <= t + Phi(end)/11 + C0 <= 18n/11 - m/11 + C0`. QED

So an improvement of the constant, however small, is a statement about one bounded neighbourhood
in which every pancake is a single. H is a finite statement for fixed `R`, `L`: whether it holds
depends only on the values and the relative order of the at most `beta` pancakes of a ball,
and on where the old top lands.

### 1.2 The simplest form of H is false, and the reason is the old top

`research/2026-11-10` asked for H with `y' = y`: every restart in a clean region pays.

- **False once the old top is taken into account.** After the restart, the old top of the stack
  sits directly above the pancake that was below `y`. If a chain glues onto that pancake, the old
  top (a stuck block, in the rounds above) returns and the chain is dead. The pattern

  ```text
  before the restart:  # ... 2 5 ... 0 3 6 [1] 4 ...        (# = old top, restart at 1)
  after the restart:   1 6 3 0 ... 5 2 ... # 4 ...
  ```

  has best chain value 3: `1->0, 3->2, 5->6` and then the top block `[1 0]` faces the bottom end
  of `[3 2]`; the other lines need 4, which lies under `#`. Three is the exact minimum: the
  symbolic search of section 2 proves that every restart in a clean region has a chain worth at
  least 3 (2,369 cases) and finds four patterns worth exactly 3 (two up to reflecting the
  values). A brute-force check over all
  closed tiles of up to 11 values agrees (`src/tiledirt.c`).
- **Without the old top no counterexample is known for a piece of a large stack**, but the margin
  shrinks fast. Among closed tiles (`m` consecutive values in `m` consecutive positions, restart
  point on top, chains that leave the tile count as escaped), the least best chain value is

  | m | 9 | 10 | 11 | 12 | 13 | 14 |
  | --- | --- | --- | --- | --- | --- | --- |
  | least best chain | 37 | 31 | 25 | 18 | 13 | 12 |
  | tiles | 47,622 | 479,306 | 5,296,790 | 63,779,034 | 831,283,558 | 11,661,506,218 |

  No tile of up to 14 values traps a chain below 12 (the earlier note had 10), but at 14 the
  weakest tile, `10 0 5 8 12 6 9 3 1 4 11 7 2 13`, sits exactly on the threshold.
- **In the wrap-around model** (values mod `n`, the whole stack, restart point on top) every
  stack of up to 14 pancakes has a chain worth at least 12 (713,446,354 stacks at 14), with
  equality at 11, 12 and 13. At 15 pancakes 22 of 10,116,776,306 stacks fail, with best chain 7
  or 11 (`data/cyclic15_bad_views.txt`). In each of the 22 every other restart point pays.
  These use the wrap-around, so they are a warning about the trend, not pieces of large stacks.

So the statement worth proving is H with a free choice of `y'`: *some* restart near `y` pays.

### 1.3 A small proved case

Without the old top, every clean restart has a chain worth at least 5. This is an exhaustive
symbolic proof (50,434,611 cases, section 2), valid for stacks of every size.

## 2. The symbolic search, and the wall

`src/badviews.cpp` plays the adversary game for H with `y' = y`. The stack is revealed lazily:
the player asks where a value neighbour is, or what lies directly above a pancake, and the
adversary answers with a tracked pancake, a fresh one, or the old top. Every answer set is
exhaustive, so "no bad view" at target `U` proves that every clean restart has a chain worth at
least `U`, for all `n`.

| target U | old top allowed | cases | bad views |
| --- | --- | --- | --- |
| 3 | no | 49 | 0 |
| 4 | no | 975 | 0 |
| 5 | no | 50,434,611 | 0 |
| 3 | yes | 2,369 | 0 |
| 4 | yes | 9,636,633 | 4 |

The search commits to the position of every revealed pancake, which multiplies cases that the
player cannot tell apart. Counting only cases that differ in what the player has seen
(`src/badviews_count.cpp`) gives 28, 319 and 507,497 at targets 3, 4 and 5. The growth is in the
problem, not in the encoding: the adversary can end each chain in many ways, and the player has
to look at every alternative. H needs target 12, with a choice of restart point on top of that.
A tree search of this kind will not get there.

## 3. What this changes

- The record is equivalent, up to the size of `delta`, to a finite pattern statement (1.1).
  There is no recurrence to control and no adversary with memory: the region is clean, and every
  round is independent of the others by counting.
- The restart point cannot be arbitrary (1.2). A proof has to choose it, or has to neutralise the
  old top.
- The numbers that make it hard are `+1` for a pair and `-11` for the restart: a chain has to be
  twelve pairs long, or contain two single-and-block glues. Two ways to lower that bar were
  checked and do not work as they stand:
  - *Lift a block and attach it* (a wasted flip and a single-and-block glue, `-4` in total)
    instead of a bare restart. The chain then only needs 5, which section 1.3 proves in a clean
    region. But the pancake the block attaches to is a value neighbour of the block, so the
    region is never clean: it contains everything the earlier round built there.
  - *Hand over to the two-flips-per-run bound* (Theorem R of `notebook/two-pairings.md`)
    instead of the 2009 bound. Then every glue is worth a full flip and a restart with two glues
    already pays, but the total needed is `4n/11` instead of anything positive, so the rounds
    cannot stay in clean regions.
- What would work: a search that learns from each dead chain which few facts killed it and reuses
  that across branches (clause learning), run on H with a free restart point; or a hand argument
  that a bad view forces a good one next to it. The data says bad views are rare and rigid: 22 in
  ten billion at 15 pancakes, never two in one stack.

## 4. Runs still open when this was written

- Whether a closed tile of 15 values traps a chain (`tiletrap2 15 f`, about 1.7e11 tiles, a few
  hours on 15 cores). The trend in 1.2 suggests 15 or 16 is where the first trap without the old
  top appears; that would make "every restart pays" false in every form.

## 5. Reproduce

```bash
cd research/2026-11-10-chain-lemma/src
cc -O2 -o chainmin chainmin.c && ./chainmin 13 5                  # wrap-around model, every stack of 13
for s in $(seq 2 13); do ./chainmin 15 5 12 $s & done; wait        # the 22 stacks at 15 (about 40 core minutes)
cc -O2 -o restarts restarts.c && head -1 ../data/cyclic15_bad_views.txt | ./restarts 12   # the other restart points pay
cc -O2 -o tiletrap2 tiletrap2.c && seq 0 12 | xargs -P 12 -I{} ./tiletrap2 13 {} 0 40      # closed tiles of 13
cc -O2 -o tiledirt tiledirt.c && ./tiledirt 7                      # the pattern worth 3, by brute force
c++ -O2 -std=c++17 -o badviews badviews.cpp
./badviews 5 0 nobot                                               # every clean restart has a chain >= 5 (about 3 minutes)
./badviews 3 0 && ./badviews 4 4                                   # with the old top: >= 3 always, four patterns at 3
python3 chaintree.py 1 6 3 0 5 2 4                                 # all chains of a small stack (no old top)
```

`tests/test_chain_lemma.py` reruns the small cases and replays the explicit patterns with a
separate Python implementation.
