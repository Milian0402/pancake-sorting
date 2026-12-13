# Two pairings: the adversary has to beat both

**Status.** No new upper bound is claimed. This note proves that Hunter's
partner matching is bookkeeping (any play can be scored by its runs alone), so
every stack can be played under either of the two matchings of the target
cycle and the better word kept. It then records a large experimental effect:
the repository's adversaries push single-matching players to `0.17` to `0.9`
extra flips per pair, but push the better of the two matchings to at most `+2`
(and never above 0 beyond 68 pancakes), and even the *sum* of the two debts to
at most `+4`. A player that scores runs directly, with no matching at all,
is stronger still. One negative result (batching chains) closes the note.

Notation as in `notebook/idle-flips-and-bail-out.md`: values `0..n-1` on the
target cycle, `nu = 3F + 2B`, debt = flips minus the drop of `nu`.

## 1. The run bound (proved)

A *run* is a maximal stack segment of target-adjacent values (cyclic target).
Write `r(pi)` for the number of runs.

**Theorem R.** For every stack `pi`, every sequence of prefix reversals and
every `t`, if `pi_t` is the stack after the first `t` of them,

```text
f(pi) <= t + 2 r(pi_t) + 4.
```

*Proof.* The runs of `pi_t` are cyclic target intervals that partition the
cycle; cut the cycle at a boundary between two of them and read the runs as a
signed word of `r` atoms (a run of one value gets either sign). Theorem 2.1 of
`notebook/record-proof.md` sorts it into one cyclic run with at most `2r`
flips, never cutting inside an atom, and its proof never uses the length of an
atom (the observation behind Theorem B of the bail-out note). At most 4 more
flips finish (Hunter's Lemma 2.2). QED.

Theorem R is the bail-out theorem with free units replaced by runs, so it is
never weaker: a unit configuration has at least as many units as the stack
has runs. At the end of a unit-game play no value is free, the blocks are the
runs, and `t + 2r = nu_0 + d`, which is Theorem 1 of the reduction note. In
between, the score `t + 2r` charges nothing to the matching: a flip that glues
the old top value onto a target neighbour sitting at the top of its run lowers
`r` by one, whichever neighbour it is. In these terms a record is the
statement that some play reaches, at some moment, `t + 2r <= (18/11 - eps) n`;
since every flip lowers `r` by at most one, this is the classical count of
non-gluing flips (at most `7` per `11` glues if the play runs to one run),
with Theorem 2.1 as a way to stop early at one non-gluing flip per glue.

**Corollary R.1 (two pairings).** The even target cycle has exactly two
perfect matchings by cycle edges: `A = {2i, 2i+1}` and `B = {2i+1, 2i+2}`.
The relabelling `v -> v + 1 (mod n)` is a rotation of the target cycle that
carries `B` to `A`, and it preserves runs, so for any unit-game player `P`

```text
f(pi) <= min( nu_A(pi) + d_P(pi),  nu_A(pi + 1) + d_P(pi + 1) ) + 4,
```

where `pi + 1` adds one to every value. In words: play the unit game on the
stack and on its relabelled copy, and keep the better word; the second word,
applied to `pi`, also ends in one cyclic run.

*Proof.* Theorem 1 of the reduction note for `pi + 1` gives a word that takes
`pi + 1` to one cyclic run through `nu_A(pi + 1) + d_P(pi + 1)` flips. The same
cuts take `pi` to one cyclic run, since a rotation of values maps runs to runs.
QED.

So the record follows if, for every stack, **one of the two matchings** admits
a play of debt at most `(3/11 - eps) F_0 + B_0 + C` (with that matching's
`F_0`, `B_0`). The single-matching statement of the earlier notes is the
special case that always uses `A`.

**Remark R.2 (what any route has to deliver).** Write `m_t` for the flips of
a play that glue two runs and `i_t` for the others. For a play that never
cuts inside a run, from an adjacency-free start, `r_t = n - m_t`, so Theorem R
gives `f <= 2n - (m_t - i_t) + 4`, and a record by this bound needs some such
play and some `t` with

```text
m_t - i_t >= (4/11 + eps) n.
```

Hunter's route makes the `n/2` partner glues first, so it may waste
`3n/22` flips (the `3/11` per pair). Grouping the cycle into consecutive
triples instead would make `2n/3` glues before the final phase and may waste
`10n/33`, more than twice as much; groups of every size `k` give
`m = (k-1)n/k`. The price is the property that makes pairs work: a loose top
value always has a loose place to land (its partner). In a triple, an end
value can only land on the middle value, and that fails when the middle value
is already glued to the other end and sits below it. Whether some grouping
pays for its extra stuck positions is open; it is not tested here.

**Remark R.3 (more matchings, at a price).** A matching of cycle edges that
leaves `u` values unmatched also works: unmatched values never bond, end as
one-value atoms, and Theorem R gives `f <= nu_0 + d + u/2 + 4` (each unmatched
value costs `3/2` in `nu` and `2` at the end). On a cycle the unmatched values
sit exactly where the matching switches between the two alternations, so a
matching that is `A` on one arc and `B` on the other costs one flip. Not tested
here.

Both statements are replayed by `tests/test_two_pairings.py`: Theorem R on
plays of `src/run_game.c` (cuts applied physically, runs read off,
`all_block_phase` and `finish_cyclic_run` of `src/unit_game.py`), and
Corollary R.1 by building, for stored hard stacks, the complete word of
`attach3` under the second matching and checking that it sorts `pi` itself
within `nu_A(pi + 1) + d + 4`.

## 2. Hard stacks for one matching are easy for the other

Debts under the first matching / under the second (the second reported as
`nu_A(pi+1) + d(pi+1) - nu_A(pi)`, rounded up, so the two numbers compare
directly; `B_0 = 0` except on the deep-maximised stack, where it is 3). Stored
in `data/unit_game/two_pairings_summary.json`:

| stack (`data/unit_game/*instances.json`) | n | look8 | attach3 | join variant | batch8 |
| --- | ---: | --- | --- | --- | --- |
| attach3-1-grown-n240 | 240 | -42 / -55 | 11 / -55 | -42 / -55 | -42 / -55 |
| attach3-2-grown-n240 | 240 | -34 / -40 | 11 / -40 | -34 / -40 | -34 / -40 |
| attach3-3-grown-n240 | 240 | -31 / -49 | 17 / -49 | -24 / -49 | -31 / -49 |
| look-1-grown-n240 | 240 | -38 / -31 | 7 / -31 | -41 / -31 | -38 / -31 |
| look-annealed-n40 | 40 | -5 / -7 | 6 / -7 | 0 / -7 | -5 / -7 |
| join-variant-grown-1-n140 | 140 | -14 / -31 | -12 / -31 | 56 / -31 | -14 / -31 |
| join-variant-grown-2-n140 | 140 | -19 / -22 | -18 / -22 | 60 / -22 | -19 / -22 |
| join-variant-deep-maximised-n140 | 140 | -13 / -15 | -13 / -15 | 66 / -15 | -14 / -15 |
| flipc2-variant-grown-1-n100 | 100 | -19 / -19 | -19 / -19 | -18 / -19 | -13 / -19 |
| pay1-variant-grown-n220 | 220 | -28 / -55 | -32 / -55 | -3 / -54 | -28 / -54 |

On all 29 stored hard stacks every player is negative under the second
matching, at `-0.12` to `-0.5` per pair, including on the stacks grown against
that very player. On random stacks of 140 and 240 pancakes `attach3` averages
`-0.30` and `-0.31` per pair under either matching, with correlation `+0.06`
and `+0.15` between the two (40 stacks each). So the second matching sees an
adversary's stack as an ordinary stack, or slightly better: the hardness is
specific to the matching it was built against.

**What the plays look like.** On attach3-1-grown-n240, `attach3` under the
first matching makes no single-flip join at all and seven attach moves (debt
`+11`); under the second it makes 55 single-flip joins and never attaches
(debt `-55`). On look-annealed-n40 the forced chain of landings meets a stuck
block after three landings under the first matching and runs eight landings
before its first block top under the second. Most of these stacks have no
adjacency at all, so both matchings start from the same `nu = 3n/2`; the
difference is made during play.

## 3. Attacking both at once

`dual:PLAYER` in `src/unit_game_campaign.c` plays both matchings and returns
the better bound, scaled as in section 2; `sum:PLAYER` returns the sum of the
two (each minus `B_0`); `pen:PLAYER` returns the first matching's debt minus 3
for every unit the second is below zero (to look for stacks hard for one
matching and quiet for the other). The repository's adversaries attack them
unchanged.

**Growers** (insert a partner pair at the best of 2,000 or 3,000 random
places, then as many polishing swaps and reversals, from the same 16-pancake
start; debt minus `B_0`):

| player | one matching | better of two | sum of the two |
| --- | --- | --- | --- |
| batch8 (section 4) | `+13` at 100 (`0.26` per pair), still rising | `-15` at 200 | `-16` at 160 (at most `+3`, positive up to 52) |
| attach | `+14` at 140 (`0.20`) | `-10` at 140 | |
| attach3 | `+12` at 140 (`0.17`) | `-12` at 140 | `-8` at 140 (at most `+4`, positive up to 100) |
| join variant (`lookD1`) | `+44` at 140 (`0.63`) | `-10` at 140 | |
| look8 | `+5` at 224, `+7` at 240 (earlier notes) | never above 0; `-33` at 300 | `-58` at 300 (at most `+3`, positive up to 52) |

Against the better of two the growers find at most `+2` (the join variant, at
42 to 48 pancakes) and `+1` for the other players, and nothing positive beyond
68 pancakes. The sum of the two debts is the harder test: for `attach3` it
stays at `+3` to `+4` from about 30 to 100 pancakes before it falls. Inserting
two pairs at a time (6,000 tries per step) gives the better of two at most `+1`
(at 28 pancakes) and `-11` at 160, where one matching alone reaches `+5`. A grower that inserts two
consecutive values anywhere on the cycle (`GROW_SYM=1`, so neither matching is
favoured) gives the same picture: `attach3` on one matching `+14` at 160
pancakes (up to `0.36` per pair on the way), the better of two at most `+1`
(at 26 to 56 pancakes) and `-5` at 116, the sum at most `+4` (positive up to
108 pancakes) and `-14` at 160.

**Control: two players on one matching.** A portfolio of two different
players is not enough by itself. With the same grower settings, the better of
`attach3` and the join variant on the first matching stays positive from 36
pancakes on (`+5` at 140), and the sum of their two debts reaches `+21` at 84
and `+24` at 140. The same two quantities for `attach3` over the two matchings
are `-12` and `-8` at 140 (and `-13`, `-14` at 160 with the pairing-neutral
grower). So the effect is not the difficulty
of attacking a minimum or a sum; it is specific to switching the matching.

**Annealing** (3,000,000 swap, reversal and transplant steps from a random
stack; best debt minus `B_0` found):

| n | attach3, one matching | attach3, better of two | attach3, sum |
| ---: | ---: | ---: | ---: |
| 40 | 6 (`0.30` per pair) | 1 | 4 |
| 60 | 9 (`0.30`) | 0 | 2 |
| 80 | 4 | 0 | |
| 120 | 2 | -3 | |

Annealing from random stacks weakens with size even against one matching, so
the growers are the better test beyond 80 pancakes. The 40-pancake stack at
`+1` is quiet under both matchings: one attach move each, cashed on arrival,
no single-flip join in either game.

**Targeted attacks.** Annealing the better of two for 2,000,000 steps *from* a
100-pancake stack that already beats the first matching (`batch8`: `+13`
first, `-14` second) ends at `-2`: the adversary could not make the second game
hard while keeping the first one hard. A grower on `pen:batch8` (hard for the
first matching, quiet for the second) could keep the second at 0 only by
letting the first fall: at 120 pancakes the first is at `-12`. So the obvious
composite (stack a first-hard, second-quiet stack on a relabelled copy of
another) has no ingredients.

**Gluing.** Gluing `k` copies of the 40-pancake stack that is `+1` under both
matchings (values shifted by 40, which keeps both matchings) gives `+1, -10,
-21, -30, -36, -43` for `k = 1..6`; the sum goes `+2, -18, -36, ...`. As for
one matching, hardness does not compose.

**A classical family.** On Heydari and Sudborough's stacks (copies of
`0 6 4 2 5 3 1`, which need at least `15n/14` flips), both matchings give
`attach3` and `look8` the same debt, `-19` at 140 pancakes (a bound of 195
flips), and the greedy player of section 5 scores `-50` (164 flips, against
the lower bound 150).

**No local charging.** If the second game's gains sat next to the first
game's traps, a proof could charge one to the other locally. They do not. At
every attach move of `attach3` under the first matching, the stuck block's top
value `j` and its exterior `q` form a second-matching edge; under the second
matching, the first-matching edges `{j, j^1}` and `{q, q^1}` next to it are
formed by a one-flip join at the second game's usual rate (8 of 14, 6 of 16, 7
of 22 and 3 of 8 on four grown stacks, against base rates of 46%, 33%, 35% and
23%). The second game simply sees an ordinary stack.

**Exhaustive** (every stack of `N` pancakes, worst debt minus `B_0`):

| N | attach3 | better of two | sum | look | better of two | sum | join variant | better of two | sum |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 8 | 0 | 0 | 0 | 0 | 0 | 0 | 1 | 1 | 2 |
| 10 | 1 | 0 | 1 | 1 | 0 | 1 | 2 | 1 | 3 |
| 12 | 3 | | | 2 | 1 | 2 | 3 | | |

At 12 pancakes `look` reaches 2 on 380 stacks and 1 on 31,732; the better of
two reaches 1 on 48 stacks out of 79,833,600, and those 48 are exactly the
stacks where both debts are `+1`. At 10 pancakes the two debts of `look` are
never both positive (on the 188 stacks where the first is `+1` the second is
at most 0, and on the 268 where the second is positive the first is at most
0). The worst sum of the two is 0, 1 and 2 at 8, 10 and 12 pancakes; the
searches above never pushed it past 4 at 30 to 300 pancakes, so if it keeps
growing it does so very slowly, but small stacks cannot tell.

## 4. A negative result: batching chains needs repayment

The batching identity of `notebook/three-halves-attack.md` (chunk flips
`(2r-1, 2r+1, 2r)`, then `(2r+1-j, 2r-1-j)` for `j = 0..r-2`, which turn
`A0 X1 A1 ... Xr Ar` into `Xr Ar A(r-1) ... A0 X1 ... X(r-1)` with every
block upright) is checked symbolically for `r = 1..7` by the tests. `batch8` is
`look8` except that at a deep stuck top whose top value faces the bottom end of
a block it merges the whole chain of blocks facing away from each other,
`r` joins for `2r + 1` flips, instead of attaching. Its plays are replayed by
`complete_sort`. It is at or below 0 on every stored hard stack, but a grower
took it to `+13` at 100 pancakes (`0.26` per pair, still rising) within a
minute: 11 deep stuck tops in 40 pairs, each with a chain of a single link,
where `look8` on the same stack attaches and ends at `-10`. So an adversary
can force deep stuck tops at about one per four pairs against this player,
and a fixed `+1` for each, with nothing paid back later, is already at the
record threshold `3/11`. The repayment of attach moves is necessary, not an
accounting convenience.

## 5. Scoring by runs: a greedy player

Theorem R suggests dropping the matching altogether. The `greedy` player of
`src/run_game.c` glues the top value onto whichever target neighbour sits at
the top of its run (if both do, the one that leaves the longer chain of
further glues), and where no glue is possible plays the run-boundary cut whose
greedy chain of glues is longest. Its score is `min_t (t + 2 r_t)`, reported
minus `nu_0` like a unit-game debt.

- On the stored hard stacks it scores far below the unit-game players
  (`-123` against `-46` for `look8` at 300 pancakes; `-56` against `-14` on
  join-variant-grown-1-n140).
- A grower against it (pair insertion, 2,000 tries and 2,000 polishing moves
  per size) never got above `-2`, and fell to `-53` at 160 pancakes
  (`-0.66` per pair). The complete word on that stack, replayed independently,
  sorts it in 189 flips, `1.18 n`.
- Annealing (1,500,000 steps): `-6` at 40 pancakes, `-21` at 80, `-53` at 160.
- Exhaustively, for every stack of 6 to 11 pancakes its score
  `min_t (t + 2 r_t)` is at most `ceil(3n/2) - 1`.

A first run of the grower reported `+1` per pair; that was a bug in the
grower's insertion routine (it could drop a value), fixed before any of the
numbers above.

**Groups.** `groupK_O` is the greedy restricted to glues inside groups of `K`
consecutive values starting at `O` (Remark R.2), or between runs whose groups
are complete; `bestgroupK` keeps the best offset. With `K = 2` this is a
pair-forming player like the unit-game ones, except that it never attaches and
is scored by runs, so after the pairs it keeps joining blocks greedily instead
of paying two flips per block. On random stacks larger groups are worse
(`-0.74`, `-0.69`, `-0.66` per pair for `K = 2, 3, 4` at 240 pancakes, the
greedy `-0.84`). Against the grower (2,000 tries, 2,000 polishing moves, to
160 pancakes):

| player | largest score minus `B_0` met | at 160 |
| --- | --- | ---: |
| `group2_0` (one pairing) | `+4` at 76 | `-23` |
| `bestgroup2` (better pairing) | `-1` | `-49` |
| `group3_0` (one grouping into triples) | `+8` at 46 | `-38` |
| `bestgroup3` (best of three groupings) | `-1` | `-43` |

So scoring by runs removes the steady loss even for one pairing, and the best
grouping is never pushed above `-1`. The caveat is the one that matters for a
proof: these players gain mostly in the final phase, joining blocks at better
than two flips each, and no worst-case bound below two flips per block is
known there (the burnt-pancake bound `2m - 6`). A record through Theorem R
still needs a play whose gains can be certified, which is the unit game's
`3/11` per pair or one of Remark R.2's alternatives.

The greedy is the strongest player in the repository against every adversary
tried, but its rule has no structure a proof can use yet, and proving a rate
for it is the classical problem (Chitturi et al. did it at `18/11` for their
case analysis). What it does show is that the matching restriction, not the
flip budget, is where the unit-game players lose.

## 6. What changes

The open statement becomes a statement about two games on one stack:

> **Two-matching conjecture.** For `attach3` (or `look8`), on every stack, the
> sum of the debts under the two matchings is at most `2 B_0 + C`.

It implies `f(n) <= 3n/2 + O(1)`; the weaker form with `(6/11 - eps) F_0` in
place of `C` implies a record. Section 6 of `notebook/alternating-graph.md`
listed "complementary strategies" as one possible line of attack; the two
matchings are a natural complementary pair, exchanged by a symmetry of the
target, and the sum is the quantity the experiments say is controlled. A proof
would have to show that the structures which stall one forced chain of
landings (block tops facing the bottom end of another block, Lemma 2 of the
look-ahead note) leave the other chain's gains, mostly single-flip joins,
intact. Nothing in hand proves it.

## 7. Reproduction

```bash
cc -O2 -std=c11 -o unit_game_campaign src/unit_game_campaign.c -lm
cc -O2 -std=c11 -o run_game src/run_game.c -lm
./unit_game_campaign play alt:attach3 <stack>       # second matching, scaled as in section 2
./unit_game_campaign grow dual:attach3 140 2000 2000 1 3 14 7 9 13 11 4 5 12 8 1 0 15 6 2 10
./unit_game_campaign grow sum:batch8 160 3000 3000 5 3 14 7 9 13 11 4 5 12 8 1 0 15 6 2 10
GROW_SYM=1 ./unit_game_campaign grow dual:attach3 160 3000 3000 2 <start>   # insert consecutive values anywhere
./unit_game_campaign anneal dual:attach3 60 3000000 11
./unit_game_campaign exhaust dual:look 12
./unit_game_campaign joint look 10                  # joint histogram of the two debts
./unit_game_campaign tape batch8 <stack>            # debt, batches, chain links and the cuts
./run_game exhaust greedy 11
./run_game tape greedy <stack>                      # score, argmin t, runs there, cuts
python3 -m pytest -q tests/test_two_pairings.py
```
