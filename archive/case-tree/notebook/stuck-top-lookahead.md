# Looking a few flips ahead at stuck tops

**Status.** No new upper bound is claimed. Sections 6 to 9 add an overnight
round: variants that never attach are broken by linear families, a longer
horizon (`look8`) and a hybrid (`hyb8`) are stronger still, and exact worst
cases on small stacks show that best play is never in debt there. The `look` player
(`choose_look` in `src/attach_strategy.py`, `look` in the C tool) is the
repaired `attach3` of `notebook/attachment-repayment.md` with one change: where
`attach3` would attach, it first searches for a short flip sequence that loses
nothing. It is the strongest explicit player so far, and two lemmas below make
the search cheap and describe exactly what such a sequence must look like.
Whether the remaining losses obey a frequency bound below the record's
`3/11` per pair is still open; this note explains why the tools at hand do
not prove it.

Code: `src/attach_strategy.py` (`bond_cut`, `short_search`, `choose_look`,
`choose_look8`, `choose_hyb8`, `look_variant`), `src/unit_game_campaign.c`
(`look`, `look8`, `hyb8`, `lookD1` to `lookD3`, `lookN`, `look8N`, `stuckscan`,
`exhaust`, `optimal`),
`src/check_stuck_lookahead.py`. Data:
`data/unit_game/stuck_lookahead_summary.json`,
`data/unit_game/look_instances.json`, `data/unit_game/look_variant_instances.json`.

## 1. Every position has at most one bonding cut

**Lemma 1.** In the unit game with the full merge rule, a flip lowers `nu`
only at one cut: the partner of a free top (C1) or, for a block top, the block
whose top value is the exterior of the top block's top value (C3). Every other
flip has drop 0.

*Proof.* Flipping the first `k` units reverses their order and orientation.
Two units that were adjacent inside the prefix stay adjacent and face each
other with the same two values; units below the prefix do not move. The only
new adjacency is between the old top unit, now at position `k - 1` and facing
down with its old top value, and unit `k`. Pairs that were adjacent before were
not bonded (they would have merged), so nothing merges unless the old top bonds
with unit `k`; merges that follow (a new pair joining a block) need that first
bond. A free top `t` bonds only with its partner. A block top bonds only with a
block whose top value is target-adjacent to the top value `J0`, and `J0` has
one exterior. QED.

Replayed on 4,883 positions, every flip: no exception.

So a search for good flip sequences branches only on its *non-bonding* flips.
`short_search(H, NB)` tries the bonding cut first and then every non-bonding
cut, allowing at most `NB` non-bonding flips among at most `H`, and keeps the
sequence of least debt (flips minus drop) among those that lower `nu`.

## 2. What a non-losing continuation of a stuck top looks like

A *stuck top* is a position where `attach3` attaches: the top block `J` faces
away from a block `W` (its top value's exterior is `W`'s bottom end), its other
exterior `qs` is free, no block pair is well oriented and there is no
attachment anywhere.

**Lemma 2 (lift and land).** At a stuck top:

1. lifting a block to the top (flipping through it) leaves no bonding cut;
2. lifting a free value `x` and landing it on its partner `y` (the bonding
   cut) lowers `nu` by exactly 1;
3. after the landing, the unit on top is `y`'s neighbour on the side `x` came
   from (above `y` if `x` was above `y`, below `y` otherwise), with the end
   that faced `y` on top.

*Proof.* (1) After lifting a block `X`, its old bottom value is on top. A
bonding cut needs a block `Y` whose top end is that value's exterior. If `Y`
was below `X` it did not move, so `X` faced `Y` with its bottom and `Y` faced
`X` with its top: a well-oriented pair. If `Y` was above `X` it was reversed,
so it faced `X` with its bottom: well oriented again. If `X = J`, the new top
value is `J`'s bottom value, whose exterior `qs` is free.
(2) The landing forms the pair and merges it with a neighbour only if that
neighbour is a block facing `x` or `y` with a target-adjacent value. Both
neighbours of the new pair face it with the same ends that faced `x` and `y`
before the two flips (the neighbour above `x` was reversed twice; the
neighbour below `y` was either not moved or reversed once together with the
end facing `y`). So a merge means `x` or `y` was attached, and there are no
attachments. The one neighbour that changes is `J` when `x` sat directly under
it, and then a merge means `x = qs` attached to `J`, excluded again.
(3) The landing flip reverses everything above `y` and so brings the unit then
directly above `y` to the top, reversed. If `x` was above `y`, that unit is
`y`'s original upper neighbour, untouched by the first flip, and its bottom
end (the one facing `y`) comes on top. If `x` was below `y`, the first flip
reversed the stretch containing `y` and its lower neighbour, which then sits
above `y` facing it with the same end, and the landing turns it back so that
this end is on top. QED.

Replayed on 54 stuck tops (359 lifted blocks, 5,322 lifted free values): no
exception.

**Corollary.** At a stuck top, a continuation whose only non-bonding flip is
the first is non-losing only if it lifts a free `x`, lands it on `y` (debt
`+1` so far) and then gains within the following bonding flips: a C3 from the
exposed neighbour `Z` of `y`, or a later landing that merges. In particular
the top is *not* deep when a free value lies directly under `W` and its
partner lies above `W`: lift the partner, land it (which exposes `W` with its
bottom on top) and join `W` onto `J`, three flips and drop 3. This is the
pattern the census of `notebook/attachment-repayment.md`, section 6, kept
finding.

## 3. The `look` player

`look` plays `attach3`, except that where `attach3` would attach it plays the
least-debt non-losing continuation of at most four flips whose first flip is
the only non-bonding one (`H = 4`, `NB = 1`), when there is one. By Lemma 1
this costs one sweep over the units per stuck top. Allowing two non-bonding
flips (`NB = 2`, about fifty times slower) changed little on the grown stacks.
A stuck top with no such continuation is called *deep*; there `look`
attaches as `attach3` does.

**Proposition A''.** Every macro of `look` has debt at most 0 except its
attach moves, whose debt is exactly 2. *Proof.* Proposition A' of the
repayment note, and the searched continuations have debt at most 0 by
construction. QED.

The C and Python players agree move for move (the campaign test now checks
six players).

## 4. Against the adversaries

Debt of the unit game's Phase 1 on every grown stack (lower is better):

| stack | `n` | attach3 | look | disciplined | portfolio |
| --- | ---: | ---: | ---: | ---: | ---: |
| attach-grown-n300-a | 300 | -54 | -46 | -64 | -64 |
| attach-grown-n300-b | 300 | -45 | -59 | -60 | -60 |
| attach2-1-grown-n240 | 240 | -38 | -46 | -50 | -51 |
| attach2-2-grown-n240 | 240 | -45 | -32 | -47 | -47 |
| attach3-1-grown-n240 | 240 | 11 | -42 | -56 | -56 |
| attach3-2-grown-n240 | 240 | 11 | -34 | -56 | -56 |
| attach3-3-grown-n240 | 240 | 17 | -18 | -46 | -46 |

`look` turns `attach3`'s three hardest stacks into gains. Stacks found
against `look` itself (`data/unit_game/look_instances.json`; the last column
counts `look`'s attach moves, that is its deep stuck tops):

| stack | `n` | attach | attach2 | attach3 | look | disciplined | portfolio | deep tops |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| look-1-grown-n240 | 240 | -27 | -24 | 7 | 7 | -55 | -55 | 4 |
| look-2-grown-n240 | 240 | -40 | -40 | -28 | 6 | -53 | -53 | 4 |
| look-3-grown-n240 | 240 | -29 | -29 | 5 | 5 | -59 | -59 | 3 |
| lookN-grown-n200 | 200 | -31 | -31 | -27 | -27 | -38 | -41 | 5 |
| look-annealed-n40 | 40 | 0 | -1 | 6 | 6 | -8 | -8 | 3 |

- **Growers**, with the effort that took `attach2` to 18 and 20 and `attach3`
  to 11, 11 and 17 at 240 pancakes: `look` stopped at 7, 6 and 5 (0.04 to
  0.06 per pair). On two of the three stacks `look` and `attach3` play the
  same game: every stuck top there is deep.
- **Deep stuck tops maximised** (`lookN`, a grower whose objective is the
  number of `look`'s attach moves): 5 in 94 pairs at 200 pancakes, about 0.05
  per pair. The same objective forced 0.5 to 0.65 attach moves per pair on the
  original attach player. On 300 random stacks (13,462 free pairs) `look` met
  7 deep stuck tops, `attach3` attached 16 times.
- **Deep fixed-size search** from the 180-pancake grown stack (60,000 steps of
  swaps, reversals, transplants, relabelling and re-insertion): no
  improvement on 7.
- **Annealing** at 40 pancakes reached 6 on 20 pairs (0.3 per pair, the same
  as against `attach3`); at 80 pancakes, 2 on 40 pairs.
- **Late-game family** (`late look 2 30 30`, the setting that gave `attach2`
  `+3`): `-1`.

## 5. Is a frequency bound now provable?

By Proposition A'', `look`'s debt is at most twice the number of deep stuck
tops, minus repayments and gains. A record would follow from

```text
(deep stuck tops) <= (3/22 - eps) F_0 + C,
```

that is, at most one deep stuck top per 7.33 pairs, even if no attachment
were ever repaid. The searches are far below that on large stacks, but three
findings say the statement cannot be proved with the tools at hand.

**No gap lemma.** Deep stuck tops can follow each other after a single pair.
On the stacks grown against `look`, attach moves came at pairs `6, 14, 21, 22`
(of 60), `25, 29, 76, 77` (of 80) and `10, 90, 91, 92, 93` (of 94). They
cluster where gains are impossible: at the start, when the stack holds only a
handful of blocks, and at the end, when one or two free pairs remain among a
few long blocks. Against `look` the growers moved the losses to the start: on
look-1-grown-n240 the cumulative debt after each tenth of the pairs is
`2, 7, 7, 7, 7, 7, 7, 7, 7, 7`, where the earlier players lost late. On a 40-pancake stack found by
annealing, `look` met three deep tops in 20 pairs and cashed all three
attachments slowly, ending at debt 6 (0.3 per pair; `attach3` also 6, the
portfolio `-8`).

**No local certificate.** `src/potential_windows.py look` fits the potential
of 21 local features over windows of `K` segments:

| `K` | 1 | 2 | 4 | 8 | 16 | 32 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| look, all features (training) | 0.67 | 0.58 | 0.24 | 0.06 | 0 | 0 |
| attach3, all features (training) | 0.80 | 0.67 | 0.28 | 0.14 | 0 | 0 |

The four-segment value for `look`, 0.243, is below `3/11`, but the weights do
not transfer: on 120 fresh random stacks they need `alpha = 0.82`, and on the
35 stacks grown against `look` more than 2, with 15 to 38 windows that form no
pair and are not paid for at all. The eight-segment weights need 0.42 to 0.65
on fresh stacks and more than 2 on the grown ones. So even with the look-ahead
built in, no potential of this kind pays for the player's moves.

**What a proof would have to count.** By Lemma 2, a top is deep exactly when,
for every free pair, the neighbour of `y` on `x`'s side yields no gain within
two more bonding flips. That condition is local around each free pair but
quantified over all of them, and the adversary only has to arrange it at the
moments the play reaches a stuck top. A proof therefore needs a global
argument that charges each deep stuck top to pairs formed nearby, uniquely,
at a rate of at least 7.33 pairs per top on average. The clusters above show
that such a charge must allow local bursts (the first and last few pairs) and
pay for them from long quiet stretches; nothing in the current toolkit
provides that.

## 6. Paying 1 instead of attaching is linear

The simplest accounting would come from never attaching. Three variants of
`look` pay exactly 1 at a deep stuck top instead (`look_variant` in
`src/attach_strategy.py`, `lookD1` to `lookD3` in the C tool, validated
against each other on 174 stacks):

1. join `J` and `W` the hard way: flip `J`, then the two-flip BB join (three
   flips, drop 2);
2. the least-debt continuation of debt at most 1 (in practice: lift a free
   value and land it);
3. flip `J`, then C2 on its free side (four flips, drop 3).

Their debt is at most the number of deep stuck tops minus gains, and on every
stack found against `look` they win: look-1, look-2 and look-3-grown-n240 go
from `7, 6, 5` to between `-28` and `-42`, and the 40-pancake stack from 6 to
between 0 and 3. But growers break them at once:

| stack (`data/unit_game/look_variant_instances.json`) | join | debt-1 search | flip and C2 | look | look8 |
| --- | ---: | ---: | ---: | ---: | ---: |
| grown against join, 140 pancakes | 56 | -14 | -16 | -12 | -14 |
| grown against join, 140 pancakes | 60 | -10 | -26 | -18 | -19 |
| grown against flip and C2, 100 pancakes | -18 | -17 | 44 | -19 | -19 |
| grown against the debt-1 search, 220 pancakes | -3 | 19 | -18 | -32 | -28 |
| join's deep stuck tops maximised, 140 pancakes | 66 | -22 | -20 | -13 | -13 |

The growers (4,000 tries per size) against the join and flip-and-C2
variants were still rising when stopped, at 0.8 to 0.9 extra flips per pair;
the last one forced 67 deep stuck tops in 66 pairs. Only the debt-1 search
stalled (19 from 160 to 222 pancakes).

The mechanism is a chain of blocks that all face away from each other, the
pattern `-1, -2, -3, ...` of Theorem 2.1. The join variant meets the chain's
head at a stuck top, joins it to the next link for `+1`, and the merged block
is again a stuck top facing the next link. Phase 2 sorts such a chain within
its budget of 2 per block; Phase 1 pays 1 per link while free values remain.
The same stacks are easy for `look` and `look8` (`-12` to `-32`), because
their attach move sends the play elsewhere after the first link.

So deep stuck tops are not rare by themselves: an adversary forces about one
per pair unless the player attaches. Whatever keeps them rare for `look` is
the attach dynamics, and a frequency bound would have to be proved together
with those, not by counting stuck tops.

## 7. Looking further: `look8`

After the first, non-bonding flip every flip of a continuation is forced
(Lemma 1), so a longer horizon costs little. `look8` (`choose_look8`,
`look8` in the C tool) is `look` with horizon 8:

| stack | look | look8 |
| --- | ---: | ---: |
| look-1-grown-n240 | 7 | -38 |
| look-2-grown-n240 | 6 | -29 |
| look-3-grown-n240 | 5 | -31 |
| lookN-grown-n200 | -27 | -40 |
| look-annealed-n40 | 6 | -5 |
| heavy grower against look, 80 pancakes | 12 | -23 |
| heavy grower against look, 100 pancakes | 11 | -9 |

Horizon 12 matches horizon 8 on these stacks except one, where it is better (`-13` against
`-9`); horizon 16 is worse on another (`-11` against `-23`), because the search
prefers the least debt and then the shortest sequence, not the best future.
Against `look8`:

- growers with 4,000 tries per size: 5 at 224 pancakes and 7 at 240 (`look`:
  7, 6 and 5);
- growers with 20,000 tries per size, stopped early: 4 at 164 and 10 at 130.
  The same heavier growers took `look` itself to 14 (flat from 100 to 182
  pancakes) and 12 at 200, twice what the lighter growers found, so stopping
  heights measure search effort as much as the player;
- the grower maximising deep stuck tops: 9 in 97 pairs at 200 pancakes.

A last variant, `hyb8` (`choose_hyb8`), is `look8` except that at a deep stuck
top whose chain of blocks facing away from each other ends at `W` (the
exterior of `W`'s top value is free or absent) it joins `J` and `W` the hard
way instead of attaching. On every stored hard stack it ends in a gain, among
them the four stacks grown against `look8` (`5, 7, 4, 10` become
`-28, -23, -10, -10`). No adversary was run against it.

## 8. Exact worst cases on small stacks

`exhaust PLAYER N` plays every stack of `N` pancakes whose top value is 0 or
1 (shifting all values by 2 changes no decision of these players, so this
covers every stack). `optimal N` computes the best possible play of the unit
game on every stack by value iteration over all `N!` stacks. Worst debt minus
`B0`:

| `N` | attach | attach3 | look | look8 | join variant | flip and C2 variant | best play |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 6 | 0 | 0 | 0 | 0 | 0 | 0 | -1 |
| 8 | 0 | 0 | 0 | 0 | 1 | 1 | -1 |
| 10 | 2 | 1 | 1 | 1 | 2 | 2 | -1 |
| 12 | 3 | 3 | 2 | 2 | 3 | 3 | |
| 14 | | | at least 3 | | | | |

(For 14 pancakes, 12 of the 26 shards of `look`'s run finished before the run
was stopped; their maximum is 3.)

With best play, every stack of at most 10 pancakes ends at least 1 below its
block allowance; the worst are stacks that already form one cyclic run, and
most stacks end 3 to 6 below (for 10 pancakes: 40 stacks at `-1`, 580 at
`-2`, the rest lower). The small-stack losses are the explicit players', not
the game's.

## 9. Gluing copies

Gluing `k` copies of `look`'s hardest 40-pancake stack (values shifted by 40
per copy) gives debts `6, -12, -20, -26, -35, -43` for `k = 1, ..., 6`, and an
annealing search over the arrangement, mirroring and reversal of six copies
found at best `-25`. As for the earlier players, hardness does not compose.

## 10. Reproduction

```bash
python3 src/check_stuck_lookahead.py         # Lemmas 1 and 2
python3 src/potential_windows.py look attach3  # section 5 table and transfer test (about 4 min)
cc -O2 -std=c11 -o unit_game_campaign src/unit_game_campaign.c -lm
./unit_game_campaign grow look 240 4000 4000 1 <16-pancake start stack>
./unit_game_campaign grow lookN 200 4000 4000 9 <start>   # maximise deep stuck tops
./unit_game_campaign stuckscan 4 2 < stacks.txt          # continuation shapes at attach3's stuck tops
./unit_game_campaign exhaust look 12                    # every 12-pancake stack (about a minute)
./unit_game_campaign optimal 10                         # best play on every 10-pancake stack (minutes)
```
