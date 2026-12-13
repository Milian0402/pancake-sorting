# Following each attachment until it is repaid

**Status.** No new upper bound is claimed. This note follows every attachment
of the attach player (`notebook/attach-player-record-criterion.md`) from the
move that creates it to the move that ends it, finds where its `+2` leaks, and
repairs the player twice. The repaired players lose only through attachments
that are cashed slowly, and the record now hinges on how often that can be
forced. That frequency statement is open.

Code: `src/attach_ledger.py` (the ledger and the checks below),
`src/attach_strategy.py` (`choose2`, `choose3`), `src/unit_game_campaign.c`
(players `attach2`, `attach3`, validated move for move against Python),
`src/potential_windows.py` (section 6). Data:
`data/unit_game/attach_ledger_summary.json`,
`data/unit_game/attach_repair_instances.json`.

## 1. The ledger

An attachment is a free value `q` stack-adjacent to a block `K` whose facing
end is `q`'s non-partner target neighbour `w`. Since `q` has only one
non-partner target neighbour, an attachment is determined by `q`. After every single
move the ledger compares the attachments before and after and records how each
one that disappeared ended:

- *cashed*: `q`'s pair formed next to the block that holds `w`;
- *paired away*: `q`'s pair formed somewhere else;
- *broken*: `q` is still free but no longer attached;

together with the macro that ended it. The debt of an attach player is then

```text
debt = sum over attach moves of (2 - rho)  -  G'
```

where `rho` is what the attachment paid back when it ended (2 for a C1 that
lands on it, 1 for a two-move cash, 0 for a three-move cash or a loss) and
`G'` collects the gains that have nothing to do with attach moves (C3 joins
and bonus merges). This is Proposition A of the criterion note, book-kept per
attachment.

## 2. Where the attach player's `+2` goes

On the two hardest stacks the campaign grew against the attach player:

| stack | attach moves | C1 landing | two-move cash | three-move cash | lost to a later C2 | debt |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| attach-grown-n300-a | 15 | 0 | 5 | 3 | 7 | 25 |
| attach-grown-n300-b | 14 | 0 | 4 | 2 | 8 | 24 |

Half of the attachments are lost, all of them inside a C2 move. The mechanism
is always the same. The attach move parks `qs` against the block `J`. Later a
different block `J'` comes to the top whose top value's exterior `q'` is free
and is `qs`'s partner. C2 then forms the pair `(q', qs)` next to `J'`, from the
other side, and `qs`'s attachment to `J` is gone with nothing paid back. (Some
of these show up in the ledger as *broken* because the C2 separates `qs` from
`J` one move before it pairs it.)

## 3. First repair: `attach2`

`attach2` (`choose2`) is the attach player with two changes.

1. **Keep the attachment.** When C2 is about to pair a value `q'` whose
   partner is attached elsewhere, cash that attachment instead: land `q'` on
   its partner next to the partner's block. C2 has debt 0; the cash has debt
   `-1` (two moves) or `0` (three moves). Both leave exactly one value-adjacent
   block pair behind, so nothing else is given up.
2. **Cash the credited pair first.** At a half-free top, if the partner of
   `J`'s free bottom-side exterior is attached, cash that attachment before any
   other; the two-move cash for an exterior sitting directly under `J` is
   listed explicitly.

On all 672 stacks of a large sample (600 random stacks with 10 to 160
pancakes, every stored probe, campaign and grower stack), each of the 278
attachments created by `attach2`'s attach move was cashed. None was broken or
paired away. (The original attach player lost 29 of 394 on the same sample.)
So for `attach2` the identity of section 1 has no loss term, and every unit of
debt comes from an attachment that was cashed slowly:

| stack (grown against `attach2`) | attach moves | C1 landing | two-move cash | three-move cash | C3 | debt |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| attach2-1-grown-n240 | 10 | 0 | 1 | 9 | 1 | 18 |
| attach2-2-grown-n240 | 13 | 0 | 5 | 8 | 1 | 20 |

**Lemma F (where `attach2` can lose an attachment).** In `attach2`'s play an
attachment ends without being cashed only inside a cash word (the
keep-cash, the credited or shortest cash, the two-move cash of an exterior
under `J`, or cash-on-arrival), and only in one of two situations:

1. the value landed on (`r`, or the free top in cash-on-arrival) is itself
   attached to the block directly above it, which the landing's cut takes
   away; or
2. in the three-move cash, a free value is attached to the far end of the
   cashed block, which the first cut separates from it.

In both cases the same move cashes another attachment.

*Proof.* An attachment survives any flip that does not separate its two
units: inside a reversed prefix they stay adjacent and face each other with
the same values, and below the cut nothing moves. So only the pair of units
at each cut matters, and only if one of them is the attached value and the
other its block. Go through the cuts of every macro.

- C1 cuts directly above the partner `p`. That separates `p` from the unit
  above it, which is a loss only if `p` is attached to that unit; then
  `attach2` plays cash-on-arrival instead. The landing pair `[t p]` merges
  with any block that `t` or `p` was attached to from above, by Lemma 1.1 of
  `notebook/idle-flips-and-bail-out.md`, so their attachments are cashed.
- C3 and the second flips of flip-C3, BB-own and the two-flip joins cut
  directly above or below a block at the end that the move joins. That end's
  outside neighbour is the other block's end, so no free value can be
  attached there. The first flip of flip-C3 cuts below `J`, whose bottom
  exterior is then a block end, not a free value; the first flips of BB-own
  and the joins cut beside an end whose outside neighbour is again a block
  end.
- The attach move is only played when there is no attachment at all.
- C2 runs only when the partner `r` of its exterior `q` has no attachment
  (otherwise `attach2` plays the keep-cash). Its cuts sit beside `q` or `r`;
  `q`'s outside neighbour is `J`'s top value and `q` is attached to `J` from
  the first flip on, so nothing else can be separated, and the final landing
  cashes `q`'s attachment.
- A cash word first brings the attached value `q` next to the top with its
  block `K` (cut below `q`, or below `K` and then below `q`), which separates
  `q` or `K` from a neighbour on the far side, and then lands on `r` (cut
  directly above `r`). The cuts beside `q` cannot separate an attachment,
  since `q`'s only outside neighbour lies in `K`. The cut below `K` (three-move
  case) separates `K` from the unit below it: situation 2. The cut above `r`
  separates `r` from the unit above it: situation 1. The landing cashes `q`'s
  attachment. QED.

Situation 2 needs two free values attached to the two ends of one block, and
situation 1 two attached values of one pair; on the sample above neither
ever hit an attachment created by an attach move, and only 2 of about 900
incidental attachments were lost this way.

## 4. Second repair: `attach3` chooses the attach orientation

Whether an attachment can be cashed in two moves depends only on where things
are at that moment:

- block above `q`: always two moves (bring `q` up with `K` under it, land it
  on its partner);
- `q` above the block: two moves if `q`'s partner `r` is above `q`, three
  moves if `r` is below the block.

Proposition 10 of `notebook/half-free-tops.md` gives exactly two two-move
attaches: `P q* rev(J) C`, which leaves `q` above the block, and
`rev(P) J q* C` (flip `J` alone, then reverse down to `q`), which leaves the
block above `q`. The attach player always used the first. `attach3`
(`choose3`) keeps the first when `r` lies above `q` (then `r` is in `P`, near
the top, so a free landing or a two-move cash is likely) and otherwise plays
the second, so the new attachment starts out cashable in two moves.

The second attach also has debt exactly 2. Its first move puts `J`'s top value
`J0` against the unit below `J`; that is a bond only if this unit is a block
whose top value is `J0`'s exterior, but at a half-free top that exterior is the
*bottom* end of a block of at least two values. Its second move puts `J`'s
bottom value against the free value `q`, which the unit game does not count.

**Proposition A'.** In `attach2` and `attach3` every macro has debt at most 0
except the attach moves (in either orientation), whose debt is exactly 2.
*Proof.* Proposition A of the criterion note covers the shared macros. The new
ones are cash words (the keep-cash, the credited-pair cash, the two-move cash
of an exterior directly under `J`), which form the attached value's pair next
to its block in at most three moves (drop at least 3), and the second attach,
done above. QED. Replayed on 217 stacks: the only positive-debt macros were
attach moves, each `+2`.

Results on every grown stack (debt of the unit game's Phase 1; lower is
better, and the record needs at most about `0.27` per pair):

| stack | `n` | attach | attach2 | attach3 | disciplined | portfolio |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| attach-grown-n300-a | 300 | 25 | -29 | -54 | -64 | -64 |
| attach-grown-n300-b | 300 | 24 | -39 | -45 | -60 | -60 |
| attach2-1-grown-n240 | 240 | -9 | 18 | -38 | -50 | -51 |
| attach2-2-grown-n240 | 240 | -26 | 20 | -45 | -47 | -47 |
| attach3-1-grown-n240 | 240 | -13 | -14 | 11 | -56 | -56 |
| attach3-2-grown-n240 | 240 | -41 | -41 | 11 | -56 | -56 |
| attach3-3-grown-n240 | 240 | -23 | -23 | 17 | -46 | -46 |

Each player's hardest stacks are easy for the others: hardness is tuned to one
player's trajectory. On the stacks grown to force many attach moves
(`notebook/attach-player-record-criterion.md`, section 4) `attach3` ends at
`-22` to `-30` on the grown ones and at `+1` on the 60-pancake annealed one.
Grown against with equal effort (4,000 insertion tries and
4,000 polish steps per size), `attach2` reached 18 and 20 at 240 pancakes and
`attach3` reached 11, 11 and 17.

`attach3` does not keep every attachment fast: a later flip whose prefix holds
both `q` and its block turns the attachment over, and on its own hardest
stacks most of its debt is again three-move cashes of attachments that started
out fast (and 3 of its 174 attachments in the large sample were broken).

## 5. Where the debt sits

The ledger records the cumulative debt after each tenth of the pairs. For the
attach player and `attach2` on their hardest stacks almost all of it arrives
in the second half of the play, for example `2, 1, 1, 6, 6, 8, 15, 14, 18, 25`
on attach-grown-n300-a. There only a few long blocks remain (about six on that
stack, against 20 free pairs at the 130th pair), and the player meets a stuck
top every two or three pairs.

**Lemma (stuck positions).** If no value-adjacent block pair is well oriented
(the upper block never faces with its bottom value), then no block lies above
both of its value neighbours. Hence along every chain of value-adjacent
blocks, depth in the stack rises and then falls; the blocks before the deepest
one face down the chain in reversed orientation and those after it in forward
orientation, as in the pattern `-1, -2, ..., -r` of Theorem 2.1. In
particular the top block of a stuck position ends its chain, so its other
exterior is free or absent.
*Proof.* A block's two value neighbours face its two different end values. If
the block were above both, both facing ends would have to be its top value.
QED. Replayed on 6,146 positions without a well-oriented pair: no violation.

Starting a play directly in this regime hurts little. Annealing over stacks
built from `K` long blocks and `M` free pairs (the `late` mode of the C tool:
positions, orientations and the placement of the free pairs on the value
circle; 150,000 steps, seed 7) gave `attach2` a debt minus `B0` (the allowance
the initial blocks bring) of `3` for `K = 2, M = 30` (0.10 per pair), `-2` for
`K = 4, M = 30`, `-3` for `K = 8, M = 30` and `-4` for `K = 4, M = 60`. That
is far below the late-game rate of the grown stacks, so those late losses
depend on structure that the early play builds.

## 6. How far ahead a proof has to look

`src/potential_lp.py` showed that no potential built from 21 local features
pays for every macro of the attach player. `src/potential_windows.py` asks the
same of windows of `K` consecutive segments (moves up to and including the
next drop of `nu`), on 6,600 to 7,700 segments of plays on 172 stacks:

| player | `K = 1` | 2 | 4 | 8 | 16 | 32 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| beam (width 200), all features | 1.50 | 0.57 | 0 | 0 | 0 | 0 |
| beam, `nu` only | infeasible | infeasible | infeasible | 0.14 | 0 | 0 |
| attach, all features | 1.23 | 1.05 | 0.75 | 0.51 | 0.41 | 0.28 |
| attach, `nu` only | infeasible | infeasible | infeasible | 2.00 | 0.86 | 0.75 |

So the global-search player is certified on this sample by a local potential
once it is allowed to look four segments ahead, while the attach player needs
about 32. The four-segment weights do not transfer cleanly: on 120 fresh
stacks they need `alpha = 0.25` (windows starting every second segment) or
`0.375` (every segment), and 9 to 13 windows that form no pair are not paid
for at all.

At the positions where the attach player attaches (stacks with at most 40
units), an exhaustive search over all flip sequences finds a sequence of at
most three flips that lowers `nu` without any debt in 16 of 19 cases, one of
four flips in one more, and none within four flips in the remaining two, which
are end-of-game positions with one free pair. Up to 120 units: 28 of 32
positions have such a three-flip sequence. The typical one brings a free value
`x` to the top, lands it on its partner directly under the block `W` that `J`
faces away from, which brings `W` to the top, and then joins `W` onto `J`. The
rule-based players never look for these.

## 7. What is proved, and what is open

**Proved.** Proposition A' (the repaired players lose only through attach
moves, `+2` each) and the stuck-position lemma.

**Measured, not proved.** `attach2` never loses an attachment (278 of 278 on
the large sample). If that holds, its debt is exactly

```text
2 S + T - G',
```

where `S` counts attachments cashed in three moves, `T` those cashed in two
moves (or on arrival) and `G'` the C3 joins and bonus merges. A record would
follow from `2 S + T - G' <= (3/11 - eps) F_0 + C`.

**Open.** That frequency statement, for any of these players. The searches
give rates of 0.09 to 0.17 per pair at 240 pancakes, all below
`3/11 ~ 0.27`, but the heights at which growers stop depend on search effort
(`attach2` stopped at 7 and 13 at 160 pancakes with 1,000 tries per size, at
18 and 20 at 240 with 4,000), so they are not evidence of a ceiling on their own. Sections 5 and 6
say what a proof must handle: losses come late, at stuck tops whose block
chains have the rigid shape of the lemma, and they are repaid or avoided only
by play several segments ahead.

**Follow-up.** `notebook/stuck-top-lookahead.md` adds that look-ahead to
`attach3` (the `look` player) and characterises the short continuations of a
stuck top exactly.

## 8. Reproduction

```bash
python3 src/attach_ledger.py              # ledger tables, Proposition A', the lemma, the census
python3 src/attach_ledger.py --horizon    # the census up to 120 units (about 20 s)
python3 src/potential_windows.py          # section 6 table (needs numpy, scipy, cc; about 2 min)
cc -O2 -std=c11 -o unit_game_campaign src/unit_game_campaign.c -lm
./unit_game_campaign grow attach3 240 4000 4000 1 <16-pancake start stack>
./unit_game_campaign late attach2 4 30 16 150000 7   # 4 blocks of 16, 30 free pairs
```
