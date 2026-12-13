# Large-scale adversarial campaign on the unit game

**Status.** Evidence only; no bound is claimed. This note reports a search for
counterexample families against the explicit players of
`notebook/half-free-tops.md` at 48 to 300 pancakes, using a C port of the
unit game.

## 1. The engine

`src/unit_game_campaign.c` implements the unit game with the full merge rule
and three players:

- `attach`: the rule-based attach player (`src/attach_strategy.py`);
- `phi`: the myopic search scored with `Phi = nu - 2A`
  (`phi_play` in `src/probe_unit_game.py`);
- `disc`: the same with disciplined cashing (`phi_play(..., True)`);
- `port`: the portfolio, the minimum debt of the three;
- `beam`: the beam player of `src/probe_unit_game.py` (`beam_play`), width set
  by `BEAM_WIDTH` or the `beamplay` command;
- `attach2`: an experimental repair of `attach` (section 4).

Two facts make the port simple and fast.

1. With the full merge rule the unit configuration is exactly Hunter's
   decomposition of the current stack: blocks are maximal stack segments of
   target-adjacent values whose partners are adjacent, every other value is a
   free unit. The state is just the permutation.
2. In the two-move search, a candidate second move changes `nu` or `A` only if
   the junction it creates (the top value against the top value of the unit
   below the cut) is a bond or a free-block target adjacency. Any other move
   can only lose attachments, so the reference skips it. This exact pre-check
   cuts the search to a few full evaluations per first move.

`tests/test_unit_game_campaign.py` compiles the tool and checks that all three
players reproduce the Python reference flip for flip; the same check was run
on 315 stacks (945 plays) during development, and the beam player matched
`beam_play` at width 50 on 40 stacks. Speed per game: about 7 ms at
`n = 100`, 35 ms at 200 and 0.1 s at 300 for `disc`; under a millisecond for
`attach`.

## 2. Adversaries

- **Annealing** from random stacks (swap, segment reversal, move), as in the
  Python probes.
- **Glued copies**: `k` copies of a hard stack placed side by side in position
  and in consecutive value ranges.
- **Arrangement search** (`cells`): annealing over how `k` copies of a hard
  stack are arranged: position order, which value range each copy takes, and
  per-copy value mirroring and position reversal.
- **Growers** (`grow`): start from a hard stack and repeatedly insert one new
  partner pair at the best of many random (value, position) choices, then
  polish with greedy swaps and reversals. This builds large stacks that keep
  whatever local hardness the player has.

## 3. Results

Debt is reported as debt minus `B_0`, per free pair; the record threshold is
`3/11 ~ 0.273` per pair (Corollary 2 of `notebook/unit-game-reduction.md`).

**Random-start annealing** (all ended or stopped in surplus):

| player | `n` | steps | worst found | per pair |
| --- | ---: | ---: | ---: | ---: |
| attach | 300 | 300,000 | -5 | -0.03 |
| portfolio | 48 | 50,000 | -2 | -0.08 |
| portfolio | 64 | 30,000 | -3 | -0.09 |
| portfolio | 100 | 30,000 | -7 | -0.14 |
| portfolio | 200 / 300 | stopped early | -32 / -48 | -0.33 / -0.32 |
| disc / phi | 200 | stopped early | -21 / -24 | -0.21 / -0.24 |

At these sizes a random stack starts deep in surplus (about `-0.3` to `-0.5`
per pair for every player) and annealing does not climb far.

**Glued copies** of the sixteen hardest stored stacks (`k = 1..12` copies, up to
288 pancakes): for every stack and every player, debt per pair turns negative
from two copies on. Hardness does not compose by placing copies side by side.

**Arrangement search** over 8 or 12 copies (up to 192 pancakes), against the
portfolio: worst `-25` on 96 pairs (`-0.26`) and `-10` on 72 pairs (`-0.14`).

**Growers** (insert the most damaging new pair, many times over):

| target | start | tries per step | trajectory (`n`: debt) | per pair at the end |
| --- | --- | ---: | --- | ---: |
| attach | annealed n24 | 20,000 | 32: 7, 62: 13, 102: 18, 152: 20, 200: 23, 300: 25 | 0.17 |
| attach | gadget n12 | 20,000 | 20: 4, 60: 10, 100: 14, 160: 20, 200: 22, 300: 24 | 0.16 |
| attach, continued | both n300 stacks | 60,000 | 300 to 312: 25 stays 25, 24 stays 24 | 0.16, 0.15 |
| disc | annealed n24 | 3,000 | 32: 7, 62: 12, 82: 12, 102: 13, 122: 14 | 0.24 |
| portfolio | gadget n12 | 3,000 | 20: 1, 50: 0, 80: -3, 100: -7 | -0.14 |
| portfolio | annealed n24 | 3,000 | 32: -1, 62: -2, 102: -5 | -0.10 |
| beam, width 50 | gadget n12 | 400 | 20: -2, 40: -6, 66: -9 | -0.27 |
| beam, width 50 | annealed n24 | 400 | 30: -4, 60: -11, 66: -11 | -0.33 |
| attach2 | the two attach starts | 20,000 | 74: 14 and 74: 20 (stopped) | 0.38, 0.54 |

Weaker growers (300 tries per step) ended at attach 9 on 100 pairs, disc 0 on
59 pairs, and portfolio -15 and -11 on 60 pairs.

**Certificates** (`data/unit_game/campaign_instances.json`): each grown stack
with every player's debt, replayed as a complete physical sorting word.

| stack | `n` | attach | phi | disc | beam (width 200) |
| --- | ---: | ---: | ---: | ---: | ---: |
| attach-grown-n300-a | 300 | 25 | -64 | -64 | -84 |
| attach-grown-n300-b | 300 | 24 | -60 | -60 | -82 |
| disc-grown-n80 | 80 | -13 | -5 | 13 | -26 |
| port-grown-n60-a | 60 | -1 | 0 | -1 | -18 |
| port-grown-n60-b | 60 | -2 | 0 | -2 | -18 |
| beam-grown-n60-a | 60 | -10 | -17 | -17 | -18 |
| beam-grown-n60-b | 60 | -12 | -18 | -18 | -20 |

## 4. Reading

Measured against the record threshold of `3/11 ~ 0.273` per pair, and
remembering that the record only constrains the per-pair rate (an additive
constant is free):

1. **Single greedy players lose a lot early, then level off.** Growers push
   every simple player past the threshold per pair at 30 to 80 pancakes
   (attach up to 0.46, disc up to 0.44, attach2 up to 0.55). But the absolute
   excess stops growing: the attach player's debt sits at 25 and 24 from about
   230 to 312 pancakes, and tripling the search effort for six more insertions
   did not raise it by one; the disciplined player sits at 12 to 14 from 62 to
   122 pancakes. If that plateau is real, the excess is a bounded constant
   plus something sublinear, which a record allows.
2. **The portfolio and the beam player go into growing surplus.** The growers
   that break individual players drive the portfolio from `+1` at 20 pancakes
   to `-7` at 100, and leave the beam player at about `-0.3` per pair.
   Random annealing, glued copies and arrangement search never put either in
   debt.
3. **Hardness is player-specific and does not compose naively.** On each
   player's grown stacks the other players finish far in surplus (the
   attach-grown 300-pancake stacks cost the attach player 25 but give the
   other players `-60` to `-84`), and gluing copies of any hard stack side by
   side turns its debt into a surplus. A repaired attach player (`attach2`:
   never let C2 consume a value whose partner is attached elsewhere, and cash
   at once when the attached value hangs below the top) did no better.

Caveats. All of this is search, not proof. A grower is a local hill climber
that inserts one pair at a time, so a plateau may be a local optimum of the
search rather than a property of the player; multi-pair insertions or other
moves might break it. Annealing from random starts is weak at these sizes.

What this means for the record. The campaign found no family that pushes any
of the explicit players above the threshold *asymptotically*: each one's worst
excess found so far is either negative or levels off at a modest constant.
That makes a cleaner proof target than the portfolio: show that one simple
rule-based player (the attach player) has excess at most
`(3/11 - eps) F_0 + C`. Its small-stack losses are large per pair, so any such
proof has to be about the asymptotic rate, not a local per-step charge.

## 5. Reproduction

```bash
cc -O2 -std=c11 -o unit_game_campaign src/unit_game_campaign.c -lm
./unit_game_campaign anneal port 100 30000 1
./unit_game_campaign cells port 8 3000 11 <stack>
./unit_game_campaign grow attach 300 20000 20000 31 <stack>
./unit_game_campaign compose port 12 <stack>
```

Every command is single-threaded with small memory; the campaign ran up to
about a dozen of them at once under `nice`.
