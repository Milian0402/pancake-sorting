# The attach player: an exact record criterion

**Status.** No new upper bound is claimed. This note proves that the simplest
explicit player of `notebook/half-free-tops.md` (the rule-based attach player,
`src/attach_strategy.py`) can only lose through one move, which turns the
record into a single counting statement about that move. It also shows that no
potential built from local features certifies the player move by move, and
reports adversarial searches aimed at the counting statement.

## 1. The attach player loses only by attaching

The attach player (`notebook/half-free-tops.md`, section 5) plays, in order:
C1 (or the cash on arrival when the partner hangs below its block), C3, flip
then C3, the two-move join on its own bottom side, C2, a two-move join of any
well-oriented pair, and at a half-free top either a cash of an existing
attachment or, when the stack has no attachment at all, an attach.

**Proposition A.** In the unit game with the full merge rule, every macro of
the attach player has debt at most 0, except the attach move, whose debt is
exactly 2.

*Proof.* The unit potential `nu` never increases (units only merge), so a
macro's debt is at most its number of moves minus the drop forced by the bonds
it creates.

- C1 forms a pair: one move, drop at least 1.
- C3 joins two blocks: one move, drop at least 2.
- Flip then C3, the own-side two-move join and the two-move join elsewhere
  each create a block-block bond in two moves (Proposition 4 of
  `notebook/unit-game-reduction.md`): drop at least 2.
- C2 forms a pair next to the top block in three moves, with the attachment it
  creates on its first move intact at the third (proof in
  `notebook/half-free-tops.md`, section 3): drop at least 3.
- Every cash word forms the attached value's pair next to its block and keeps
  the attachment through its cuts (the three cases of `cash_word`; the
  two-move cases are in `notebook/half-free-tops.md`, sections 3 and 7, and the
  three-move case reverses the attachment to the top, turns it over, and lands
  the attached value on its partner): drop at least 3 in at most 3 moves.
- The attach move makes two moves and creates no bond the unit game counts:
  drop exactly 0. QED.

Replayed on 1,522 stacks (62,617 macros): no macro other than attach ever had
positive debt, and every attach had debt exactly 2.

**Corollary B (record criterion).** Let `N(pi)` be the number of attach moves
the attach player makes on `pi`. If

```text
N(pi) <= (3/22 - eps) F_0 + C       for every stack pi,
```

then the attach player's debt is at most `(3/11 - 2 eps) F_0 + 2C` and

```text
f(n) <= (3 + 3/11 - 2 eps) n / 2 + O(1) < 18n/11,
```

a new record. *Proof.* Proposition A and Corollary 2 of
`notebook/unit-game-reduction.md`. QED.

More precisely, the debt equals `2N - G`, where `G` collects the gains: one
per C3, and the extra drop of every cash and every C1 that lands next to an
attached block. The criterion ignores `G` entirely.

An attach move happens only at a half-free top on a stack with no attachment
anywhere, so `N` counts exactly those moments.

## 2. No local potential certifies the player

`src/potential_lp.py` records every macro of the attach player on 172 stacks
(the campaign's grown stacks, the stored probe stacks and 150 random stacks;
6,631 macros) together with 21 local features of the position before and
after: attached pairs, attachments by orientation, the top's exterior pattern,
value-adjacent block pairs by orientation class, pending attachments (free
values whose non-partner neighbour is a block end) and cross pairs. It then
solves the linear program

```text
minimise alpha   s.t.   moves <= (nu drop) + sum_i w_i (f_i before - f_i after) + alpha * (pairs formed)
```

over free weights `w` for every recorded macro.

| features | best certifiable rate per pair |
| --- | ---: |
| none (`nu` alone) | infeasible |
| attached pairs (the potential `Phi`) | 2.00 |
| all attachment features | 2.00 |
| all 21 features | 1.41 |

The record needs `3/11 ~ 0.27`. So no potential in this class pays for each
macro as it happens, even though the player's total debt stays small: on the
hardest stacks found, the losses are repaid many moves later. Any proof of the
criterion has to amortize over long stretches of play.

## 3. Where the debt comes from on the hardest stacks

The campaign's grown stacks (`data/unit_game/campaign_instances.json`) that
cost the attach player the most:

| stack | `n` | attach moves `N` | `N / F_0` | debt | attachments used up by a later C2 | cashed (3 / 2 moves, on arrival) |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| attach-grown-n300-a | 300 | 15 | 0.10 | 25 | 7 | 3 / 1 / 4 |
| attach-grown-n300-b | 300 | 14 | 0.09 | 24 | 8 | 2 / 0 / 4 |

Neither stack gives the player a single C3. The main leak is the C2 move:
about half of the attachments are consumed from their other side by a later
C2, so their `+2` is never repaid. The lifetimes of the attachments (pairs
formed while they were open) range from 1 to 48.

Both stacks satisfy the criterion's rate (`0.10` and `0.09` against
`3/22 ~ 0.136`).

## 4. Searches aimed at the criterion

All against the attach player, in the C tool (`src/unit_game_campaign.c`).

| adversary | objective | result |
| --- | --- | --- |
| deep annealing from both 312-pancake plateau stacks (swaps, reversals, segment transplants, pair relabelling, best re-insertion of a removed pair) | debt | no improvement on 25 and 24 before it was stopped (about half an hour of search each) |
| grower inserting 2 pairs per step, to 300 | debt | `-4` at 300 (weaker than single insertions) |
| grower inserting 3 pairs per step, to 300 | debt | `-14` at 300 |
| single-pair grower | number of attaches `N` | `N = 33` on 55 pairs and `N = 35` on 54 pairs at about 112; `N = 43` on 85 and `N = 44` on 83 at about 168 (0.5 to 0.65 per pair) |
| annealing at 60 and 120 | `N` | `N = 6` on 29 pairs, `N = 4` on 57 pairs |

**The simple criterion is false.** The attach-count growers force about 0.6
attach moves per pair, far above `3/22`. On those stacks, at 100 pancakes, the
player made 30 and 33 attach moves yet ended with debt `-3` and `+1`: the gains
`G` repaid almost exactly two units per attach (cashes and joins that land
next to the attached values). The disciplined player and the portfolio ended
those stacks at `-26` to `-29`.

So Corollary B, which ignores the gains, cannot be the route for this player.
The statement that would give a record is the full one,
`2N - G <= (3/11 - eps) F_0 + C`, which is the player's debt itself. Every
debt-maximizing search so far (sections 3 and 4, and
`notebook/unit-game-campaign.md`) leaves that debt at a plateau of about 25 at
200 to 312 pancakes, but section 2 shows it cannot be certified by a local
potential.

## 5. What is proved, and what is open

**Proved:** Proposition A and Corollary B. A record would follow if the attach
player were forced to attach at most `(3/22 - eps) F_0 + C` times.

**Refuted by search:** that attach-frequency bound. Growers force about 0.6
attaches per pair; the player repays them through gains.

**Shown impossible:** certifying the player move by move with any potential
built from the 21 local features above (best rate 1.41 per pair).

**Open:** the net statement `2N - G <= (3/11 - eps) F_0 + C` for the attach
player. Searches support it (a plateau near 25); a proof has to show that
attachments are repaid, which happens many moves later and so needs a global
argument rather than a local potential.

**Follow-up.** `notebook/attachment-repayment.md` follows every attachment to
its end. On the two stacks of section 3, 15 of the 29 attachments are wasted
by a later C2 that pairs the attached value from the other side. Two repaired
players (`attach2`, `attach3`) remove that leak and choose the attach
orientation; both stacks become gains (`-29`/`-39` and `-54`/`-45`).

## 6. Reproduction

```bash
python3 src/potential_lp.py          # needs numpy and scipy
cc -O2 -std=c11 -o unit_game_campaign src/unit_game_campaign.c -lm
./unit_game_campaign play attachN <stack>        # number of attach moves
./unit_game_campaign grow attachN 300 20000 20000 81 <stack>
```
