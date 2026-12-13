# Research ledger: an upper bound below 18n/11

A short register of where the run-game route stands: what is proved, what is
only reduced to something else, what has been refuted, and what was dropped.
Details live in the notes it points to. Last updated 2026-11-10.

**Where the work is.** Everything up to Theorem E (`notebook/gap-potential.md`,
sections 1 to 28) was merged into `main` with PR #77 on 2026-10-21. Subsequent
work appears in later sections of `notebook/gap-potential.md` and the table below.

## 1. The published state (checked against primary sources, 2026-10-20)

| quantity | best known | source |
| --- | --- | --- |
| upper bound on the pancake number `f(n)` | `(18/11) n + O(1)`, computer-assisted case analysis | B. Chitturi, W. Fahle, Z. Meng, L. Morales, C. O. Shields, I. H. Sudborough, W. Voit, *An (18/11)n upper bound for sorting by prefix reversals*, Theoretical Computer Science 410(36) (2009) 3372-3390, [doi:10.1016/j.tcs.2008.04.045](https://doi.org/10.1016/j.tcs.2008.04.045) |
| lower bound on `f(n)` | `(15/14) n - O(1)` | M. H. Heydari, I. H. Sudborough, J. Algorithms 25 (1997) |
| earlier bounds | `(5n + 5)/3` upper, `17n/16` lower | W. H. Gates, C. H. Papadimitriou, Discrete Math. 27 (1979) |
| exact values | known for `n <= 19`, `f(18) = 20`, `f(19) = 22` | [OEIS A058986](https://oeis.org/A058986) (Cibulka 2011; Jäger and Peczarski) |
| prefix-and-suffix variant `h(k)` | `h(k) <= (3/2) k + O(1)`, human-readable; calls `3/2` "a natural barrier" for both problems | Z. Hunter, [arXiv:2211.14678](https://arxiv.org/abs/2211.14678) |
| burnt stack `-I_n` | `T(n) = floor((3n + 3)/2)` for `n = 1 (mod 4)` (new), already known for `n = 3 (mod 4)`; even `n` open | G. Jäger, N. Oijid, [arXiv:2601.09447](https://arxiv.org/abs/2601.09447) |
| lower-bound framework | guarded pancake blocks, no new constant | M. Peczarski, Inf. Process. Lett. 191 (2026) |

No upper-bound movement since 2009 (also `notebook/industry-sweep-2026.md`,
which says "n odd" for Jäger and Oijid; their new case is `n = 1 (mod 4)`).

## 2. The target, with its quantifiers

**Target theorem.** There are constants `delta > 0` and `C` such that for
every `n >= 1` and every stack `pi` of `n` pancakes, `d(pi) <= (18/11 - delta) n + C`,
where `d(pi)` is the least number of prefix reversals that sorts `pi`. Hence
`f(n) <= (18/11 - delta) n + C`, improving the leading constant of the 2009 bound.

**Proof shape (probabilistic method).** A randomized player `A` whose coins
are independent of `pi`:

- *Every input:* `pi` is fixed first; nothing is averaged over stacks.
- *Every coin sequence sorts:* mode 11 of `src/run_game.c` never cuts inside
  a run, glues whenever it can, and every wasted flip is followed by a glue
  (Lemma R), so it reaches one cyclic run within `2 (r_0 - 1)` flips; the
  finish costs at most 6 more (Theorem R of `notebook/two-pairings.md`).
- *Expected, not worst-case, flips:* it is enough that
  `E_coins[flips(A, pi)] <= (18/11 - delta) n + C` for every `pi`, since some
  coin sequence then does at least as well, and `d(pi)` is at most its flips.
- *Constants and small n:* `C` absorbs the finish (6), the counting from the
  first glue on stacks without adjacencies, and every `n` below any fixed `n_0`.

**Accounting (proved, every coin sequence).** For mode 11,
`flips <= start_cost(pi) + H - N + 6`, where `start_cost(pi) = 2 (r_0 - 1) - Phi_start <= 1.5 n + O(1)`,
`H` is the number of fully hostile stuck positions and `N` the number of natural
junction presentations (`notebook/gap-potential.md`, sections 7, 19). The
term `B` (glues worth -1) that the general Theorem C'' carries is 0 for every
player that glues by the parity rule (Lemma B, section 26).

**Simplest form.** For modes 11 and 13 every stuck position costs exactly one
wasted flip, so the run-game flips are `r_0 - 1 + S` with `S` the number of stuck
positions, and the record is `E[S] <= (18/11 - delta) n - r_0 - C`.

**Exact form.** The run-game flips equal `start_cost(pi)` plus the potential
loss `L`, minus the total of step values (checked on every play of the
adversary tool), and `L <= H - N` (Theorem C'' with Lemma B, dropping the
other glues worth +1). So the cleanest target is `E_coins[L] <= (18/11 - delta) n - start_cost(pi) - C`.

**Per-junction form (section 24).** Every stuck position is a single top or
stalls one junction, junctions are glued once and number at most
`(G + gaps_0)/2`; so it suffices that junctions stall on average fewer than
`14/11 - 2 lambda` times, with single stuck tops at most `lambda n`. Measured
0.52 to 0.75 with mode 11's coins.

**Pair-formation form (section 25, the weakest sufficient condition so far).**
Pair formations are never free repairs (Lemma P), so the natural glues
include them; with the junction count this gives: it suffices that
`E[stalls] <= sigma E[junctions]` with `sigma (4/11 + h) < 7/11 - lambda`,
`h n` bounding the pair formations right after restarts. For `h, lambda -> 0`
that is `sigma < 7/4`; measured 0.52 to 0.75 against thresholds 1.69 to 1.74,
and 0.595 on fresh seeds after searches aimed at this condition (section 27).

**Escape form (sections 28, 29).** It suffices that the fully hostile
positions a play meets have *average* escape chance (meeting no further one)
at least about `(22/3)/n`; a bound at every position is not needed (escape
identity). Measured: average 0.49 to 0.95 on the attack stacks; smallest
single value found 0.164 (24 pancakes, below `7.4/24`, so the uniform form
fails there); exact minimum 3/7 at 10 and 11 pancakes.

**The one missing statement (in the form of Theorem C'').** For mode 11 there are `delta > 0`, `C` with

```text
for every n and every stack pi:  E_coins[H - N] <= (18/11 - delta) n - start_cost(pi) - C.
```

Since `start_cost <= 1.5 n + O(1)`, it would suffice that
`E[H] <= E[N] + (3/22 - delta) n - C`. Measured: `H <= 0.032 n` on every stack
grown against it, `N` about `0.2 n`. (`B = 0` is now proved, Lemma B.)

## 3. Proved statements

All in `notebook/gap-potential.md` unless named; each has a replay test.

| statement | content | test |
| --- | --- | --- |
| Theorem R (`two-pairings.md`) | `f <= t + 2 r_t + 4`; a play that never cuts inside a run ends at one cyclic run and finishes in at most 6 flips | `tests/test_two_pairings.py` |
| gap potential identity (7) | `t = 2 (r_0 - 1) - Phi_end`, `Phi = glues - wasted flips + sum g(L)`, `g(L) = floor((L - 1)/2)` | `tests/test_gap_potential.py` |
| step values (7) | waste -1; glue in a gap of length at most 2: +1; end glue in an even gap +1; odd end glue, parity split 0; odd gap into two even gaps -1 | same |
| Lemma A (2) | each fixed repair's final glue is available | same |
| Lemma T (`randomized-run-game.md`) | lifting a run leaves no glue iff it is a trap; at most `2 rho` traps | `tests/test_randomized_run_game.py` |
| Lemmas J, J2 (7, 8), Lemma I (11) | which lifts glue a junction and how a flip moves its state; a run is brought up by at most 4 restart options | `tests/test_gap_potential.py` |
| Theorem C'' (19) | any never-break play: step total `>= N + R - W - B`; so `flips <= start_cost + (W - R - N + B) + 6` | same, nine players |
| mode 11 identity (19) | for mode 11, `W - R = H` | same |
| **Lemma H** (20, new) | a stuck position is fully hostile iff every valuable edge has its upper endpoint at the top of a long upper run | exhaustive `n <= 12` (C) and `n = 9` (independent Python), 0 disagreements |
| consequences of H (20, new) | at a fully hostile position: valuable edges at most long runs; top run long; its bottom faces a single value in an odd gap of length at least 3 | via Lemma H |
| **Lemma R** (20, new) | at a fully hostile position, flipping the top run alone is followed by a glue; so every wasted flip of mode 11 is followed by a glue | exhaustive check `n <= 10` |
| **Lemma B** (26) | a player that glues by the parity rule never makes a glue worth -1: whenever one is available, so is one worth at least 0, which the rule prefers; hence `B = 0` for modes 4, 5, 11, 13, 15, 16, and for mode 11 `S <= G/2 + H + (gaps_0 + E_0 + 2)/2` | exhaustive `n <= 11` (C) and `n = 9` (Python); 324 stack and mode pairs in plays |
| **Lemma P** (25) | a pair formation (two single values) is never a free repair's glue | replayed on plays, including after restarts |
| **Theorem E** (28) | if every fully hostile position with more than `R` runs escapes (meets no further one) with probability `>= p`, then `E[H] <= R + 1/p`; so `p` constant gives `1.5 n + O(1)`, and `p >= (22/3 + eps)/n` gives the record | proof (strong Markov property and Lemma R); exact escape chances at 10 and 11 pancakes |
| **Escape identity** (29) | the escape chances of the fully hostile positions a play meets add up, in expectation, to `P(H >= 1)`; so `E[H] = P(H >= 1) / (average escape chance)`, at most `1/p` of them have escape chance `>= p`, and `E[H] <= 1/p + E[number met with escape chance < p]` | exact at every stack of 9 and 10 pancakes; sampled on three stored stacks |
| **chain reduction** (21, new) | `E[H] <= R + E[fresh_{>R}] / (1 - q*_R)` for every stack, `q*_R` the worst one-position restart chain chance | proof only (a one-line tower-property argument) |

## 4. Conditional reductions (what would finish it)

1. The missing statement of section 2 gives the target theorem directly.
2. By the chain reduction it splits into two claims about mode 11:
   - (Q) for some fixed `R` and `eta > 0`, every fully hostile position with
     more than `R` runs has restart chain chance `q(F) <= 1 - eta`;
   - (F) the expected number of fresh fully hostile positions is at most
     `eta (3/22 - delta) n` plus the natural-presentation credit, up to `O(1)`.
3. (Q) is a statement about single positions with fresh coins. Evidence:
   exact maximum 4/7 over all stacks of up to 11 pancakes, hill-climbing
   maximum 0.58 at 20 pancakes. (F) is where the orientation question now sits.
4. *Restart form.* It would be enough, and the evidence allows it, that the
   bound holds when only the restarts are uniform and an adaptive adversary
   picks every glue tie and free repair: such an adversary reaches at most
   1.4 fully hostile positions per play on a 120-pancake stack grown against
   it (0.054 n on a 40-pancake one).
5. *Strong conjecture.* `sup over pi of E[H] = O(1)`: every attack so far,
   including concatenations of the worst small stacks, finds about one fully
   hostile position per play. With `B` bounded this would give expected flips
   at most `1.5 n + O(1)`. Recorded as a target for falsification, not as
   evidence of a record.

## 5. Refuted assumptions and counterexamples (kept as information)

| assumption | status | evidence |
| --- | --- | --- |
| mode 11's coins may be treated as adversarial (a deterministic bound) | **false** | an annealed 40-pancake stack where the adversary forces `H = 0.20 n` to `0.25 n` while the fair coins give `0.015 n` (section 21) |
| fully hostile positions are spaced by many glues | **false** | consecutive ones one glue apart under the adversary |
| every approach to a fully hostile position passes a natural presentation | **false** | 128 of 128 fresh ones on the stack grown against mode 9 had none |
| a free repair leads into a fully hostile position with probability bounded below 1 | **false** | stuck stacks of 10 and 11 with a single free repair that does (e.g. `0 1 3 8 9 2 4 5 7 6`) |
| the restart chain chance is small | **false** as stated | 0.58 at 20 pancakes (bounded below 1 is still open) |
| fresh fully hostile positions are rare whatever the coins do (a deterministic (F)) | **false** | 0.175 n on a 40-pancake stack when the adversary picks every coin; it needs all three kinds of coin |
| hostile gadgets add up along the stack | **false** for every gadget tried | 2 to 8 shifted copies keep about one per play |
| a restart is followed on average by a chain of more than 11/7 glues at every stuck position (would give the record directly) | **false** | the reversed-pair ladder `0 2 1 4 3 ...`, any size: every chain has one glue (gap-potential section 22) |
| a restart and its chain are worth at least -3/22 on average at every stuck position | **false** | exact minimum -1 at 10 pancakes; -0.97 at 30 pancakes with 26 runs |
| some credit by glue type (junction, split, even end, odd end; exact total by two conservation laws) is earned on average after every stuck position | **false** for every such credit with non-negative values | the ladder and the closed ladder with a gap of 5 (fully hostile at every size, 6 restart options, each followed by one glue worth 0) force `alpha >= 23/32 > 7/11` (gap-potential section 23) |
| every junction, from its appearance, expects fewer than 14/11 stalls (would give the record by section 24's reduction) | **false** | with mode 11's own coins, junctions expecting 1.47 stalls on a random 200-pancake stack and 3.3 on the stack grown against the coin; the average is 0.52 to 0.75 |
| an early phase of the play is easier than the whole play (stalls come late) | **false** | on the stack grown against mode 11's coin 27 of 47 stalls fall in the first 40% of the glues (section 27) |
| restarting over every run boundary, traps included, unlocks the closed junctions that traps protect and lowers the fully hostile count | **false** | as many or more fully hostile positions on all 7 stacks tried, slightly lower escape chances, slightly more flips (gap-potential section 30) |
| one fair coin per stalled junction for a fixed player | false (sections 9 to 13) | attack stacks per player |
| choosing the better of a stack and its inverse | false (14) | a self-inverse stack |
| fixing every stalled junction at once | false (17) | attack stacks |
| a fixed look-ahead depth repairs every stuck position | false (8) | stuck positions needing long repairs |
| a local potential certifies any explicit unit-game player | false (`alternating-graph.md`, `run-length-potential-no-go.md`, `run-type-pair-potential-no-go.md`) | fitted and held-out samples |

A failed search rules out only the family it searched: none of these rows says
the route is impossible.

## 6. Routes compared (2026-10-20)

| route | what it needs | assessment |
| --- | --- | --- |
| mode 11, chain plus fresh split (current) | (Q) and (F) | strongest: (Q) is a one-position statement; (F) is the open core |
| a deterministic player, or mode 11 with adversarial ties | a worst-case bound on the potential loss | dead for `H` alone (0.25 n forced), but the forced positions are paid by other +1 glues: no search has pushed mode 11's potential loss over the allowance, with adversarial coins (annealed, 40 and 80) or with fixed rules (grown to 160, at least 0.11 n below); the same search breaks mode 5 but misses mode 9's known weakness, so this is moderate evidence. Open and not refuted |
| restarts random, everything else adversarial | the restart form of section 4 | consistent with every search; the cleanest probabilistic structure (coins only at fully hostile positions) |
| more randomness at free repairs (restart with some probability even when a free repair exists) | (F) becomes a one-position statement too, if the extra restarts are cheap enough | untested; the cost of an unpaid restart is 1, so the rate must stay well below `0.136 n` |
| signed-run representation (`alternating-graph.md`) | a counting argument on signs of the valuable edges' upper ends | gives the language for (Q); no bound yet |
| earlier routes (unit game, attach players, case-tree descent) | a density bound on stuck tops or hard episodes | parked; each stops at the same recurrence statement (`alternating-graph.md`, section 1) |

## 7. Open items, in order

1. Find a potential that a uniform restart raises by 1 in expectation and an
   adversarial glue lowers by at most a small constant. The obstacle: one glue
   reverses a prefix and can flip the status of many valuable edges at once.
2. Prove (Q) for large `R`, or find a family where `q(F)` tends to 1.
3. Attack the strong conjecture with structured families (gadgets that
   survive being buried under other runs) rather than local search.
4. Attack the potential loss of mode 11 without coins with the objective that
   broke mode 9 (`rpb9_8`, Theorem 1's bound) and larger budgets; if it holds,
   look for an amortized proof for a fixed tie rule.

## 8. A second route: restarts in clean regions (2026-11-10)

Independent of the run game. Details and proofs: `research/2026-11-10-chain-lemma/README.md`.

| item | status | where |
| --- | --- | --- |
| Reduction: if in every clean region (all singles within a fixed radius) some nearby restart flip is followed by a chain of glues worth at least 12 published units, then `f(n) <= (18/11 - delta) n + C`, with the 2009 bound as a black box | **proved** | section 1.1 there |
| "Every restart in a clean region pays" (the missing lemma of `research/2026-11-10`) | **false** once the old top is counted: a seven-pancake pattern with best chain 3, and 3 is the exact minimum | section 1.2, `src/badviews.cpp`, `src/tiledirt.c` |
| the same without the old top | open; no closed tile of up to 14 values is a counterexample, but the least best chain falls 37, 31, 25, 18, 13 for 9 to 13 values; 22 counterexamples at 15 pancakes in the wrap-around model | section 1.2 |
| every clean restart has a chain worth at least 5 (old top aside) | **proved** for all `n` by exhaustive symbolic search, 50,434,611 cases | section 1.3 |
| "Some restart near every clean pancake pays" (statement H) | open, and the target; in every counterexample found, all other restart points pay | section 1.2 |
| proving H by tree search | not feasible: 28, 319, 507,497 distinguishable cases at targets 3, 4, 5, and H needs 12 | section 2 |

Next steps for this route: a search with clause learning instead of a tree, or a hand argument
that a bad restart point forces a good one next to it.
