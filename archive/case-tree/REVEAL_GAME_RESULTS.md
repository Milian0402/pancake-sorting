# Reveal game results

## The clean-accounting era (2026-08-17, supersedes the frontier below)

Separating physical flip cost from zero-cost symbolic bookkeeping showed that
the old `1.8` frontier was a micro-cost artifact. The current retained clean
bounds pass solver generation, independent replay (including the zero-flip
acyclicity check), and concrete model checking over every permutation through
`n = 8`:

| ratio | weights | cap | states | status |
| --- | --- | ---: | ---: | --- |
| 7/4 = 1.75 | (7,9,4) | 4 | 3,754 | VERIFIED three layers |
| 12/7 = 1.714 | (12,16,7) | 4 | 8,861 | VERIFIED three layers |
| 5/3 = 1.667 | (5,7,3) | 4 | 7,570 | VERIFIED three layers (1979 parity) |

Exact replay and model-check commands are in
[GAME_PROOF.md](GAME_PROOF.md#reproduce-the-retained-clean-certificates).
The clean certificates above are the current positive results. The frontier
and cap-search notes below are retained as a dated micro-cost campaign log and
must not be read as the clean-accounting frontier.


Historical running record of machine-closed bounds from the reveal game of
[GAME_PROOF.md](GAME_PROOF.md). A row here means: the energy-game solver found
bounded credits, `verify_reveal_game.py` independently re-derived every outcome
set and inequality, and (where noted) `model_check_reveal_policy.py` played the
certified policy against every concrete permutation of the listed sizes with
zero coverage or accounting failures. Each certified row proves

```text
f(n) <= (A/c) n + O(1)
```

unconditionally; the token cap only bounds which strategies the game can
express, never the validity of a closed certificate.

## Machine-closed bounds (historical micro-cost accounting)

| ratio `A/c` | weights `(A, B, c)` | token cap | certificate states | verified | model checked |
| --- | --- | ---: | ---: | --- | --- |
| `3` | `(3, 4, 1)` | 3 | 401 | yes | all permutations `n <= 8` |
| `2.05` | `(41, 41, 20)` | 3 | 234 | yes | |
| `2.0333` | `(61, 61, 30)` | 3 | 234 | yes | |
| `1.8571` | `(13, 17, 7)` | 3 | 270 | yes | |
| **`1.8`** | `(9, 12, 5)` | 3 | 270 | yes | all permutations `n <= 9` |

The full ladders are in `data/reveal_descent_cap3.jsonl` and
`data/reveal_descent_cap4.jsonl`; certificates in `data/reveal_certificates/`.

Two regimes appeared at cap 3. With `B = A` every rung down to `2.033` closes
and every sub-`2` rung fails: that is the classical chase (two flips per
merge, all merge kinds worth the same), which is exactly break-even at ratio
`2` and cannot pay the observation micro-costs there. Confirmation: `2/1`
with micro-costs disabled is feasible with zero infeasible states, so the
machine plays precisely the classical `2n` algorithm at those weights.

With `B` near `4A/3` the same cap goes strictly below `2`: block-block merges
then subsidize the singleton phases. The machine settled on the same
block-to-singleton weight ratio as the published `18/11` analysis
(`24/18 = 4/3`) with no knowledge of it. The `1.8` certificate at cap 3 has
270 states and its policy already juggles a second pending chase target when
the adversary hides a neighbor at the bottom end of a block.

## Historical micro-cost frontier

- Cap 3: `1.8` closed; `7/4 = 1.75` refuted across the full block-weight
  sweep and `12/7` likewise (eager solver, definitive at this cap). The cap-3
  frontier is exactly `1.8`.
- Cap 4: `1.8` closed lazily in 37 s (84k explored states); the eager descent
  independently re-closed the ladder through `2.033` so far.
- Cap 5: `1.8` closed lazily in 47 s (386k explored states, 50-state
  certificate).
- Cap 4 is now completely mapped: its frontier equals cap 3's at exactly
  `1.8`. Refuted at cap 4 by exact full-space saturation: `13/8` at
  `(13, 18, 8)`, `18/11` at the published weights `(18, 24, 11)`,
  `12/7` at `(12, 16, 7)`, and `7/4` at both `(7, 9, 4)` and `(7, 10, 4)`,
  shown by
  the compiled lazy solver saturating the entire 543,641-state cap-4 space
  (the exact eager state count, a free generator cross-check) and proving
  infeasibility. Also
  refuted at cap 4: `5/3` at the Gates-Papadimitriou weights `(5, 6, 3)`
  and at `(5, 7, 3)` is infeasible over the full 543,641-state game (eager
  solver, 69 and 75 minute proofs, identical infeasible cores). Gates-level
  play provably needs more than four tracked tokens in this language, which
  matches the hand estimate of five to six.
- Open at current budgets: a systematic cap-5 sweep
  (`data/reveal_cap5_budget_sweep.log`) left `7/4`, `12/7`, `5/3`, `18/11`,
  and `13/8` all unresolved at a 600k-state exploration budget: no
  certificate found, no infeasibility either (the optimistic measures stay
  low). Unseeded lazy exploration wanders too broadly at these ratios; the
  next levers are certificate-seeded warm starts (running), larger budgets in
  a compiled implementation, and state-language upgrades.

## Historical cap-5 notes

**Correction (2026-08-17, via PR #9's critical-cycle oracle):** the cap-5
`5/3` refutation below is an artifact of the micro-cost accounting, not a
structural fact. The micro-costs charge observation and forgetting against
the same potential that pays for flips, so an exactly break-even flip
policy cannot also pay them forever. With termination separated from flip
accounting (zero-flip subgraph acyclic, flips priced alone), the committed
cap-5 certificate `lazy_9_12_5_cap5.tsv` is EXACTLY `5/3`: its fixed-policy
optimum is `(5, 7, 3)`, pinned by primitive cycle vectors `(2, -1, 1)` and
`(1, 1, 4)`. Verified here by PR #9's independent checker (ratio `5/3`,
50 states, zero slack). The pipeline therefore reaches Gates-Papadimitriou
parity at cap 5. The claim "Gates-level play needs at least six tokens" is
retracted; what follows is kept as originally written for the record.

Refuted at cap 5 (in the micro-cost game; see correction above): `5/3` at
both Gates-Papadimitriou weight vectors
(`(5, 6, 3)` and `(5, 7, 3)`), by divergence of the sound optimistic
measure at 25M explored states under the 64-flip credit bound. Gates-level
play therefore needs at least six tracked tokens in this language: the
third consecutive cap where the required structure has been measured
exactly. The night chain's full tally: `12/7`, `13/8`, and `18/11` open at
12M-state budgets; `5/3` refuted outright; `1.8` remains the best closed
bound and holds at caps 3, 4, and 5.

`12/7`, `13/8`, and `18/11` are each open at a 12M-state budget
(15-to-40-minute decisions with the serialized coarse-arithmetic solver):
neither certificates nor refutations at that exploration size. `5/3` is genuinely contested at cap 5: both Gates block weights are open at
a 12M-state exploration budget (neither certificate nor refutation; the
safety screen passes repeatedly, meaning candidate strategy skeletons keep
assembling). `1.8` remains closed at cap 5. The remaining rungs are being
decided with the warm-start checker.

## Scaling notes

- The eager solver prices the full game per weight vector: cap 4 (543,641
  states) takes about 50 s to generate and 40 s to solve when feasible;
  infeasible vectors cost minutes. PyPy is 3x on the solve loop.
- Certificates are tiny compared to the games (270 of 13,806 states at cap
  3), so the lazy solver (optimistic and pessimistic measures over an
  explored fringe, expanding only where the optimistic policy walks) reaches
  caps the eager solver cannot enumerate: it closes `2.05` at cap 6 in
  seconds exploring 14k states. Its infeasibility verdicts are bounded no-gos
  by construction, which is all any finite cap gives.

## The leaf-swap siege: reopened (corrected 2026-08-23)

The record reduces to 252 leaves of the published proof failing 13/8
arithmetic; replacing all of them would re-prove the theorem at 13/8 with
the champions' coverage untouched.

- **At least 74 of 252 are cracked**, every replacement independently
  replay-verified (zero verification failures; the first door,
  8-1b-h-p-l, pays 52 against the required 48 with a genuinely different
  maneuver than theirs).
- **No remaining leaf is currently proved unswappable.** The old
  depth-limited DFS used a path-independent `seen` set. A longer arrival could
  suppress a later shallower arrival with more search depth remaining. It also
  printed `holds` after exhausting its memory cap. Rerunning the 61 deepest
  cases with depth-aware revisits found 14 new replacements; the other 47 hit
  explicit resource limits. The 131 structural-ceiling cases depended on the
  same incomplete search baseline and must also be rerun.

[Setup](PUBLISHED_18_11.md#setup) rebuilds the historical candidate set in
`data/survivors_192.tsv`. The 13/8 leaf-swap route remains open and still needs
178 additional replacements or a broader accounting argument.

## Historical campaign status (2026-08-11)

The full arc, each stage machine-verified and committed:

1. **Proven bound: f(n) <= 1.8n + O(1)** via the reveal game, closed at
   token caps 3, 4, and 5, independently verified, model-checked against
   every permutation through n = 9.
2. **Exact impossibility map**: everything below 1.8 refuted at cap 4 by
   full-space saturation (including the published 18/11 and 13/8 weight
   vectors); Gates' 5/3 refuted at cap 5 at both his weight vectors under
   the 64-flip credit bound. First measurements of their kind.
3. **The champion decoded**: the published 18/11 proof's complete case
   artifact translated and analyzed (data/champion_analysis.md): effective
   token cap 10-12, record pinned by two 6-flip motifs across 558 tight
   cases; their case language maps one-to-one onto this repository's.
4. **The pairing attack** (PAIRING_ATTACK.md): Hunter's pre-pairing married
   to the champion methodology; eight measurement iterations; six
   self-caught accounting holes, zero false claims; final verdict: the
   paired local calculus is pinned at exactly 2.0 - a sound negative that
   redirects effort to inherited structure rather than rival calculi.
5. **The forward plan**: parity-then-perturb. Rebuild 18/11 inside this
   framework (the gap-topped language lift makes champion play expressible;
   the target provably exists), then perturb its 558 tight cases downward -
   any single improvement anywhere is a new record.

## Honest status

The retained clean certificates prove `7/4`, `12/7`, and `5/3`; the last
matches Gates-Papadimitriou's 1979 coefficient. They do not match the published
`18/11` coefficient and do not beat the record. The micro-cost refutations and
frontiers preserved above describe the retired accounting model, so they do
not establish clean-accounting impossibility results.
