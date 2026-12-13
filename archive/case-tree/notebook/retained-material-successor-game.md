# The retained-material successor game: the recurrence is real, and what beats it

2026-09-02. Everything here is machine-checked inside the certificate's own leaf semantics
(`src/rmsg.py`, `tests/test_rmsg_replay.py`, tables in `data/rmsg/`). No new bound is claimed.

## Verdict first

1. The published 18/11 controller has an exact recurrent cycle with net deficit at the
   near-record facet, realizable with hidden singletons only. No potential and no bounded
   credit can prove a coefficient below 18/11 for its actions. This is Outcome A of
   `persistent-block-recurrence-barrier.md`, now witnessed rather than conjectured.
2. The 1799/1100 route's live hard leaf `8-8c-n` recurs exactly through two P1 leaves. Its
   remaining obligation cannot be discharged by accounting alone. `8-8c-a` does not recur.
3. Cross-episode repayment (playing a better word at the next P1 because the controller
   still knows the P2's output attachments) works often but not always, and the adversary
   can bank spare free blocks to avoid it. Observing free ends at the successor closes one
   of the six remaining constrained cases at depth 1 and none of the other five at depth 2:
   the singleton comb reappears at the successor with the same failure profile at every
   level. So the observation-discipline controller does not close either. Section 7 says
   what this leaves.

## 1. The game

A state is a top-to-bottom list of units: an opaque possibly-empty gap, or a maximal run
given by its two end ids (equal ids for a singleton). Declared edges are known target
adjacencies between ends. Nothing the controller has ever seen is forgotten.

An episode: the adversary picks an archived leaf and an embedding of its initial pattern
into the state. Pattern blocks must map onto tracked blocks; pattern singletons onto
tracked singletons or onto fresh singletons placed inside gaps; pattern gaps absorb any
segment; gaps may be declared empty. An embedding counts only if replaying the leaf's cuts
on the combined structure reproduces the leaf's own merge sequence, so the configuration
really is dispatched to that leaf. Replay is the certificate's object-level prefix
reversal, self-tested on all 2,295 archived macros (`test_rmsg_replay.py`).

Fresh blocks are excluded because they are harmless. A block never tracked before is an
initial block, and each initial block lowers the initial potential by
`2(18m-1) - (24m-5) = 12m+3 = 1203` at `m = 100`, more than one hundred P2 deficits; a block
born by an accidental merge carries at least the same surplus. Hidden singletons are free,
and they are the adversary's only resource in this game.

Slack per leaf at `(1799, 2395, 1100)`: the 250 P1 leaves are exactly 0, the 308 deficit
leaves are `-11` (302 P2, five P1+P2) or `-22` (one 2P2), and the 1,737 remaining leaves are
at least `+92`. Any exact cycle is block-balanced, hence contains a P2, hence is negative.

## 2. The published controller recurs

From the state reached after `3-3a-o -> 3-1a-c-h` (four blocks, one hostile block-block
edge, two blocks with both ends free), the plays P1 `8-1c-e` then composition
`3-1c-j-i-h-j` return to the identical canonical state: 18 flips, 11 singletons, net `-11`.
The depth-3 search from `3-3a-o` found 207 pumps (`data/rmsg/pumps_published_from_3-3a-o.log`).

Census over all 308 deficit leaves' final states, depth 1, no fresh blocks
(`deficit_census_depth1.tsv`): 169 admit no zero-or-negative leaf at all and are repaid at
once by whatever follows, 123 admit only P1 filler, 16 admit a deficit leaf directly.

## 3. The route's hard leaf recurs

With moves restricted to the 250 P1 leaves plus `8-8c-a` and `8-8c-n`, the search from the
`8-8c-n` final state (two blocks, each with a singleton-attached top and a free bottom, plus
singletons `D` and `K`) finds 40 pumps at depth 3, among them the exact recurrence

```text
8-8c-n -> 3-1a-h -> 9-1a-d -> 8-8c-n
```

Replaying it with non-edge tracking (pairs that met at a non-merging junction may not be
declared adjacent later) still closes: 1,512 closing embeddings, 504 distinct combined
structures, no non-edge violated (`cycle_8_8c_n_closings.tsv`). The combined structure at the
second `8-8c-n` carries exactly the pattern's edges and nothing more, so the hard leaf is as
word-free at the recurrence as it was the first time.

After `8-8c-a` nothing with slack `<= 0` embeds; the only continuation without a fresh block
is leaf `1` (`+103`). That deficit is always repaid immediately.

## 4. Cross-episode repayment, and the spare-block counter

Every cycle through `8-8c-n` starts with a P1 that must use the P2's two output blocks
(only two blocks exist), and those carry two extra known edges: the singleton attachments.
Searching the 37 distinct combined P1 structures for a word with slack at least 11
(`record_case_search --debt=11`):

| outcome | count | meaning |
| --- | ---: | --- |
| 3 flips, total slack 298 | 16 | the three-boundary guard of `nested-9-9i-recurrence-and-guard.md` |
| 7 flips, total slack 92 | 15 | the Q-type replacement |
| 7 flips, total slack exactly 11 | 6 | repays the deficit exactly |
| no word at 150M best-first nodes, ceiling reached | 6 | `3-1a-a`, `3-1b-a`, `3-1b-h`, `3-1c-a`, `3-1c-ac-e`, `3-1c-l` |

The adversary's counter is to bank free blocks first (a P1 creates two free pairs per episode
for nothing) and to run the post-P2 P1s on those, leaving the constrained blocks as
spectators. In a sampled world with two spare blocks added to the `8-8c-n` final state
(`spare_p1_debt11_*.tsv`): of 64 spare-only P1 structures, 40 repay and 24 have no word at
30M best-first nodes; one of those was pushed to 150M nodes, reaching depth 8 of its ceiling 9
with nothing. So repayment cannot be guaranteed with the current actions, with or without
spares.

## 5. The mechanism

Two blocks joined by a target adjacency merge in one flip if the adjacency joins their top
ends, in two flips if it joins the upper block's bottom to the lower block's top or both
bottoms, and in three flips if it joins the upper block's top to the lower block's bottom:
the denied top. At the facet a block-block merge is worth 2395, so the three cases are
`+1295`, `+195` and `-905`. A singleton absorbed in one flip is `+699`, in two flips `-401`.
Leaf `8-8c-n` is one denied-top pair, one cheap hostile pair and one one-flip absorption:

```text
-905 + 195 + 699 = -11.
```

A denied top needs a block bottom that is still free when the landing block's outer end
receives its partner. Free block ends are the adversary's only ammunition, and P1
manufactures them two at a time at zero cost. Every other configuration in the game is
profitable for the controller.

## 6. Observation at the successor

The controller may observe any free endpoint for free before dispatching. At the six
constrained structures without a repaying word, observing one endpoint and searching all
children (`rmsg_observe_close.py`, `observation_level1_constrained_summary.txt`):

| structure | best endpoint | children | failing | of which fresh-singleton answers |
| --- | --- | ---: | ---: | ---: |
| `3-1c-ac-e` | two endpoints | 22 | 0 | 0 |
| `3-1a-a` | ep1 | 24 | 6 | 6 |
| `3-1b-a` | ep1 | 24 | 6 | 6 |
| `3-1b-h` | ep1 | 24 | 6 | 6 |
| `3-1c-a` | ep5 | 25 | 7 | 7 |
| `3-1c-l` | ep8 | 24 | 6 | 6 |

One structure closes at depth 1. The second observation level on the failing children of
the best endpoints (31 children, 5,183 grandchildren,
`observation_level2_constrained_summary.txt`) closes none of them. Every one of the 31
reproduces its parent's failure profile at its own best endpoint:

| level-2 structure family | best endpoint leaves failing | of which fresh-singleton answers |
| --- | ---: | ---: |
| children of `3-1a-a`, `3-1b-a`, `3-1b-h` (18 structures) | 7 | 7 |
| children of `3-1c-a` (7 structures) | 10 to 12 | 7 to 8, the rest fresh blocks |
| children of `3-1c-l` (6 structures) | 8 | 8 |

At level 1 the best endpoints of `3-1a-a`, `3-1b-a`, `3-1b-h`, `3-1c-l` left 6 or 7 failing
children, all of them fresh-singleton answers, and `3-1c-a` left 7, all fresh singletons.
(The kinds were first reported with a classifier that read canonical ids as insertion
order, which is wrong; the corrected rule counts endpoint ids added by the observation, and
the counts above are from that rule.) Observing one more endpoint therefore returns the same
shape one level down. This is the singleton comb of `HARD_LEAF_CLOSURE.md` reappearing at
the successor: the adversary answers the critical observation with a fresh singleton placed
where no word can use it, and the child is as open as the parent. No finite observation
depth closes it. Fresh-block answers, which a no-forgetting accounting would charge, are
never what keeps the best endpoint open; the singleton answers alone do.

The same experiment on the 24 spare-only P1 structures without a repaying word
(`observation_level1_spare_summary.txt`, 7,677 children) closes none of them at depth 1;
the best endpoint leaves between 2 and 10 failing children per structure. That run started
before the classifier fix, so its kind labels are not reported, but the closure verdict does
not depend on them.

### Commitment timing does not help either

Every result above uses lazy commitment: the adversary declares which block ends are
target-adjacent when a pattern embeds, after seeing the orientations the controller's flips
produced. Since the denied-top cost depends only on relative orientation, which any cut
between the two blocks toggles, an edge committed one episode early could be toggled cheap
by cuts the controller makes anyway. So the natural repair is to force commitment at
creation. Tracing the recurrence `8-8c-n -> 3-1a-h -> 9-1a-d -> 8-8c-n` shows why that
buys nothing: in all 1,512 closing embeddings, both hostile edges of the final P2 have ends
that first coexist as block ends only after the second P1's word. The adversary manufactures
the pairs and commits their ends in the same episode in which it uses them; the controller
never dispatches with the commitment known and the configuration still open. Early
commitment yields exactly the archived pattern.

## 7. What this leaves, and the program that would still be a record

The program below was the plan before the level-2 result. Stage B's lemma is now known to
fail in its natural form: the deciding answer is not the fresh block but the fresh
singleton, and singleton combs are self-similar under bounded observation at the successor
(section 6) exactly as at the hard leaf (`HARD_LEAF_CLOSURE.md`). Together with sections 2
to 4 this closes the whole family "case tree, observation splits, retained attachments,
repayment words, potential in singletons and blocks" at 18/11: every lever inside it has
now been tried against a concrete adversary strategy and lost. The stages are kept because
Stage A and C are reusable for any controller in the family, and because the exact place
where the comb wins is the specification of what a new idea must do differently: it must
make a hidden singleton chain cost the adversary something, which no run-count potential
does, or it must stop creating the denied-top configuration at all, which no never-break
local controller does.

### Stage A: fix the controller

- Actions: the archived words at every leaf; the route's replacement words at the 306
  deficit leaves that have them; the archived words at `8-8c-a` and `8-8c-n`, accepting
  the `-11`.
- Discipline: at every episode boundary, before dispatch, observe every block end whose
  partner is unknown, then singleton far sides up to a fixed depth `k`. The adversary's
  answers type each end: dangling singleton, singleton chain, tracked block end (hostile or
  friendly), or fresh block.
- Repayment: when the previous episode was a deficit, dispatch on the typed combined
  structure with a debt of 11 or 22 and play any word with slack at least the debt. The
  data above says such words are the guard (298), the Q word (92), or exact 11.

### Stage B: the finiteness lemma, which decides everything

The certificate must be finite, so it forgets material outside a window: the previous
deficit leaf's final structure, the current leaf's pattern, and typed attachments to depth
`k`. Forgetting only weakens the controller, so soundness is not the issue; charging is. A
fresh block in the window may be an initial block or a block whose ends were typed earlier
and then forgotten, so the certificate may not charge fresh blocks. The lemma to prove is
therefore:

> Every fresh-block answer inside the window is self-defeating for the adversary: the
> repayment word exists on the child structure without any margin from the block itself.

Evidence for it: fresh-block children were the majority of failures at observation level 1
for `3-1a-a`, `3-1b-a`, `3-1b-h`, and a fresh block's second end is the next thing the
discipline observes; hostile block pairs are worth `+195` to the controller. Evidence
against it: nothing yet, but the block-comb answer (fresh block, fresh block, ...) has not
been pushed to depth 3. If the lemma fails, the alternative is to bound live blocks by
strategy, consolidating hostile pairs promptly, which the facet rewards at `+195` each and
which would make "never forget" finite. If both fail, the potential-with-local-cases
paradigm is tight at 18/11 and the record needs block breaking or a global argument.

### Stage C: the certificate build

For every leaf, every typing of its anonymous block ends, and each debt in `{0, 11, 22}`,
verify a word with slack at least the debt, or an observation split of bounded depth whose
children all have one. Size: 250 P1 leaves times on the order of a hundred typings times two
debts, plus the deficit successors, times about 25 children per observation level. On the
order of `10^5` to `10^6` searcher runs, most of them seconds. This is Modal-scale (a few
thousand CPU-hours), not laptop-scale, and needs the one-container calibration the August
post-mortem asked for.

### Stage D: verification and the theorem

Independent replay of every word through `verify_gap_end_certificates.verify_path`; the
energy-game credit computation over the finite typed graph with the exact rational
Bellman-Ford of `record_cycle_oracle.py`; a termination rank for the zero-flip observations;
concrete model checking on all permutations through `n = 9`; then the LP over the certificate
to state the best coefficient it supports, expected `1799/1100` and possibly lower.

## 8. End-to-end routes to a record, ranked

Every route below has to pass the same last mile, which the repository already owns:
independent replay of every symbolic word (`verify_gap_end_certificates.verify_path`),
a coverage argument that every configuration meets a case (the audits behind
`compile_published_controller.py`), the exact rational cycle check
(`record_cycle_oracle.py`), a termination rank for zero-flip actions, concrete model
checking on all permutations through `n = 9`, and the fail-closed theorem gate. What differs
is the idea, and the first experiment that can kill it cheaply.

### Route A: block-interior cuts at the deficit leaves (local, cheapest to test)

Everything in this repository is never-break: cuts land on run boundaries only. The pin
proved above is a pin on never-break controllers. The denied top costs three flips because a
lower block's bottom end cannot be turned into a top end without reversing everything above
it; a cut inside that block changes the geometry. A split is expensive in the potential
(peeling one element off a block costs 1799, splitting a pair costs 1203) and every broken
adjacency must be re-formed later, so a split only pays if it replaces two restarts by one.
The P2 word has three restarts, so there is room.

- Algorithm: the route as it stands, plus split-aware words at the 308 deficit leaves.
- Proof: unchanged. Only the leaf words change, so the existing gate applies verbatim.
- Calculus: extend `record_case_search.cpp` with two split moves per tracked block, peel
  the top element or peel the bottom element (interior positions are not n-uniform). Each
  split branches on the block's length, two or at least three, and the word must pay on
  both branches, so the search becomes an AND-OR search for a strategy tree rather than a
  word. Split debt enters the potential exactly.
- First experiment, done for one peel (`src/check_one_peel_route.cpp`,
  `data/rmsg/one_peel_8_8c_a_8_5.tsv`): at the stubborn child `8-8c-a@8@5`, boundary
  reversals plus at most one cut immediately inside a block endpoint, in a relaxation that
  lets the controller choose the hidden length outcome, hold through the structural ceiling
  of 10. The best slack at any depth is `-11` at depth 6, which is the P2 word itself. So a
  single peel cannot repair that child even with the adversary's length choice given away.
- Remaining: two or more peels, and the other three children. Each extra peel costs at
  least 1799 more before it can help, and the one-peel graph never gets closer than `-11`,
  so this is close to dead.
- Compute if pursued: the four children are laptop-scale; all 308 leaves with observation
  children are a Modal-scale sweep (order `10^4` searcher runs).
- Verification: a split-aware `verify_path` and an extension of the concrete model checker,
  since splits are ordinary prefix reversals physically.
- Odds: about one in thirty after the one-peel hold.

### Route B: prefix-only 3/2 with Hunter's pairing potential (global, biggest payoff)

Hunter's potential pairs values `(0,1), (2,3), ...` and charges `3/2` per value whose partner
is outside its cyclic run plus `2` per partner-covered run; it proves `3n/2 + O(1)` with
prefix and suffix reversals. `THREE_HALVES.md` reports the prefix-only exhaustive facts:
through `n = 10` every permutation has prefix-only distance at most `nu - 2`, every checked
nonterminal has a paying macro of depth at most six, and the two deepest `n = 10` orbits lift
to arbitrary-length six-flip word identities. This is the only potential in the repository
with positive evidence for a coefficient far below `18/11`, and it is not a run-count
potential, so the P1/P2 pin does not apply to it as such.

- Algorithm: a Hunter-state controller: observe the partner structure at the top, play a
  paying macro (potential drop at least the flips), repeat; finish the single cyclic run in
  four flips.
- Proof: a finite case system over Hunter states with elastic gaps plus lifted parameterized
  cells for the unbounded families, then the standard last mile.
- First experiment, done: both audits recompiled with `MAX_N 12` and run at `n = 12`
  (`data/rmsg/hunter_gap_n12.tsv`, `hunter_paying_depth_n12.tsv`). The bound survives:
  every one of the 479,001,600 permutations has prefix-only distance at most `nu - 2`, and
  every nonterminal at most `nu - 3`, exactly as for `n <= 10`. So the conjecture
  `f(n) <= 3n/2 - 2` for even `n` now stands through `n = 12`. The kill criterion is the
  maximum shortest paying depth, and it moved from 6 to 7:

  | `n` | 4 | 6 | 8 | 10 | 12 |
  | --- | ---: | ---: | ---: | ---: | ---: |
  | maximum paying depth | 1 | 3 | 4 | 6 | 7 |
  | states at the maximum | 16 | 42 | 24 | 20 | 108 |
  | states at depth 6 or more | 0 | 0 | 0 | 20 | 9,612 |

  The depth grows about `n/2`, which is the signature that killed the `11/10` frontier, but
  the deep states are a vanishing fraction (108 of 479 million at depth 7). Their orbit
  classification (`hunter_paying_depth_max_orbits_n12.tsv`, 9 orbits of size 12) says what
  they are: seven orbits with two covered pairs and eight free values, two with three covered
  pairs and six free values, every one with potential drop exactly equal to its seven flips.
  At `n = 10` the two deepest orbits had two covered pairs with six free values and three
  with four. So the deepest states gain one free pair per step of `n`, not block length. The
  representative `0,1,5,7,2,8,3,9,4,6,10,11` is the `n = 10` interleaved relay
  `0,1,7,3,5,4,6,2,8,9` with a fourth free pair woven in, and its seven-flip macro pays
  exactly. A proof along this route therefore needs a parameterized relay lemma: `k`
  interleaved free pairs between covered pairs are resolved in `k + 3` flips with drop
  `k + 3`, for every `k`, in the style of the batched bad-join identity `P_r` of
  `THREE_HALVES.md`. It also needs a finiteness argument for everything below the maximum
  depth, where the counts are also growing (20 states at depth 6 for `n = 10`, 9,504 for
  `n = 12`). The exhaustive data supports the theorem; the proof shape is a relay lemma plus
  a case system whose size is not yet known to be bounded. Months, not days.
- Compute: `n = 12` is `479,001,600` states, laptop-scale in C with a byte per state; the
  case-system search is Modal-scale.
- Odds: about one in seven that the depth is bounded, and about half that the case system
  then closes; the payoff is `3/2`, which would be the largest improvement since 1979.

### Route B, sharpened: the debt is bounded, so the proof is a finite energy game

The growth of the maximum paying depth looked like the end of the local approach for
Hunter's potential. It is not, because depth and debt are different things. Along a sorting
path the debt after each flip is `d' = d + 1 - (nu - nu')`; a paying macro of depth 7 can
have running debt 3, and a sorting sequence with running debt at most `c` gives
`D <= nu - 2 + c` regardless of how long its self-paying prefixes are. So the right
question is the minimum, over sorting sequences, of the maximum running debt, and it is an
exact computation over all permutations (`hunter_debt.c`, a reverse fixpoint over
(permutation, debt) pairs with surplus clamped, which can only overstate the answer):

| `n` | 4 | 6 | 8 | 10 | 12 |
| --- | ---: | ---: | ---: | ---: | ---: |
| permutations needing debt 0 | 24 | 366 | 19,480 | 1,564,470 | not split |
| needing debt 1 | 0 | 354 | 20,816 | 2,058,380 | not split |
| needing debt 2 | 0 | 0 | 24 | 5,950 | all 479,001,600 within 2 |
| needing debt 3 or more | 0 | 0 | 0 | 0 | 0 |

Two corrections before building on this. First, that computation allows every prefix
reversal, including cuts inside a run; the symbolic game never breaks a run, and with
never-break moves the exact minimum running debt is 1, 2, 3, 3, 3 for `n = 4, 6, 8, 10, 12`
(`hunter_debt_neverbreak.c`; at `n = 12` one cap-3 fixpoint resolved all 479,001,600
permutations in 12 rounds), so the certificate has to be sought at credit 3, and the plateau
holds across three sizes in both move sets. Second, the plateau is what matters, and it holds in both move sets.

Every permutation through `n = 12` sorts within `nu - 2` flips with running debt at most 2 (at `n = 12` a single fixpoint at cap 2 resolved all 479,001,600 permutations in 12 rounds).
The debt-2 permutations are not one family: at `n = 10` they have anywhere from zero to four
covered runs, including pure interleavings of five free pairs. The plateau from 8 through 12 is
the fact that matters. The conjecture to prove is:

> There is a prefix-only strategy whose Hunter-debt never exceeds a small constant.

That is precisely the statement a bounded-credit energy game certifies, and the certificate
machinery exists in this repository (`reveal_game.py`, `reveal_core.cpp`,
`verify_reveal_game.py`, `model_check_reveal_policy.py`). What has to change is the state
language and the potential:

- Tokens carry a length class (`2` or `>= 3`) and, for length-2 blocks, whether the two
  values are partners; every block of length at least 3 is covered.
- Declared adjacencies are typed partner or non-partner, because a value has exactly one
  partner and one other cyclic neighbor and the potential only pays for partner joins.
- Observations ask for the partner of an end or for its non-partner neighbor.
- Potential `2nu = 3S + 4B`, flip cost 2 in the same units, credit cap 2 or 3 in flips.

Why this is a better game than the `18/11` one: the credit cap is two or three flips instead
of the six-to-twelve-flip bursts the published macros need, so the energy lifting has far
less to absorb, and hidden singletons buy the adversary nothing here, since joining two free
values pays its flip exactly and singletons can never deny. The adversary's only debts come
from bottoms of runs, and every run that denies is self-financing once its ends are joined
(a denied join costs 1, the absorption that follows on the same run pays 2 extra).

- First experiment, done: `n = 12` needs debt 2, like `n = 8` and `n = 10`.
- Prototype, built: `src/hunter_game.py` is the bounded-credit energy game in the pairing
  language (typed slots, length classes, junction and reveal outcomes, observation budget,
  forgets to a token cap, infeasibility propagation). `src/hunter_game_check.py` encodes
  fully tracked permutations and confirms the game's energies against the exact concrete
  debts where both use never-break moves. At token cap 3 every root is infeasible at
  credits 2, 3 and 4, and the infeasible set barely changes with credit (101,178 / 101,146 /
  101,146 of 115,492 states), so three tokens are an information limit, not a credit
  limit. Cap 4 runs at credits 2, 3, 4 were in progress when this was written.
- Next: the Hunter reveal game at caps 4, 5, 6 with credit 2 and 3. Days of engineering on
  the existing core, laptop-scale to start.
- Payoff if it closes: `f(n) <= 3n/2 + O(1)`, independently verified and model-checked
  through `n = 9` by the existing pipeline.
- Kill criterion: the required debt keeps growing at `n = 12`, or the reveal game needs a
  token cap that grows with the credit.

### Route B, the mathematics so far

**Ladder lemma (proved, uniform in k).** The never-break debt-3 states through `n = 10` are
uncovered ladders `L_k = [0] [2,1] [4,3] ... [2k,2k-1] [2k+1]`: every value is free and every
partner sits at the bottom of the next uncovered pair. Strategy: flip through `[2,1]` and
then the top run alone, which lands 1 on 0 and creates the covered engine `[2,1,0]` (two
flips, gain 1, debt 1). Then, for each remaining pair, the engine's free top end `2j` has
its partner `2j+1` at the bottom of `[2j+2, 2j+1]`; the three-flip maneuver (flip the engine
alone, flip through the pair, flip above the engine) makes the junction `2j+1 | 2j` and the
engine absorbs the pair: gain 3 for 3 flips, net 0, peak debt 3. The last partner is the
singleton `2k+1`, a top end: one flip, gain 3, net +2. Total `3k` flips against budget
`3k+1`, running debt at most 3 for every `k` (`src/hunter_ladder_lemma.py` replays
`k = 3..9`; the same cut sequence works each round, so the induction is immediate).

**Parity lemma (proved).** An aligned covered run spans values `2a..2b+1`, so its non-partner
neighbors are `2a-1` and `2b+2`. A run whose bottom end is `2b+2` must also contain `2b+1`
(impossible, it is inside the engine) or `2b+3`, its partner, hence is covered. So a denied
non-partner merge onto an uncovered run, the one move that costs 3 with no gain, can never be
forced from an aligned engine; denied non-partner merges are always between covered runs,
which is burnt-pancake territory (two flips per merge amortized, `restart-rate-attack.md`).

**Episode structure (argument, not yet a proof).** Keep a covered engine `W` on top. If its
top end is free with partner `p`: `p` a top end pays +2 (+4 if `p`'s run is covered); `p` a
bottom end costs the three-flip maneuver at net 0 with peak +2. Absorbing an uncovered pair
leaves `W` a new free end, so the chain continues at net 0 until a partner that is a
singleton or a covered run, which pays at least +2. `W` becomes aligned only after such a
paying join. From aligned: +1 onto a covered top end; -1 onto a free singleton or uncovered
top, which starts a chain; or a covered-covered merge. Every episode nets at least +1 with
peak 3. Once `F = 0` the covered runs are burnt pancakes and Cohen-Blum places them at two
flips each, exactly their potential, with bounded debt.

**Strong parity lemma (proved).** Call an end of a run P-coloured if its exterior neighbor
is its partner (then the end is free) and Q-coloured otherwise (then its partner is inside,
so the end is covered). Uncovered runs have length at most 2 and are exactly the pairs
`[2j-1, 2j]`, whose two ends are both P-coloured. An aligned covered run spans `2a..2b+1`;
its exterior neighbors `2a-1` and `2b+2` could only sit in uncovered pairs with `2a` and
`2b+1`, which are inside the run. So the exterior neighbors of an aligned engine are
singletons or values of covered runs, never of uncovered pairs. Two consequences: absorbing
an uncovered run always leaves the engine a free end, and the engine becomes aligned only by
absorbing a covered run.

**Bottom-engine accounting (proved per move).** Keep the engine `W` as the bottom run. To
absorb the value `v` exterior to `W`'s top end, bring `v` to the stack top (one flip if `v` is
a singleton or a bottom end, two if it is a top end, since a run reversed onto the top exposes
its old bottom) and flip everything above `W`. Nets, with gain = potential drop minus flips:

| move onto `W` | gain | flips | net |
| --- | ---: | ---: | ---: |
| P-join, source uncovered (singleton or pair) | 3 | 2 or 3 | +1 or 0 |
| P-join, source covered | 5 | 2 or 3 | +3 or +2 |
| Q-merge of a singleton, `W` aligned | 0 | 2 | -2 |
| Q-merge of a covered run, `W` aligned | 2 | 2 or 3 | 0 or -1 |

A chain of uncovered absorptions never goes negative, and by the strong parity lemma every
`-2` step is preceded by the covered absorption that aligned the engine, worth at least +2.
The uncovered ladder is the special case where every source is a pair with its partner on
top: 3 flips, net 0, peak +2 above the running debt, which is the observed 3.

**Where the argument still leaks, precisely.** Only through covered runs. First, an aligned
engine facing several covered runs that all present their top ends pays -1 per merge; this is
the burnt-pancake phase and needs Cohen-Blum's ordering (two flips per unit, `2B-2` total)
rather than one merge at a time. Second, an aligned engine with free pairs still elsewhere
cannot absorb them and must hand off to a new engine built from a free pair (up to -2) and
relocated to the bottom (-2 more), and it is not yet shown that the covered absorptions
causing the alignment always pay for the hand-off. Both are statements about finitely many
covered runs near the engine, which is what the bounded-credit certificate decides.

**Proof architecture (the reduction).** Once `F = 0` the covered runs are oriented intervals
of `Z_n` and never-break prefix flips act on them exactly as on burnt pancakes; Cohen-Blum
sorts `m` burnt pancakes in at most `2m - 2` prefix reversals, and our terminal set (any
single cyclic run) contains theirs. So Phase 2 costs at most `2B_1 - 2`, its potential
exactly, and the theorem `f(n) <= nu_0 - 2 + c` reduces to a budget identity for Phase 1:

> join every pair with total cost at most `3F_0 - 2(B_1 - B_0) + c`.

No running-debt condition is needed in Phase 2. In Phase 1 each join contributes 3 to the
budget minus 2 per net new covered run, and the moves net (gain minus flips): new run from
two uncovered pieces 0/-1/-2 by type; join onto a covered run +1/0 from the bottom engine,
+2 at the top when the partner is a top end; P-join merging two covered runs +2 to +4;
aligned Q-step onto a singleton -2; covered-covered Q-merges are Phase-2 moves and are
deferred to Cohen-Blum rather than paid one at a time.

**The adversary's arsenal, priced.** Singleton seas: top-level TT chases at net 0, then
Phase 2 exact. Uncovered ladders: engine absorption at net 0 per pair with peak 3 (ladder
lemma). Denials by covered pairs: profitable. Aligned engine facing a singleton: -2, but by
the strong parity lemma the engine aligns only by absorbing a covered run, worth at least +2
first. The single uncatalogued interaction is the hand-off: an aligned engine with free pairs
remaining but none exterior to it, where a new engine has to be started (up to -2) and
Phase-2 merges interleaved.

**The finite object that decides it.** Because engine moves are position-independent (bring
`v` to the top in one or two flips, flip everything above the bottom engine), the state a
strategy needs is small: the top region up to a token cap, the colour of the engine's top
end, and a credit at most `c`. The adversary's answers about `v` are constrained by the
parity lemma. This engine game, not the general reveal game, is the certificate to solve;
if it closes at credit `c` and cap `k`, then `f(n) <= 3n/2 + c + O(1)` with every transition
replayable by the existing verifier and model checker.

**What is left, and it is finite.** Two things: the Phase-0 rule for creating the first
engine without arriving at debt 2 (a three-flip denied first join does), and the interleaving
of burnt-pancake merges with pair-joining. Both are bounded-window case analyses, which is
what the bounded-credit certificate exists for. The `n = 12` never-break fixpoint kept the maximum at 3, so the certificate's target
is credit 3.

### Route C: prove the pin as a theorem (not a record, but the honest next paper)

The recurrences of sections 2 and 3 and the comb of section 6 are a complete adversary
strategy against never-break local controllers whose accounting is a run-count potential
with bounded credit. Making that a theorem needs the physical realization (lazy assignment
of the hidden material, dispatch uniqueness from the audited partition) and a statement of
the controller class. It would explain why the constant has not moved since 2009 and tell
the next person what not to try.

### Why the other candidates are not routes

- Richer potentials over orientation, adjacency type, distance, or attachment: unsound for
  long flips. A prefix reversal changes the type of every edge crossing the cut, the number
  of crossing hidden edges is unbounded, and the adversary chooses them.
- Run-length or block-size weights: `run-length-potential-no-go.md`, and equivalent to
  reweighting `S` and `B` in the worst case.
- More tracked tokens or a deeper reveal game: the comb is self-similar, so extra tokens
  spent on singleton chains buy nothing, and extra tokens spent on blocks reproduce the
  champion's cap.
- Deferring block merges to a final burnt-pancake phase: the anti-oriented ladder costs two
  flips per merge (`restart-rate-attack.md`), and at the facet weights deferral gives exactly
  the same `-11` as the P2 word.
- Chain absorption: two flips per comb singleton, `-401` each.
- Observation discipline and typed attachments: section 6.

## 9. Caveats

- The recurrences are strategies against leaf patterns. A physical permutation family
  follows by lazy assignment, and dispatch uniqueness is the audited partition, but neither
  was executed end to end here.
- Non-edges were checked along the replayed cycle only, not inside the pump search.
- "No word at N nodes" is a search limit, not a proof of absence, except where the
  exhaustive search reached the structural ceiling.

## Reproduce

```bash
c++ -std=c++20 -O3 -DNDEBUG -march=native src/record_case_search.cpp -o record_case_search
python3 -m pytest -q tests/test_rmsg_replay.py
python3 src/rmsg.py data/published_18_11_certificate.txt.gz --start 3-3a-o --depth 3 --allowed "slack<=0" --workers 12
python3 src/rmsg.py data/published_18_11_certificate.txt.gz --start 8-8c-n --depth 3 --allowed p1hard --workers 12
python3 src/rmsg_census.py data/published_18_11_certificate.txt.gz
python3 src/rmsg_cycle_probe.py data/published_18_11_certificate.txt.gz 8-8c-n "3-1a-h,9-1a-d,8-8c-n"
./record_case_search "<tokens>" "<edges>" 20 10 --debt=11
SEARCHER=./record_case_search WORKERS=12 python3 src/rmsg_observe_close.py <structures.tsv> <fails.tsv>
```
