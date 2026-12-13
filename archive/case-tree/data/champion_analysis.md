# Structural analysis of the published 18/11 leaf certificate

Source: [external case file](../PUBLISHED_18_11.md#setup) at `data/published_18_11_certificate.txt.gz` (2,296 leaf macros, 15,915
transitions), replayed through the grammar of
`src/verify_published_certificate.py` (verifier passes: 558 zero-slack, 1,738
strict-surplus leaves, max macro length 12). This document extracts the
structural requirements of the published proof to parametrize the reveal game
of `GAME_PROOF.md` / `src/reveal_game.py`. Analysis scripts were run from the
session scratchpad and are not committed; every number below is recomputable
from the certificate plus the verifier's parser (see "Reproduction" at the
end).

Terminology bridge: a certificate "object" is a whitespace-separated token of
a state line with `|` also acting as a separator. `_` is an anonymous gap,
a lone letter is a singleton run, anything containing `~` is a block (a run of
length at least 2). Consecutive letters (B and C, S and T) are declared
target-adjacent; that letter convention is the certificate's declared-edge
set. `b`, `s`, `f` below are the score-line columns: delta blocks, delta
singletons, flips (final minus initial).

## 1. Tracked entities per leaf case

Object count never increases inside a macro (flips preserve objects, every
contraction merges two into one), so the initial state is the per-case maximum.
Verified for all 2,296 cases.

Simultaneously tracked objects (singletons + blocks, gaps excluded):

| objects | 2 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 |
|---|---|---|---|---|---|---|---|---|---|
| cases | 6 | 38 | 147 | 342 | 621 | 484 | 447 | 91 | 120 |

- **Maximum: 12** (largest case `8-1b-e-i-i-u-a`: 7 singletons + 5 blocks).
- Median 8; 90.8% of cases need at most 10; only 211 cases exceed 10.
- The six 2-object cases are the base sections 1, 2, 4, 5, 6, 7.

Including anonymous gaps (positional entities): mode 14, maximum **21**
(12 objects + 9 gaps). Gaps per case range 2 to 9 and are exactly constant
along every macro (0 of 2,296 cases vary; contractions never touch gaps).

Named endpoints and adjacencies:

- Distinct letters per initial state: 6 to 14 (max letter used: Y).
- Cross-object declared adjacencies (consecutive-letter pairs living in
  different objects, the analog of our edge set): 1 to **8**, in initial
  states and in every later state. On top of that, 0 to 2 within-object
  consecutive-end pairs occur per initial state; those are length-2 blocks
  (pair and interior coincide), which our language carries inside the token,
  not as an edge. The only letter ever appearing mid-block is the `*` marker
  neighbor in `9-1c-p` (`~G*H`).
- Blocks routinely have anonymous ends. Census over all 25,099 state lines:
  70,574 block instances, of which 21,445 have two labeled ends, 46,383 have
  one, and 2,746 have none. 69.6% of block instances carry at most one live
  endpoint name.

Working set (objects that ever merge or sit at a flip junction, tracked
through the macro): maximum **10**, mode 7. The remainder are spectators
(0 to 9 per case; 712 cases carry exactly 1, 529 carry none). Spectators
never touch a junction; they exist because the (unarchived) case tree had to
observe them to know which leaf applies.

Game-language cost: with our (u,v) tokens every block needs 2 ids, so the
leaf states need up to **18 endpoint ids** (mode 12), within `MAX_NODE = 32`.

## 2. Macro structure

Flips per macro (15,915 total, mean 6.93):

| flips | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 12 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| cases | 1 | 4 | 26 | 87 | 38 | 120 | 741 | 613 | 250 | 97 | 296 | 23 |

The single 0-flip case is `9-1c-p`, the unique `*` induction discharge
(deletes one placed singleton, slack 18, the largest in the file).

Merge events per macro (9,458 total: 1,763 singleton+singleton, 4,142
singleton+block, 3,553 block+block; the other 6,457 transitions are pure
flips):

| merges | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---|---|---|---|---|---|---|---|---|
| cases | 1 | 30 | 111 | 436 | 1056 | 320 | 320 | 22 |

**No macro ever splits or breaks a block.** Verified by an independent
object-level replay of all 15,915 transitions: reversing the prefix object
list (each object character-reversed) reproduces the verifier's character
flip exactly, and every non-pure transition merges exactly two positionally
adjacent objects into one, always at the junction the flip just created
(offset 0 in all 9,458 merges), never consuming a gap, never increasing the
object count. Cut depth reaches 20 entities; all 635 depth-1 flips reverse a
block top in place (orientation fix), never a singleton no-op.

Accounting vectors. 31 distinct (b, s, f) vectors occur. The most common:

| (b, s, f) | cases | slack = -(24b+18s+11f) |
|---|---|---|
| (-1, -3, 7) | 570 | 1 |
| (-2, -1, 6) | 302 | **0** |
| (-1, -5, 10) | 273 | 5 |
| (1, -5, 6) | 250 | **0** |
| (0, -5, 8) | 187 | 2 |
| (0, -4, 6) | 184 | 4 |
| (-1, -2, 5) | 112 | 3 |

Tight vectors (24b + 18s + 11f = 0), 558 cases total:

| tight vector | cases | reading |
|---|---|---|
| (1, -5, 6) | 250 | 5 singletons consumed, net +1 block, 6 flips |
| (-2, -1, 6) | 302 | 2 blocks + 1 singleton consumed, 6 flips |
| (-1, -6, 12) | 5 | = (1,-5,6) + (-2,-1,6) |
| (-4, -2, 12) | 1 | = 2 x (-2,-1,6) |

The two 12-flip tight vectors are exact compositions of the two 6-flip
primitives. Slack distribution overall: 558 at 0, 573 at 1, then a long tail
to 13 plus the single 18. Near-tight matters too: 49.3% of all leaves sit at
slack <= 1, and the slack-1 mass is almost entirely one vector, (-1, -3, 7)
with 570 cases.

## 3. The 558 zero-slack cases

These are the binding constraints of the record: leaves where the potential
drop pays for the flips with equality, 66 potential in 6 flips (or 132 in 12).
They reduce to exactly two 6-flip break-even primitives:

**P1, the singleton chase: (1, -5, 6), 250 cases, working set 7-8 objects.**
Edit mix 2 ss + 1 sb + 1 bb + 2 pure flips (238 cases) or 1 ss + 3 sb + 2 pure
flips (12 cases). Four merges in six flips, 1.5 flips per merge. Drop
2x12 + 18 + 24 = 66 (or 12 + 3x18). This is the generic chase that pairs up
loose singletons; it is tight because ss merges are the cheap kind (12 each).
Example `3-1a-a`.

**P2, block consolidation: (-2, -1, 6), 302 cases, working set 4-7 objects.**
Edit mix 1 sb + 2 bb + 3 pure flips. Three merges in six flips, exactly 2.0
flips per merge, drop 18 + 2x24 = 66. This is the endgame gait: rich merges
(24 each) but a pure flip spent before each one. Examples `3-1a-p`, `9-9c`,
and all eight 12-object zero-slack cases (`8-1b-h-*`, which are P2 plus 5+
spectators). No macro in the entire file does worse than 2.0 flips per merge.

**Compositions, 6 cases at 12 flips:** five (-1, -6, 12) cases
(`3-1c-j-i-*`, a P1 chase flowing into a P2 consolidation, working set 9-10,
the deepest binding chains in the file) and one (-4, -2, 12) case
(`3-3h-m-p`, P2 twice).

Shared profile of the 558: initial objects 5 to 12 (90.5% at most 9), gaps 3
to 9, flips per merge in {1.5, 12/7, 2.0}. They are
spread across all three big families, sections 3 (171), 8 (200), 9 (187),
roughly 18-30% of each family: the binding rate is global, not a corner case.
Section naming matches Gates-Papadimitriou: the six singleton sections 1, 2,
4, 5, 6, 7 reproduce GP's surplus locals exactly (arithmetic cross-checked
against `data/gp_case_accounting.tsv`), and the three expanded families 3, 8,
9 are precisely GP's three debt cases, each pre-paid by chasing before the
debt move.

What a better proof must do differently: beat P1 or P2 or route around them.
Concretely, either pair singletons at better than (5 consumed, +1 block) per
6 flips, or consolidate blocks at better than 2 flips per merge, or show the
case tree never has to take these shapes unboundedly often. Every leaf in
this file respects 2 flips/merge as a hard worst case, so the improvement
frontier is merge quality (which types), not merge frequency.

## 4. Translation to the reveal game

The leaf language maps nearly one-to-one onto `cyclic_cases.Case`:
objects to tokens in order, `_` to `None` gaps, lone letter to (u,u), block
to (u,v), consecutive-letter naming to declared edges, `|` to the flip
boundary argument, and both languages are top-anchored with orientation
carried by character order / endpoint order. Merge economics coincide
exactly: at (A, B, c) = (18, 24, 11), `Weights.merge_drop` gives 12 (ss),
18 (sb), 24 (bb), the same three constants the published accounting uses.

**Token cap estimate:**

| cap | expresses |
|---|---|
| 8 | both 6-flip zero-slack primitives' working sets (P1 needs 8, P2 needs 7) |
| 10 | all working sets incl. 12-flip compositions; 90.8% of leaves verbatim; 98.4% of zero-slack leaves verbatim |
| 12 | every leaf state verbatim (spectators included) |

Current reveal-game runs use cap 4-5; the published strategy needs roughly
double. Cap 10 is the honest target: spectators beyond the working set are
exactly what our `forget` action is for. Auxiliary limits are safe:
gaps <= 9 so positions <= 21 (< `MAX_TOKENS` 32), endpoint ids <= 18
(< `MAX_NODE` 32), declared edges <= 8. Their adjacency relation is a
subgraph of the value path 1..n, so it is automatically a union of paths:
the forest and degree-capacity invariants of `cyclic_cases.validate` hold
for every translated state.

**Extra state features:**

- Orientation: none needed, both languages carry it.
- End-position: none needed for the states themselves (top anchoring matches;
  their invariable trailing gap is just the unexplored bottom of the stack).
- Adjacency-pair types: none needed, the edge forest already expresses the
  consecutive-letter relation; note their alphabet silently embeds all edges
  in one global linear order, which our forest does not require (we are
  strictly more general, at a state-dedup cost).
- One genuinely missing move: **endpoint anonymization** (forget one endpoint
  id but keep the token). 69.6% of their block instances run with at most one
  labeled end; our game can only forget whole tokens, so at cap 10-12 we
  carry dead ids the published proof deliberately drops, and canonically
  distinct states that their language identifies. Not needed for
  expressibility, but likely decisive for state-count at cap >= 8.

**Translation caveats:**

1. Path vs cycle. The published proof sorts the line: the trailing gap is the
   stack bottom, values 1 and n are special line ends, and the unique `*`
   discharge places an element in final position and recurses on n-1. C_n has
   no final position; our analog is the spanning-cycle sink with the 4-flip
   correction. Leaf-local accounting ports unchanged; the discharge does not.
2. Determinism split. All 2,296 macros are internally deterministic: every
   merge is forced by a declared adjacency and every pure flip is a
   known-non-merge. All adversarial branching lived in the unarchived case
   tree. In our game the same strategy is observe-heavy phases followed by
   6-12 flip deterministic bursts, so feasible credits must bridge up to 12
   flips of zero net drop; a credit cap of a few flips of debt is too small,
   and the 12-flip compositions bound the burst length any credit argument
   must absorb.
3. Micro-costs. At exactly (18, 24, 11) the 558 break-even leaves become
   strictly negative once observations cost micro-units. If the tree hits
   them unboundedly often (their density suggests yes), exact 18/11 is
   infeasible in our charged game by design. Reproducing the record needs a
   ratio target strictly inside 18/11, or micro-cost-exempt observations;
   beating the record (the actual goal) is unaffected.
4. Coverage. The file certifies leaves only
   (`case_tree_coverage_verified: false`). Frequency claims about how often
   any leaf recurs, including the zero-slack ones, are outside the artifact.

## Reproduction

- Baseline: `python src/verify_published_certificate.py
  data/published_18_11_certificate.txt.gz` (all counts above cross-checked
  against its report on 2026-08-09).
- The distributions here come from two scratchpad scripts that import the
  verifier's parser (`parse_certificate`, `classify_transition`,
  `raw_prefix_flip`, `object_counts`) and add: object segmentation with `|`
  as separator, an object-level flip-and-merge replay (asserting the
  2-into-1-at-junction property on every transition), per-case entity and
  working-set tracking, and (b, s, f) vector tabulation. Any re-run only
  needs those verifier functions plus the tables in this file to check
  against.
