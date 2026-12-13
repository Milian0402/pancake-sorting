> **Historical archive, August to November 2026.** The status, targets and open questions below describe this stage. See the [short history](../../HISTORY.md) and [current theorem](../../PROOF.md).

# Pancake case tree

For the historical tests or case replays, run `make -C ../.. fetch-2009` from this directory once. The [setup guide](PUBLISHED_18_11.md#setup) also explains how to use a saved copy offline.

A research repository for improving the best known general upper bound in
prefix-only pancake sorting.

A move reverses a prefix of the stack. The published benchmark is

```text
f(n) <= 18n/11 + O(1)
```

from 2009.

## Current status

- The [unit game note](notebook/unit-game-reduction.md) proves that stacks
  with attached or cross-paired values need no separate treatment: treating
  those values as ordinary free units costs nothing. The record now needs one
  statement only, a strategy for the "unit game" with debt below `3/11` per
  free pair. It also shows that two neighbouring blocks join in two flips
  whenever the upper one faces with its bottom end, so "stuck" blocks are
  harmless and the only position that can force a loss is a *half-free* top
  (a block with a bottom end on one side and a loose value on the other). A
  three-pair trap produces such tops without attachments. In a probe,
  short-lookahead players are pushed to about `1/4` to `1/3` debt per pair,
  while players that look further ahead lost on no stack found. The
  [half-free note](notebook/half-free-tops.md) adds a potential that credits
  loose values attached to blocks: attaching at a half-free top then costs
  nothing, and every forced loss is an attachment caught the wrong way round.
  What remains is one counting lemma about how often that can be forced. A
  [C campaign](notebook/unit-game-campaign.md) at up to 300 pancakes found
  that each simple player can be pushed past the record's per-pair allowance
  on small stacks, but its excess then levels off at a modest constant, and
  the portfolio and beam players were never pushed into debt. For the
  simplest player the [record criterion](notebook/attach-player-record-criterion.md)
  is exact: it only ever loses through its attach move, so a record follows if
  its attaches are repaid; no local potential can certify that move by move.
  [Following each attachment to its end](notebook/attachment-repayment.md)
  shows where that player leaks: half of its attachments on its hardest stacks
  are wasted by a later move. Two repairs fix this. The repaired players
  turn every previously hardest stack into a gain, and their only remaining
  losses are attachments that take three flips to cash. A
  [look-ahead player](notebook/stuck-top-lookahead.md) that searches a few
  flips ahead before attaching (cheap, because each position has only one
  flip that can form a bond) is the strongest explicit player so far:
  adversarial searches push it to at most 7 extra flips at 240 pancakes, and
  only about one stuck position in 20 pairs. How often such stuck positions
  can be forced is the open question; no local potential certifies even this
  player. A [math note](notebook/idle-flips-and-bail-out.md) proves an exact
  formula for the debt of any play (idle flips, minus one-flip joins, minus
  twice the attachments cashed by a landing) and that any play can be cut off
  at a cost of one flip per remaining free pair, and states the remaining
  lemma in that form. Variants that never attach are driven to a loss of
  about 0.8 per pair, so whatever proof exists must go through the
  attachments. An [alternating-graph note](notebook/alternating-graph.md)
  explains why every route here (and the older case-tree pipeline) stops at
  the same statement, how often hard configurations can recur, and gives the
  classical breakpoint graph exact flip rules in which those recurrences have
  local dynamics. A [two-pairings note](notebook/two-pairings.md) shows that
  the pairing of values is only bookkeeping, so every stack can be played
  under both pairings and the better one kept. Every hard stack found so far
  is easy under the other pairing, and the adversaries that push one pairing
  to a linear loss cannot make both lose at once (at most 2 extra flips, and
  none beyond 68 pancakes). A
  [parity note](notebook/parity-and-randomized-play.md) proves that whether a
  block on top can join its neighbour in one flip is one parity bit, set by
  the earlier flips that cut between the two blocks. On the adversary's stacks
  the losses come from those bits being steered so that one-flip joins vanish,
  and a player that picks its debt-free moves at random is much harder to
  steer: its expected debt on the hardest stacks found stays below 3 flips
  and turns negative from 80 pancakes on. A
  [randomized run note](notebook/randomized-run-game.md) drops the pairing and
  lets a loose top pancake glue onto either neighbour at random, which takes
  the cut positions out of the adversary's hands: no search pushed that
  player's average above -3, and the record now only needs it to waste at
  most one flip per two glues during the first 70% of the play (it wastes
  about one per seven). A [gap potential note](notebook/gap-potential.md)
  proves that a player which repairs stuck positions in four fixed ways and
  splits gaps of loose pancakes by a parity rule sorts in at most `1.5n` flips
  plus the number of its "costly" repairs, so the record needs fewer than
  `0.136n` of those; randomized players have `0.06n` to `0.08n` on every stack
  tried, while predictable players get broken by stacks grown against them.
  Counted globally, the same potential never decreased for a player that
  searches up to 6 flips ahead when stuck, on any stack tried; if that held
  everywhere it would give `1.5n + 6`. A weaker local statement is enough
  for the record: if every stuck position allows a short continuation that
  wins its point back or makes 8 joins per point owed ("8-safe"), sorting
  takes at most `1.625n + 9` flips. Every stuck stack of up to 15 pancakes is
  8-safe (about 1.6 billion checked exhaustively), and no search found one
  that is not. The record remains open.
- A [second route](research/2026-11-10-chain-lemma/README.md) uses the 2009
  bound as a black box and proves that the record would follow from one
  finite statement: in any region where every pancake is loose, some nearby
  restart flip is followed by a run of free joins that pays for it. The
  simplest form (every restart pays) is false, with an explicit
  seven-pancake pattern; the form with a choice of restart point has no
  counterexample, and an exhaustive proof of it is far out of reach of a
  plain case search. The record remains open.
- The [September results](research/2026-09-13/README.md)
  include the scope of each claim, self-contained proofs and independent exact checkers.
  It includes the failed single-restart coverage premise, two valid tape
  rewrites and the full physical-overhead identity. The record remains open.
- The repository contains a fail-closed candidate pipeline for

  ```text
  f(n) <= 1799n/1100 + O(1).
  ```

  Its coefficient is exactly `1/1100` below `18/11`, but the global theorem is
  **not proved**.
- The global gate covers all 2,295 physical archive leaves: 1,987 pay directly,
  306 use independently replayed finite replacements, and the two hard
  `8-8c` leaves use anchored policies followed by real physical contractions.
  The unique typed `9-1c-p` leaf has an all-size guarded contraction proof.
- The executable controller independently replays 4,397 coverage edges over
  44,288 gap assignments. Ordinary episodes strictly reduce committed
  component count; hard scans use a formally checked anchored-walk rank; typed
  induction reduces `n`.
- Two exact gates remain. First, the positional 286-mode `9-9i` certificate
  is only symbolic: a legal completion of `exact-double-0` changes its slack
  from `92` to `-2910`. Second, the two hard `8-8c` root resets still lack an
  exact successor-cycle proof; the conservative quotient has a `-401`
  self-cycle. See
  [PERSISTENT_9_9I_COMPLETION_OBSTRUCTION.md](PERSISTENT_9_9I_COMPLETION_OBSTRUCTION.md)
  and [RECORD_1799_1100_PROOF.md](RECORD_1799_1100_PROOF.md).
- `make verify` regenerates the fail-closed status ledger and runs the quick
  counterexample and recurrence checks. `make verify-full` requires the Lean
  toolchain pinned in `lean-toolchain` and runs the complete test suite.

## Research chronology

- A standalone [monotone-seed sorter](notebook/monotone-seed-sort.md) now
  returns complete physical sorting words from an increasing or decreasing
  block. An increasing block of length `M` gives at most `2(n-M)+2` flips.
  It includes exact optimal families and exhaustive replay through size eight;
  finding a sufficiently cheap seed on every input remains open.

- The archived 2009 leaf macros replay independently, and the reconstructed
  actions pass the forward check. The widened coverage audit now closes under
  an explicit maximal-run-endpoint observation semantics:
  its bounded all-role audit classifies all 614 joint coordinates and 633
  anchor-preserving realizations. It emits 574 routes and rejects 40
  incompatible coordinates, leaving zero unresolved coordinates. The
  parent-derived marginal census checks 3,124 candidate cells and discharges
  all 2,709 cells absent from archived children: 827 by gap elasticity and
  1,882 by global leaf witnesses. A stronger support audit treats all concrete
  aliases as distinct and coexisting within each unchanged parent frame, and
  closes all 2,670 coordinates across every subset of 72 node-role
  occurrences. A separate constructor validates 171 fresh role templates at
  128 nodes as 155 anchored or free-endpoint components. This does not recover
  the missing historical generator. It replaces that dependency with a checked
  controller language and closes the coverage quantifier.
- A concrete cut-lifting audit and a separate verifier now check every one of
  the 15,915 archived prefix reversals. All are positive-length cuts between
  whole maximal runs, and whole-run reversal projects exactly to the archived
  symbolic transition. The new junction is fully named in 11,217 transitions;
  the remaining 4,698 gap or anonymous-endpoint junctions are the exact
  spectator-replay input. Empty/positive gap and endpoint-shape expansion turns
  them into 67,136 concrete junction branches. At `(1799,2395,1100)`, 16,326
  accidental merges pay enough to redispatch immediately; 15,307 carried-merge
  branches across 3,701 transitions need later-flip replay. Transporting one
  carried bond through the archived suffix proves 14,231 boundary-safe paying
  branches. A coupling audit closes the remaining 1,076 split branches: 905
  can redispatch before the split, 150 split and finish at a paying archived
  leaf, and 21 return to the already-known P2-family deficit. Its local bond
  truth table proves that later splits only erase temporary credit and nested
  merges can never worsen the archived macro score. Spectator-stable physical
  replay and score dominance are now closed. Universal root redispatch is also
  closed; finer attachment-mode congruence remains open.
- The controller compiler now shares the audits' attachment-aware
  reconstruction and exports all 558 tight macros at 3,384 exact splice
  boundaries. The coarsest sound recurrent graph sends every physical macro
  back to one universal root mode. Its 2,295 outcomes compile exactly, but the
  graph has a verified zero-surplus P2 self-loop with positive near-record
  exposure. The obstruction rejects this one-mode quotient, not every finer
  controller. The archive exposes only an anonymous gap at 491 of the 558 tight
  exits, so it cannot determine the finer successors by itself.
- The near-record ratio analyzer and its independent verifier check that real
  graph end to end. A useful next graph must split the root by proved
  attachment state and remove the blocking recurrence without hiding any
  adversarial successor.
- The complete nine-root-case quotient is now compiled too. Its 2,295 physical
  leaves expand to 18,264 target edges: 276 targets are visibly exact and the
  rest conservatively cover every root case compatible with the exposed top
  shape. Exact P2 leaves `3-3a-o` and `3-3h-j` are both case-3 to case-3
  self-loops with zero published surplus and exposure 11. The ratio analyzer
  and two independent verifiers therefore reject root-case state alone. The
  next split must retain attachment state or replace those actions.
- Both exact case-3 blockers now have independently replayed two-flip
  replacements. Cuts `(10,11)` and `(8,9)` each remove one block with vector
  `(-1,0,2)`, giving published surplus 2, exposure 5, and near-record gain 195.
  A separate junction proof shows that an accidental spectator merge at the
  first cut survives the second cut and can only improve the score. After these
  replacements, the 274-edge exact-visible frontier passes the exact ratio
  theorem with maximum ratio 8 and candidate coefficient `1079/660`. The full
  18,280-edge conservative graph still fails because 18,006 hidden target edges
  are unresolved, so `1079/660` is not yet a general bound.
- The first hidden-target obstruction, the coarse `9-9i -> case 9` self-loop,
  now has a concrete CEGAR census over every canonical tracked-block length
  composition at sizes 9 through 14.  The archived six-flip macro replays on
  all 49,626 source embeddings.  It returns to coarse case 9 in 129 instances
  (42 distinct stacks); every returned stack has an independently re-found
  paying escape of at most three flips at `(1799,2395,1100)`.  No fine return
  occurs in that bounded range, but an independently replayed size-16 source
  does return to the exact fine `9-9i` state once.  Its next macro enters case
  3 and it has a paying three-flip escape.  This counterexample kills the
  all-size nonrecurrence shortcut.  Any surviving proof must exploit the
  persistent merged core or replace the action.
- The recurrence obstruction is now exact for arbitrary depth.  A recursive
  `10k+7`-pancake family makes `k` fine `9-9i` returns, so a bounded-repeat
  credit cannot repair the published action.  A new three-flip guarded action
  is available at every stage of this family and guarantees gain `298` at the
  near-record weights.  Its proof is boundary-addressed and covers arbitrary
  run lengths, spectators, and accidental first-junction merges.  This removes
  the explicit infinite counterfamily, but the guard's negative observation
  branch still needs a recurrence proof before it can enter the general ratio
  graph.
- The exact post-return structure reduces to twelve persistent-core order
  modes.  Four have universal fixed policies that recover the incoming
  near-record deficit within six flips.  Eight need the next return-history
  relation.  This is a concrete finite refinement of the hidden target, not a
  record claim; the local prover now emits its winning strategy for independent
  replay.
- The exact two-return word image has 286 positional modes: 279 fixed paths and
  seven observed modes with 191 outcomes. Those rows replay in the declared-edge
  abstraction, but they do not form a physical certificate. A committed legal
  target-cycle completion of `exact-double-0` destroys two initially hidden
  target bonds and changes symbolic slack `92` into physical slack `-2910`.
  The verifier now reports this layer as `refuted-physical-interface` and
  withholds theorem permission. The next state must prove that completion
  unreachable or retain cyclic component order, orientation, occupied
  completion junctions, and their entry debit.
- The attachment-renewal compiler now materializes the whole tight-exit
  workspace instead of sampling a few exits: all 558 tight exits, all 44,288
  empty/positive gap interpretations, 1,540 adversarial top-reveal outcomes,
  4,386 single-letter coverage routes, 11 joint-class routes, 2,427 dispatch
  routes, and all eight retained near-record options. A separate verifier
  regenerates the exits and gap assignments from the archived certificate and
  rejects any missing or changed item. The older 352 first-two-role product
  checks remain regression data. The replacement audit keeps validated bonds
  atomic, covers every observed role and anchor-preserving ordering, and
  exports 574 fail-closed joint routes. A corrected subsumption matcher now
  backtracks past adjacency-invalid gap embeddings, removing four ad hoc
  name-erasure routes and one repair fallback. The conservative support layer
  adds 2,410 fail-closed validation routes over every known-role subset. A new
  runtime audit resolves all 4,386 single-letter routes and all 11 joint-class
  cells into 4,397 typed zero-flip edges: 94 enter another dispatch node, 4,271
  enter a physical macro leaf, and 32 redispatch to a proved surplus root case.
  Exact letter maps are retained and none enters the unproved induction leaf.
  An independent concrete root classifier proves that every nonterminal stack
  enters exactly one of the nine root cases. Two implementations agree on all
  409,104 permutations of sizes 4 through 9, and the general proof is the
  exhaustive singleton/block endpoint-role partition. All 1,540 tight-exit
  top reveals therefore have an exact zero-flip target in the universal root
  mode, and all nine root dispatch edges are executable. The remaining gate is
  a finer attachment congruence strong enough to remove the verified one-mode
  recurrence. This is still a proof workspace, not a new bound.
- `src/one_shot_record_assault.py` is the whole-control gate for proposed
  weights. The coverage audit now permits native search to start, but even a
  complete replacement set is reported only as a candidate until concrete
  lifting, congruence, induction and termination close.
- Exact search of the published P1 leaf `8-1b-e-b` returns `holds` at `13/8`,
  `49/30`, and `(1799,2400,1100)`. This rules out those weights for pure leaf
  swapping in the fixed object-boundary, no-splitting calculus only.
- The bounded near-record P2 audit studies `(1799,2395,1100)`, whose coefficient
  is `1/1100` below `18/11`. It retains eight paying replacements and one exact
  negative result through depth eight. This is finite evidence, not a complete
  target sweep or a new bound.
- The issue #20 track maps the optimal `15/14` candidate potential, proves the
  Amano equality-family FIFO accounting including both parity-final boundaries,
  and closes simple all-block contractions plus simple top intervals under the
  original `P_15` potential.
- Universal `15/14` coverage is still open. Mixed-state entry, ticket exchange,
  non-simple all-block reductions, and termination remain unproved.
- The reveal-game pipeline independently proves `7n/4 + O(1)`,
  `12n/7 + O(1)`, and `5n/3 + O(1)` with generated policies, independent
  replay, and concrete small-stack checks.
- The corrected Hunter work supplies exact finite audits and reusable macros.
  Its proposed two-flip extension and exact-two-pair composition shortcuts are
  refuted, so it is not currently a complete route to `3/2`.

## Start here

| Goal | File |
| --- | --- |
| candidate `1799/1100` proof and reproduction | [RECORD_1799_1100_PROOF.md](RECORD_1799_1100_PROOF.md) |
| exact control and near-record P2 evidence | [ONE_SHOT_CONTROL.md](ONE_SHOT_CONTROL.md) |
| current execution plan | [PLAN.md](PLAN.md) |
| issue #20 version map and exact remaining obligations | [ISSUE20_VERSION_MAP.md](ISSUE20_VERSION_MAP.md) |
| issue #20 baseline audit and finite kernel | [ISSUE20_CONTINUATION_AUDIT.md](ISSUE20_CONTINUATION_AUDIT.md) |
| independent audit of the published `18/11` proof | [AUDIT.md](AUDIT.md) |
| published leaf evidence and reproduction commands | [PUBLISHED_18_11.md](PUBLISHED_18_11.md) |
| corrected `3/2` research route | [THREE_HALVES.md](THREE_HALVES.md) |
| machine-verified reveal-game bounds | [REVEAL_GAME_RESULTS.md](REVEAL_GAME_RESULTS.md) |
| proof semantics and verification model | [GAME_PROOF.md](GAME_PROOF.md) |
| failed routes and research log | [SWINGS.md](SWINGS.md), [notebook/](notebook/) |

## Reproduce the exact control checks

Build the parameterized native searcher:

```bash
c++ -O3 -DNDEBUG -march=native -std=c++20 \
  -Wall -Wextra -Wpedantic -Werror \
  src/leaf_control_exact.cpp -o /tmp/leaf_control_exact
```

Run the whole-control gate at the published weights:

```bash
python3 src/one_shot_record_assault.py \
  --searcher /tmp/leaf_control_exact \
  --singleton 18 --block 24 --flip-cost 11 \
  --table-mb 64 --seconds-per-case 60 \
  --results /tmp/control_18_11.tsv \
  --report /tmp/control_18_11.json
```

The coverage audit now exits 0 and permits bounded native search. At the
published weights there are no failing leaves. At sub-record weights the
search remains capped by `--table-mb` and `--seconds-per-case`, and a complete
leaf result is not yet a theorem claim.

Reproduce the exact P1 obstruction at `13/8`:

```bash
awk '$1 == "8-1b-e-b"' data/failing_252.tsv | \
  /tmp/leaf_control_exact /dev/stdin 13 18 8 1024 60
```

Reproduce and independently verify the bounded near-record P2 audit:

```bash
PYTHONHASHSEED=0 python3 src/audit_near_record_p2.py \
  --output /tmp/near_record_p2_probe.tsv
diff -u data/near_record_p2_probe.tsv /tmp/near_record_p2_probe.tsv
python3 src/verify_near_record_p2.py data/near_record_p2_probe.tsv
```

Compile the conservative recurrent graph and reproduce its exact obstruction:

```bash
python3 src/compile_published_ratio_graph.py \
  --graph-out /tmp/published_ratio_graph.tsv \
  --summary-out /tmp/published_ratio_graph_summary.json

# Expected exit status: 2, because the graph contains an obstruction.
python3 src/verify_near_record_facet.py \
  --ratio-graph /tmp/published_ratio_graph.tsv \
  --json-out /tmp/published_ratio_report.json

python3 src/verify_near_record_ratio_proof.py \
  /tmp/published_ratio_graph.tsv \
  /tmp/published_ratio_report.json
```

The final command reports `zero-surplus positive-exposure obstruction
verified`. This is a fail-closed result for the conservative one-mode quotient
of the archived physical macros. It says that quotient is too coarse. It is
not an impossibility theorem or a substitute for the finer executable
successor graph.

Compile and verify the stronger nine-root-case rejection:

```bash
python3 src/compile_root_case_ratio_graph.py \
  --graph-out /tmp/root_case_ratio_graph.tsv
python3 src/verify_root_case_ratio_graph.py \
  /tmp/root_case_ratio_graph.tsv
python3 src/verify_near_record_facet.py \
  --ratio-graph /tmp/root_case_ratio_graph.tsv \
  --json-out /tmp/root_case_ratio_report.json
python3 src/verify_near_record_ratio_proof.py \
  /tmp/root_case_ratio_graph.tsv \
  /tmp/root_case_ratio_report.json
```

This graph is also rejected, now with a visibly exact case-3 self-loop rather
than an artifact of collapsing all nine root cases.

Compile the repaired graph and its exact-target frontier:

```bash
python3 src/compile_repaired_root_case_ratio_graph.py \
  --graph-out /tmp/repaired_root_case_graph.tsv \
  --exact-subgraph-out /tmp/repaired_exact_frontier.tsv
python3 src/verify_repaired_root_case_ratio_graph.py \
  /tmp/repaired_root_case_graph.tsv \
  /tmp/repaired_exact_frontier.tsv
python3 src/verify_near_record_facet.py \
  --ratio-graph /tmp/repaired_exact_frontier.tsv \
  --json-out /tmp/repaired_exact_frontier_report.json
python3 src/verify_near_record_ratio_proof.py \
  /tmp/repaired_exact_frontier.tsv \
  /tmp/repaired_exact_frontier_report.json
```

The last verifier accepts `1079/660` only for the exact-target frontier. The
frontier omits every hidden target, so it is a diagnostic certificate rather
than a theorem about all permutations.

Compile and separately integrity-check the attachment-renewal workspace:

```bash
PYTHONHASHSEED=0 python3 src/compile_attachment_controller.py \
  --bundle-out /tmp/attachment_controller.json \
  --summary-out /tmp/attachment_controller_summary.json

PYTHONHASHSEED=0 python3 src/verify_attachment_controller.py \
  /tmp/attachment_controller.json
```

The verifier reports 558 tight exits, 44,288 gap assignments, 1,540 exact
root-return outcomes, 6,824 typed semantic routes, 171 observation-role constructors, 352
legacy projections, 574 bounded joint-product routes and 15,915 lifted macro
cuts. It also reports 67,136 spectator branches and 15,307 near-target carried
merges, of which 14,231 replay safely and pay. It must still report
`ratio_graph_eligible: false` until a finer attachment congruence, induction
and termination are proved.

For target weights `(A,B,C)`, complete successful replacement of every failing
control leaf would satisfy the local arithmetic for

```text
max(A/C, B/(2C)).
```

It becomes a bound only after the executable lifting and theorem gates below
also close. No retained result currently satisfies that complete gate.

## Main proof machinery

The reveal game turns a sorting strategy into a finite adversarial policy over
symbolic stack descriptions. A valid policy must cover every adversarial
outcome, pay every physical reversal with rational potential credit, and carry
a separate termination rank for zero-flip observations.

Key files:

- `src/reveal_game.py`, `src/lazy_reveal_game.py`, `src/reveal_core.cpp`
- `src/verify_reveal_game.py`, `src/model_check_reveal_policy.py`
- `src/record_cycle_oracle.py`, `src/verify_record_cycle_proof.py`
- `GAME_PROOF.md`, `REVEAL_GAME_RESULTS.md`

The earlier symbolic case tree, cyclic `13/8` experiment, and finite `11/10`
potential frontier remain as audited research artifacts. They are not general
bounds.

## Research discipline

Search output is never a proof by itself. A claim counts only after:

1. generation and verification use independent implementations;
2. every symbolic branch is covered;
3. retained paths replay with exact accounting;
4. concrete small permutations are model-checked;
5. the remaining quantifier gap is stated explicitly.

Incorrect or incomplete attempts are retained because their failure modes are
part of the evidence base.
