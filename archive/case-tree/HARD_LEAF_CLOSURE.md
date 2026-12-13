# Closing the two hard `8-8c` source leaves

## Status 2026-09-01

- `8-8c-a@8@5` — one of the four stubborn observation children — is **fully
  closed**: all 23 of its second-observation children at endpoint `8` now
  carry independently replayed paying witnesses (slacks 92 to 1284, depths 5
  to 13).
- The residual difficulty of the remaining stubborn children is now exactly
  characterized: a **singleton-chain comb**, and a sound closure design for it
  exists that reuses the repository's anchored-walk formalism with paying
  exits. Its checkable obligations are listed at the end.
- The theorem gate is unchanged and remains fail-closed (306 closed, 2 open).

## What was open

The finite-replacement layer closed 306 of the 308 deficient source leaves at
the near-record weights `(1799, 2395, 1100)`. The two remaining leaves,
`8-8c-a` and `8-8c-n`, are exactly `18/11`-tight archive leaves with
`R = -dS - 5 dB = 11`: the leaves that pin the published record. Their
previous treatment was a pair of anchored terminal policies whose close
continuations lose up to `-401` per episode against a bounded additive
allowance, leaving the hard-episode recurrence obligation open.

## Why the anchored allowance can never close

The facet margin is one potential unit per element: at
`(A_m, B_m, C_m) = (18m-1, 24m-5, 11m)` a stack of `n` elements buys exactly
`n` units of slack against `18/11`. An anchored hard episode loses `4m + 1`
units (`401` at `m = 100`) and consumes an entry pattern of at most ~14
elements. An adversarial input that concatenates independent `8-8c` entry
gadgets therefore forces a per-element deficit of roughly `401/14 ≈ 29`
units against a margin of `1`, at every facet member, and each episode's
root reset surfaces fresh unobserved content that may legally contain the
next gadget. No bounded episode count can be proved, so the
bounded-allowance architecture is structurally unable to reach any
coefficient below `18/11`. The episodes must pay; counting them cannot work.

## The exhaustive sweeps

`src/record_case_search.cpp` is an exact-calculus searcher (byte-compatible
with `verify_gap_end_certificates.verify_path`; a 3,000-state differential
test and reproduction of committed witnesses, e.g. `8-8c-a@8@4`'s `[7, 11]`
with slack 195, pin the semantics). It has two modes: exhaustive
breadth-first (complete layers, so exhaustion to the structural ceiling
`(potential - edge-component floor)/1100` proves a hold), and an interned
best-first mode ordered by slack-so-far with a largest-drop tie-break.

Facts established by complete enumeration (no paying word exists at these
depths, weights `(1799, 2395, 1100)`, `end_credit 0`):

| case | complete through depth | states |
| --- | ---: | ---: |
| `8-8c-a@8@5`  | 8 | 106,918,490 |
| `8-8c-a@8@9`  | 8 | 107,064,173 |
| `8-8c-n@7@9`  | 8 | ~107M (killed mid-depth-9) |
| `8-8c-n@2@1@2@2` | 7 | 120,000,000 (capped in 8) |

The best-first mode then closed most second-observation children in
milliseconds; the memorable witness is `8-8c-a@8@5@8@17`: a **13-flip word
with slack 81** that digs 2,704 units into debt over nine
singleton-into-block joins and repays with a three-block-block endgame —
seven joins in thirteen flips, at most one join per flip (each prefix
reversal changes exactly one junction).

## The residual difficulty: the singleton-chain comb

Every remaining open child has the same shape. At each observation level,
all but one to three of the ~23-26 outcomes close instantly; the resistant
outcomes are exactly those where the adversary answers "the observed
endpoint's partner is a fresh singleton buried in a distant gap". Each such
answer extends a path of target-adjacent singletons (`2-3`, `3-4`, ... — the
chain alternates growth between its two ends, so the schema is 2-periodic),
and the extended case resists search for the same reason its parent did:
chain joins are worth 1203 against a two-flip positioning cost of 2200, so
no local word can pay for them. This is the physical form of the `18/11`
P2-consolidation pin. Measured resistance: the spine nodes at levels 2-4
survived interned best-first sweeps of 150M-250M states under four different
flip-weight heuristics, several reaching their structural ceilings without a
paying word.

Two structural facts turn the comb from a threat into a closure design:

1. **The comb is physically finite and exits into paying branches.** The
   target is a single `n`-cycle, so a fresh-singleton chain cannot extend
   forever: the chain's far end eventually reconnects to already-named
   structure, which is precisely one of the outcomes that carries a paying
   witness. Observations cost zero flips, so waiting out the chain is free.
2. **Witnesses lift across comb levels.** The extension outcome's case is
   its grandparent's case plus one chain token riding in a gap (verified
   shape at levels 2-4; the chain grows 2-periodically). A paying word for a
   non-extension outcome replays verbatim (indices shifted past the inserted
   token) on the corresponding outcome one period deeper: the chain tokens
   are spectators, prefix reversals transport them, and the committed merges
   are untouched, so the drop and slack are identical. The chain elements
   themselves are never consolidated by the exit word; they dissolve into
   ordinary future episodes, which the coverage layer already prices.

## The closure design (next step)

Express each spine as a small looping observation policy in the anchored
formalism (states, observe actions, strict rank, exits), with these
machine-checkable obligations:

1. **Period isomorphism**: an explicit label map showing level `k+2`'s
   extension case is level `k`'s case plus two chain tokens (two base
   levels, one map per spine).
2. **Witness lifting**: for every non-extension outcome index, replay the
   level-`k` witness (index-shifted through the map) on the level-`k+2`
   outcome and require identical nonnegative slack.
3. **Loop rank**: each loop iteration observes one unvisited element of the
   physical target cycle — the anchored-scan rank already formalized in
   `proof/AnchoredScan.lean`; the comb walk is an anchored walk along the
   chain.
4. **Exit coverage**: the finitely many non-extension outcome classes each
   carry a replayed paying witness (already generated for levels 2-3).

Then `choose_second_observation`'s recursion (already landed, budgeted)
gets one additional rule consuming these certificates, the two hard leaves
close, `open_source_leaves` becomes empty, the hard-episode obligation
becomes vacuous, and the superseded two-return artifact's completion
obligation can be retired with it.

## Reproduction

```sh
c++ -std=c++20 -O3 -DNDEBUG -march=native src/record_case_search.cpp -o record_case_search
PYTHONHASHSEED=0 python3 src/extend_hard_leaf_observations.py \
  --searcher ./record_case_search --cap-millions 60 --only 8-8c-a@8@5
PYTHONHASHSEED=0 python3 -m pytest -q tests/test_record_source_replacements.py
```
