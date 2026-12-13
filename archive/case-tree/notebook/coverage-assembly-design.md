# Coverage assembly design: the steered-component case family

Target: replace the binding recurrence 2P1+P2 (18 flips per 11
singleton-units) by a steered variant averaging strictly less, on a
positive-frequency substream of worst-case play. Any positive ready
frequency wins: even ready-on-half gives (18+17)/2 = 17.5 flips,
ratio below 1.60.

## Components (all machine-verified, data/night1/)
- S-P1: the 23 both-way-minting P1 leaves - can mint their stock in
  either orientation within their own six flips, visibly.
- Gateway: the 21 (LL, attached) P2 entries; contains all readiness.
- Ready: the 6 five-flip P2 leaves (replay-verified sequences, two
  independent routes each).

## The steering invariant
Each S-P1 execution entering the assembly must exit having (a) chosen
its minted stock's orientation to L, and (b) placed it using the
chase's drop-target freedom so that at the next P2 entry the first
stock sits attached to the anchor. The invariant is thus TWO bits per
minted stock: orientation (proven free on the 23) and attachment
(placement freedom known from the pairing-era analysis; must be
re-verified per leaf - the next census).

## Adversarial junctions the family must cover
1. Second stock arrives hidden (adversary-oriented): fall back to the
   standard six-flip P2. Cost equals baseline; no loss. This makes the
   assembly SAFE: steering only ever gains.
2. Coincidence exits (the audit's set-aside class): each needs its
   branch; the audit machinery enumerates them.
3. (LL, att) but not ready - the 15 risk leaves: the positional
   sub-feature separating the 6 from the 15 must join the invariant
   (steer into the ready signature, not merely LL+att). Characterize
   by diffing the 6 vs the 15 (next census after attachment).
4. The adversary refuses S-P1 entry (routes play through the 227
   invisible-minting P1s): then baseline arithmetic applies unchanged;
   the frequency argument needs S-P1 entry to be FORCIBLE at rate
   epsilon - this is the one genuinely open quantifier, and it is
   exactly what the enriched game (ready-seeded lanes) searches. The
   hand version: show some observation prefix forces the dispatch
   into an S-P1-shaped case at bounded intervals.

## Verification path (no new trust anywhere)
Assemble the family -> per-case arithmetic via the pilot grammar ->
coverage audit of the new family via the audit machinery (grids,
witnesses, surplus rules) -> enriched-game certificate for the
steering-maintenance question -> the record checklist before any
claim. Estimated family size: low hundreds of cases (23 entries x
junction branches), well inside the audit tooling's range.
