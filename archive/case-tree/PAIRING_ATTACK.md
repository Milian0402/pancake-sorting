# The pairing attack: a case calculus aimed below 18/11

Design notes for the mathematics-first attack. Synthesis of three inputs:
Hunter's pre-pairing equivalence (arXiv:2211.14678), the decoded structure of
the published 18/11 case system (data/champion_analysis.md), and the
orientation-blindness of singleton/block potentials (this repo's own H-feature
plus Amano's near-optimal play). The barrier landscape is favorable: the 3/2
barrier only obstructs ratios below 1.5; the whole record zone
(1.5, 18/11 = 1.6363...) is open to potential-based case analyses.

## Why the paired calculus can beat their LP

The published record is pinned by two binding accounting vectors, both with
odd singleton-drops: motif A = (Δb, Δs, f) = (+1, −5, 6) and motif B =
(−2, −1, 6). Under Hunter's pairing, free letters come in partner pairs and
every maneuver changes the singleton count by an even number. The paired
calculus therefore has a different case lattice in which their binding
vectors do not exist. Nobody has ever computed the paired lattice's own
binding vectors for prefix-only sorting; that is exactly this attack.

Two gifts of the pairing survive prefix-only (verified against Hunter's
proof mechanics): a free top letter always has a free partner (killing the
worst singleton cases), and singleton bookkeeping halves. The one thing that
does not survive is his suffix escape for wrong-end block merges (his Case
4); prefix-only, that configuration costs three flips for two units of his
potential. The fix attempted here is not a cheaper sequence but a finer
potential: grade the wrong-end configurations so their cost is prepaid.

## The calculus

Values 1..n on the cycle, paired by the odd-even matching. Objects of a
symbolic state, top to bottom:

- `s` — a free pair-half whose partner is elsewhere (free letters tracked
  individually but always existing in pairs globally);
- blocks — maximal runs of cycle-adjacent values closed under the pairing,
  with an orientation bit (ascending or descending in stack order) and
  tracked value-ends;
- `_` — arbitrary sublists, the champion's convention.

Features of the potential:

- `S` — number of free letters (always even globally);
- `B` — number of blocks;
- `W` — number of positionally adjacent block pairs whose facing value-ends
  are chain-incompatible (the wrong-end marker; the paired Case-4-ness).
  A prefix flip changes `W` by at most 2: relative orientations inside the
  flipped prefix are preserved; only the cut-straddling pair and the new
  junction pair change. This flip-covariance is what makes `W` admissible
  where naive per-block orientation terms are not.

Potential: `Φ = α·S + β·B + γ·W`, envelope `Φ ≤ max(α, (β+γ)/2)·n + O(1)`
(each block has ≥ 2 letters; W ≤ B). Ratio proved = the envelope coefficient
when every case's maneuver pays: `flips ≤ ΔΦ` per case.

## Program

1. Enumerate the paired analogs of the classical case families: top free
   pair-half (partner free by the invariant) with target locations graded by
   orientation; top block-end with attach-target graded by end-parity and
   orientation. Champion-style generating strings; dozens to low hundreds of
   cases expected (the pairing kills the singleton combinatorics that bloated
   their tree to 2,220).
2. For each case, bounded symbolic flip search (their applet's method,
   depth ≤ 8) for the cheapest sequence, recording (ΔS, ΔB, ΔW, flips).
3. Solve the small LP over (α, β, γ): minimize the envelope coefficient
   subject to every case paying. Below 18/11 = something real.
4. If a system dips below 18/11: exhaustiveness (the case tree closes) is
   then the theorem obligation, discharged with the existing reveal-game
   machinery extended by the pairing (orientation bit per block token).

Tooling is deliberately light: symbolic strings, bounded searches, a
three-variable LP. No fleets.

## Post-iteration-8 verdict and the two forward options

Eight iterations, six self-caught accounting holes, zero false claims. The
paired S/B/T calculus with census-verified local restrictions sits at
exactly 2.0, pinned by the free-join/wrong-end coupling. Local block-top
restrictions are dominated at the optimum; the wall is structural.

### Option A: champion-style compound tables for the paired calculus

Their escape from the same class of wall was two-case compounding: after
case (i)'s sequence, enumerate every placement of case (j)'s objects
relative to case (i)'s (their Tables 2-13), find sequences for the
compound, and let deficits net against surpluses across the pair. For the
paired calculus: 4 base families x 4 successors x placement interleavings
(their (3-9) example shows roughly 6-10 placements per pair) = an estimated
100-250 compound cases, each needing a census-verified sequence menu on
representatives, plus the graded credit system over compound states.
Estimated design effort: several focused sessions; payoff unknown (their
compounding bought 5/3 -> 18/11 in the unpaired world; whether paired
compounding beats 2.0, let alone 18/11, is open).

### Option B: the reveal-game parity route (18/11 exists there)

The gap-topped language lift (designed 2026-08-09 after the junk-tracking
control): allow leading gaps as stable states so champion-style play stops
exploding. Work items: cyclic_cases validate/canonical keep leading gaps;
flip semantics for gap-topped states (junction of leading-gap bottom
against below-cut object mirrors the existing gap-junction branches);
reveal becomes an optional observe-top action; C++ mirror; xval
re-validation; model-checker witness matching without the anchor. Then
champion-seeded parity runs at cap 10-12. Target provably exists (their
certificate is a witness); the risk is engineering scale, not existence.
