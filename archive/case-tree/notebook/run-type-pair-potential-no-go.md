# No-go: every nearest-neighbor run-type potential is pinned at 18/11

## Status

Pure mathematics. No search was run. A tiny script was used only to transport anonymous-gap identities through three published six-flip traces and tabulate `SS/SB/BB` interfaces. All inequalities below are hand-checkable.

This strictly extends the `aS+bB` no-go. Adding arbitrary nearest-neighbor interactions between singleton and block runs does not beat `18/11` on the audited 2009 controller.

## 1. Potential family

Let the maximal-run type word of a stack be a word in `{S,B}`. Consider any translation-invariant nearest-neighbor potential

```text
Phi = a S + b B + x SS + y SB + z BB + O(1),             (1)
```

where

- `SS` is the number of adjacent singleton-singleton run pairs;
- `SB` is the number of unlike adjacent run pairs, in either order;
- `BB` is the number of adjacent block-block run pairs;
- the `O(1)` term may depend on the two stack-end types and on bounded exceptional flags such as `B=0` or `B=2`.

The three completions below preserve both stack-end types and stay in `B>=3`, so those standard endpoint and exceptional corrections have zero change. The theorem does not cover target-label-aware or orientation-aware pair weights.

Charge `c` units per flip. A macro with feature-drop vector

```text
(Delta S, Delta B, Delta SS, Delta SB, Delta BB)
```

must have scalar drop at least `cF`.

## 2. Three published macros and legal spectator completions

Each `_` is completed by one maximal run of the displayed type. Every assignment is realizable for sufficiently large `n`: use fresh isolated singleton labels for `S`, fresh isolated dominoes for `B`, and unused guard labels to prevent unintended target adjacencies at the finitely many exposed boundaries.

### A. P1 case `3-1a-a`

Assign its five anonymous gaps

```text
(G0,G1,G2,G3,G4) = (S,S,S,S,B).
```

As checked in `seven-cost-interaction-kill.md`, the initial and final type words are

```text
initial  SSSSSSSBSSBB
final    SBSBSBSB.
```

Their feature drop is

```text
A = (5,-1,7,-4,1).                                      (A)
```

The macro has six flips, so

```text
5a - b + 7x - 4y + z >= 6c.                             (IA)
```

Both words begin with `S`, end with `B`, and have at least three blocks.

### B. P2 case `3-1a-p`

After [setup](../PUBLISHED_18_11.md#setup), inspect the six flips of zero-slack case `3-1a-p` from the repository root.

```sh
python3 scripts/cases_2009.py --show 3-1a-p
```

Assign its five gaps

```text
(G0,G1,G2,G3,G4) = (S,B,S,S,S).
```

Transporting the gaps through the literal reversals gives

```text
initial  SBSBBSSBSSBS
final    SSBSSBSBS.
```

The feature drop is

```text
B = (1,2,0,2,1).                                       (B)
```

Hence

```text
a + 2b + 2y + z >= 6c.                                 (IB)
```

Both words begin and end with `S`, and have at least three blocks.

### C. P1 case `3-1c-c-a`

After [setup](../PUBLISHED_18_11.md#setup), inspect the six flips of zero-slack case `3-1c-c-a` from the repository root.

```sh
python3 scripts/cases_2009.py --show 3-1c-c-a
```

Assign its six gaps

```text
(G0,G1,G2,G3,G4,G5) = (B,B,S,B,B,B).
```

The type words are

```text
initial  SBSBBSBSBBBSSB
final    SBBBBBBBBB.
```

The feature drop is

```text
C = (5,-1,1,8,-5).                                     (C)
```

Thus

```text
5a - b + x + 8y - 5z >= 6c.                            (IC)
```

Both words begin with `S`, end with `B`, and have at least three blocks.

## 3. The exact cancellation

Take three copies of (IA), two copies of (IB), and one copy of (IC). The feature vectors add as follows:

```text
3A + 2B + C
 = 3(5,-1,7,-4,1)
   +2(1,2,0,2,1)
   +(5,-1,1,8,-5)
 = (22,0,22,0,0).
```

All block weight and all nontrivial pair interactions cancel. The six inequalities give

```text
22a + 22x >= 36c,
```

or

```text
(a+x)/c >= 18/11.                                      (2)
```

The multiplicities are four P1 macros and two P2 macros. Their net block change is zero, exactly twice the classical critical stock cycle `2P1+P2`.

## 4. Why (2) pins the asymptotic coefficient

An all-singleton maximal-run word of length `n` has

```text
S=n, SS=n-1, B=SB=BB=0.
```

Therefore (1) gives

```text
Phi = (a+x)n + O(1).
```

If one unit of potential pays `c` units per flip, the coefficient supplied by this potential family is at least

```text
(a+x)/c.
```

By (2), it is at least `18/11`.

Hence no choice of `a,b,x,y,z`, including negative interaction weights, proves a record through these published maneuvers.

## 5. Referee review

### The three completions are physical

The type assignments do not rely on long or structured anonymous regions. Each `S` is one fresh pancake and each `B` is one fresh domino. A sufficiently large cyclic label set lets every exposed outer boundary avoid target adjacency. The published selected-label contractions remain the only mergers.

### Endpoint corrections do not help

For A and C, the initial and final endpoint types are `(S,B)`. For B they are `(S,S)`. Thus any correction depending only on top and bottom run types has zero drop in every inequality. All six states lie outside `B=0` and `B=2`, so the usual `U,J` corrections also have zero drop.

### This is stronger than the raw-SB counterexample

The previous kill showed one particular coefficient vector fails. The present cancellation eliminates every coefficient on `SB` and `BB`, as well as the block coefficient itself. It proves that unstructured run-type adjacency is the wrong currency.

### Scope

The theorem does not eliminate pair potentials that inspect

- block orientation;
- exposed target endpoints;
- target distance between facing endpoints;
- whether an interface participates in a forced future maneuver;
- longer-range attachment structure.

Those are now mandatory, not optional embellishments.

## 6. Design consequence

Any surviving potential must distinguish the three displayed type words from arbitrary spectator words with the same `S/B` interfaces. In particular, it must price **semantic attachment**, not alternation.

The next candidate family should attach value only to a stack-adjacent pair whose exposed endpoints certify a bounded future saving. A raw `SB`, raw `BB`, run-length bonus, or endpoint-type bonus cannot do that.

## 7. Odds

- any nearest-neighbor potential based only on `S/B` types: 0%;
- a finite-radius type-only extension: below 5%, because the anonymous gaps can likely tile the same cancellation at larger radius;
- target-aware adjacent-interface potential: 20%;
- direct restart-sharing strategy with a physical ledger: 25%, still the leading route.

This is a no-go theorem, not a new pancake upper bound.