# Kill: the seven-cost interaction reweighting fails on P1 spectators

## Status

Pure-mathematics lane. No search was run. The only script used here labels five anonymous gaps through six already-published flips and enumerates their `S/B` types. The counterexample below is then checked by hand.

This kills the candidate in `seven-cost-interaction-reweighting.md`.

## 1. The archived macro

After [setup](../PUBLISHED_18_11.md#setup), inspect the six flips of zero-slack case `3-1a-a` from the repository root.

```sh
python3 scripts/cases_2009.py --show 3-1a-a
```

It is P1:

```text
K_S=5, K_B=-1, F=6.
```

The proposed seven-cost potential therefore needs

```text
Delta E >= 5,
```

where

```text
E = 3H + 2SB + BB - 4T + 2U + J.
```

## 2. Track the anonymous gaps

Give the five `_` occurrences in the first line identities `G0,...,G4` and transport them through the literal prefix reversals. Contractions do not create or remove `_`, so their identities are forced:

```text
0  B S G0 | T G1 H G2 ~A I G3 ~C G4
1  G0 S B T G1 H G2 ~A I G3 ~C | G4
2  C~ G3 I A~ G2 H G1 T | B S G0 G4
3  T G1 H G2 ~A I G3 ~B | S G0 G4
4  B~ G3 I | A~ G2 H G1 T~S G0 G4
5  I G3 ~ G2 | H G1 T~S G0 G4
6  G2 ~ G3 I~H G1 T~S G0 G4
```

This is just the character-level reversal semantics independently checked in `verify_published_certificate.py`.

## 3. Adversarial but legal completion

Choose

```text
G0,G1,G2,G3 = singleton runs,
G4          = a block run.
```

Such a completion is realizable for sufficiently large `n`: assign the four singleton gaps fresh target labels and `G4` a fresh isolated domino, with unused guard labels between all exposed endpoints. There are only finitely many boundary pairs in the six displayed states, so a large target cycle avoids every unintended target adjacency. The selected contractions are unchanged, every displayed object remains a maximal run, and the cyclic wrap can be placed in an unused guard interval.

Only the run-type words at the beginning and end are needed.

Initial:

```text
SSSSSSSBSSBB
```

Final:

```text
SBSBSBSB
```

The counts are consistent with P1:

```text
initial: S=9, B=3,
final:   S=4, B=4.
```

## 4. Hand calculation of the interaction term

Write

```text
E_type = 2SB + BB - 4T + 2U + J.
```

For the initial word `SSSSSSSBSSBB`:

```text
SB=3, BB=1, T=1, U=0, J=0,
E_type(initial)=2*3+1-4=3.
```

For the final alternating word `SBSBSBSB`:

```text
SB=7, BB=0, T=1, U=0, J=0,
E_type(final)=2*7-4=10.
```

Thus

```text
Delta E_type = 3-10 = -7.
```

The final word has no adjacent block pair, hence

```text
H_final=0.
```

The initial word has exactly one adjacent block-block interface, the interface between the named block `~C` and spectator block `G4`. Therefore

```text
H_initial <= 1.
```

Consequently

```text
Delta E = Delta E_type + 3(H_initial-H_final)
        <= -7 + 3
        = -4.
```

The required inequality was `Delta E>=5`. It fails by at least nine units.

Equivalently, the full potential drop is at most

```text
11K_S + 18K_B + Delta E
    <= 55 - 18 - 4
    = 33,
```

while seven units per flip require

```text
7F = 42.
```

## 5. Referee checks

### This is not a canonical-fill artifact

The argument quantifies over the only hard term. Whatever target labels and orientations are assigned to `G4`, the initial state has at most one hard interface and the final state has none. The bound `Delta E<=-4` is therefore completion-independent inside the stated run-type assignment.

### The anonymous pieces do not need long interiors

Four gaps are single pancakes. The fifth is one isolated two-pancake block. Extra unused labels can be placed elsewhere in the anonymous intervals or outside the displayed window. Interior contributions cancel and are irrelevant.

### No successor bonus can repair it

`P` is a genuine full-stack potential. The failure is on the physical before/after states of one macro, not on an auxiliary leaf label. Telescoping cannot recover a nine-unit local deficit unless the strategy changes the macro or adds a new stateful amortization term.

## 6. What survives

The interface-locality observation from the previous note remains useful: a spectator-complete audit is bounded. What fails is the numerical hope that the existing P1 maneuver already supplies the missing five units.

The counterexample identifies the precise hostile motion:

```text
one bottom spectator block plus four spectator singletons
```

is transformed from a mostly homogeneous type word into a fully alternating one. The `2SB` reward is created rather than spent. Any repaired potential must not pay positively for unstructured alternation, or the maneuver must preserve/consume a stronger attachment relation that the spectator block cannot fake.

## 7. Updated odds

- present seven-cost reweighting: 0%;
- repair by changing only the coefficients of `H,SB,BB,T,U,J`: below 5%, because the hostile completion attacks the sign of the principal `SB` term;
- repair by replacing raw `SB` with a target-aware attachment or guardedness count: 15%;
- direct restart-sharing controller rather than 2009 reweighting: still the leading route.

This is an honest kill, not a bound.