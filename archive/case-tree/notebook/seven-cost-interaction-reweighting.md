# Seven-cost interaction reweighting of the 2009 controller

## Status

Pure-mathematics lane. No search was run.

This note records a live candidate, not a record proof. The candidate is strong enough that it deserves a complete hostile audit before more potentials are invented.

Current odds:

- 20% that the archived 2009 controller already pays the candidate after a spectator-complete audit;
- 15% that a small repair of its P1 maneuver pays it;
- below 5% that the present note, without the missing audit lemma, is publishable.

## 1. Candidate potential

Let a stack be decomposed into its maximal cyclic-adjacency runs. A run of length one is a singleton and a run of length at least two is a block. Write

- `S` for the number of singleton runs;
- `B` for the number of block runs;
- `SB` for the number of neighboring run pairs of unlike type;
- `BB` for the number of neighboring block-block pairs;
- `T` for the number of stack ends occupied by a block;
- `U=1` when `B=0`, and `U=0` otherwise;
- `J=1` when `B=2` and both stack ends are blocks, and `J=0` otherwise;
- `H` for the number of neighboring equal-orientation block pairs whose facing target endpoints have absolute signed cyclic gap three.

Consider

```
P = 11 S + 18 B + E,
E = 3 H + 2 SB + BB - 4 T + 2 U + J.
```

This is the finite-search potential from `POTENTIAL_FRONTIER.md`, but the proposed price per flip is **seven**, not ten.

The elementary envelope already proved for this potential is

```
P <= 11 n + 2.
```

A sorted cyclic block has `P=10`. Consequently, a universal strategy satisfying

```
P(before) - P(after) >= 7 * flips
```

on every macro would give

```
f(n) <= (11n+2-10)/7 + O(1) = (11/7)n + O(1),
```

and

```
11/7 = 1.571428... < 18/11 = 1.636363....
```

No part of the argument below assumes that the cost-ten finite coverage extends to arbitrary `n`.

## 2. Why the 2009 controller is the right first adversary

The audited 2009 proof assigns weights 18 and 24 to singletons and blocks and charges 11 per flip. For a macro let

```
K_S = S_before - S_after,
K_B = B_before - B_after,
F   = number of flips.
```

Its verified inequality is

```
18 K_S + 24 K_B >= 11 F.
```

Define its old slack

```
q = 18 K_S + 24 K_B - 11 F >= 0.
```

The seven-cost interaction potential pays the same macro exactly when

```
11 K_S + 18 K_B + Delta E >= 7 F,
```

where `Delta E = E_before-E_after`. Eliminating `F` with the old accounting gives the exact requirement

```
Delta E >= (5 K_S - 30 K_B - 7 q)/11.        (R)
```

This identity is useful for three reasons.

1. Strict old surplus directly relaxes the interaction requirement.
2. Every old leaf can be re-audited without inventing a new global case tree.
3. The two binding historical pins become tiny integer targets.

For P1,

```
(K_S,K_B,F,q) = (5,-1,6,0),
```

so (R) is simply

```
Delta E >= 5.                                  (P1-7)
```

For P2,

```
(K_S,K_B,F,q) = (1,2,6,0),
```

so (R) is

```
Delta E >= -5.                                 (P2-7)
```

Thus P1 is the genuine test. P2 may spend five units of interaction potential and still pay seven per flip.

This is not the old `aS+bB` linear program in disguise. The base term alone misses P1 by five:

```
11*5 + 18*(-1) = 37 < 42.
```

The entire question is whether the attachment and guardedness terms force the missing five units.

## 3. The finite statement that would prove the bound

Let `C` be the complete 2009 case tree, interpreted as a controller on full stacks, not merely as 2,296 symbolic leaf strings.

### Seven-cost controller lemma

For every full stack reaching a leaf macro of `C`, execute that published macro. Then

```
Delta E >= (5 K_S - 30 K_B - 7q)/11.
```

If this lemma holds, the published controller plus `P` proves

```
f(n) <= 11n/7 + O(1).
```

The proof is the one-line telescoping argument above. The unique starred recursive deletion in the archive must be included as an induction step, not treated as a zero-flip physical transition.

The lemma is finite only after spectator semantics are handled correctly. Checking one canonical completion of each symbolic leaf is not enough.

## 4. Why spectators can be reduced to bounded interface data

The correction `E` was chosen so that prefix reversal is local at the run level.

### Interface-locality lemma

Fix a stack segment `X` consisting of complete maximal runs. Reversing all of `X` preserves each of the following internal quantities:

- the number of `SB` interfaces inside `X`;
- the number of `BB` interfaces inside `X`;
- the number of hard `H` interfaces inside `X`.

The first two statements are immediate because reversal only reverses the run-type word. For `H`, an internal adjacent pair `(A,B)` becomes `(rev(B),rev(A))`. Both block orientations change sign. The two old facing endpoints become the two new facing endpoints in opposite order, so equality of orientation and absolute signed target gap three are preserved.

Therefore a prefix reversal can change `E` only through

1. the cut interface;
2. the top and bottom indicators in `T`;
3. the bounded global flags `U,J`;
4. interfaces created or removed by the local contraction.

Interior spectator structure cancels exactly.

A spectator interval can consequently be summarized, for this audit, by bounded endpoint data:

- empty or nonempty;
- type of its first and last run;
- for a block endpoint, its orientation and exposed target endpoint;
- whether a neighboring block-block interface is hard;
- block count truncated to the information needed by `U` and `J`.

No length or interior run word is needed. This does **not** yet prove that the historical symbolic grammar transports those summaries unambiguously through every macro. It proves only that a bounded complete audit is possible.

## 5. Immediate hand checks

### P1 base arithmetic

Every P1 macro has one of the two audited edit multisets

```
2 SS contractions + 1 SB contraction + 1 BB contraction + 2 pure flips,
```

or

```
1 SS contraction + 3 SB contractions + 2 pure flips.
```

Both give `K_S=5`, `K_B=-1`, `F=6`. Hence exactly five units of `E` are required, independently of the order of those edits.

A crude transition-by-transition lower bound is useless: a pure prefix reversal can move an end block and lose several units of `E`. The needed statement is macro-level. This is consistent with the campaign's no-go results against per-flip credits.

### P2 base arithmetic

The audited edit multiset is

```
1 SB contraction + 2 BB contractions + 3 pure flips.
```

It gives `K_S=1`, `K_B=2`, `F=6`; the macro may increase `E` by five. P2 is therefore much less restrictive than P1 under this reweighting.

## 6. Hostile referee review

The following shortcuts are invalid.

### 6.1 Finite-search coverage is not the theorem

Cost-ten coverage through `n=12` says nothing by itself about the all-`n` seven-cost controller lemma. The proposed proof uses the historical controller's all-size case split, not extrapolation from small `n`.

### 6.2 A symbolic leaf is not a full stack

Anonymous gaps may begin or end with blocks, and their exposed labels may create or destroy `H`. A single canonical fill can overstate `Delta E`. Every endpoint signature must be adversarially quantified.

### 6.3 Line and cyclic adjacency must not be mixed silently

The archive's selected labels encode the line-adjacency proof. `P` uses cyclic target adjacency. The wrap pair can alter the maximal-run decomposition. A valid audit must either

- work with the cyclic convention throughout and include the wrap interface in the spectator signature, or
- define and re-prove a line version of `P` with the same `11n+O(1)` envelope.

### 6.4 The starred leaf is recursive accounting

Case `9-1c-p` is not a physical zero-flip deletion. It must close under induction with the correct change in `P` and only an `O(1)` boundary discrepancy.

### 6.5 Reweighting leaves is not enough without successor closure

The old controller must return to a state covered by the same induction hypothesis. The proof cannot assign a favorable terminal bonus to one leaf and forget the successor. Here the proposed safeguard is that `P` is a genuine full-stack potential and telescopes across the actual successor stack. This still has to be checked against the controller's contraction semantics.

## 7. Exact next proof obligation

Do not search for another potential until the following has been decided.

> **Spectator-complete P1 lemma.** For every full completion of every P1 leaf of the audited 2009 case tree, the published six-flip macro satisfies `Delta E >= 5`, or there is an explicit bounded repair macro with the same contraction outcome and total seven-cost inequality.

A counterexample should be recorded by its bounded interface signature, not by a large permutation. If P1 survives, repeat the same audit for P2 and then the strict-surplus leaves using (R).

The interface-locality lemma shows that this is a bounded mathematical case analysis. It does not show that the answer is positive.

## 8. Present conclusion

The candidate is alive for a specific reason: the richer potential need recover only five units on P1, while P2 has five units of tolerance. The route avoids the cap-4 compilation problem and the bounded-credit farming problem because `E` is a physical full-stack quantity.

The proof is not complete. Its single binding lemma is the spectator-complete P1 inequality above. The next honest action is to decide that lemma, first on the archived traces and then as a symbolic interface argument.