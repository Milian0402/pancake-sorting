# September 2026 · Pairings, rewrites and monotone segments

These results apply to particular patterns or accounting rules. The general upper bound came later.

- [Identities for sequences of flips](continue-proofs.md)
- [Restart examples and a proof about ordered segments](faster-proofs.md)
- [Replays and limitations](verification.md)

## Results worth carrying forward

The early pairing work develops common-cut batches, connected-component
consolidations, guarded return repairs, global debt accounts and early finishing
criteria. Later work moves through noncrossing covers, monotone seeds, mixed
sandwich sorting, collision decompositions and projection covers. These are useful local or input-class results; they do not cover all permutations.

The monotone-seed sorter is already implemented in this archive. An increasing
contiguous seed of length `M` gives a complete sorting word of length at most
`2(n-M)+2`; a decreasing seed gives `2(n-M)+3`. Reuse the existing
[proof](../../notebook/monotone-seed-sort.md),
[implementation](../../src/monotone_seed_sort.py) and
[tests](../../tests/test_monotone_seed_sort.py).
The new seed-score equivalence explains why optimizing unrestricted seed
preparation does not by itself simplify the original sorting-distance problem.

The final continuation strategy reports total coverage, physical compilation
and termination with bound `(5n+5)/3`. The final restart replacement reports a
total `7n/4+3/2` fallback. Their record-cost inequalities remain open, and their
original controller bundles were not recovered in this snapshot. The new
standalone checkers reproduce selected mathematical claims, not those complete
controllers or their reported census totals.

## Corrections that must survive any future reuse

| Earlier route | Current conclusion |
| --- | --- |
| Universal successful single-restart episode, Coverage(166) | Refuted in the source by a reachable 32-value state. The conditional `8149/4980` arithmetic survives, but its universal premise is false. This snapshot independently replays reachability and the later repairs; it does not reproduce the original 24-choice negative search. |
| Universal `5F/4+O(1)` prescribed-pair grouping | Refuted by an all-size sandwich family requiring `4F/3-1` pairing flips. This is a pairing lower bound, not a sorting lower bound. |
| Fresh credit whenever an old core reappears | Invalid without global accounting. A local first appearance need not provide unused credit. |
| Positive linear savings from the default ten-to-nine optimizer | Refuted for that optimizer by an explicit family with bounded savings. Both exact-output rewrite identities survive. |
| High collision density forces many short component cycles | False; density alone does not supply the required short-cycle cover. |
| Every expanded-menu contraction supplies fresh ordinary progress | False; a four-flip mixed-representation loop returns to the same state for arbitrary tails. A strictly decreasing adaptive cost envelope excludes selecting the loop. |
| Five flips always compress the protected seven-value witness at top | False in the stated protected-gap model. The supplied six-flip word succeeds. |

Use separate notation for free **pairs** `F`, singleton runs `s`, committed
blocks `B` and maximal cyclic runs `b`. The accounts `(13F+9B)/4`,
`(13F+8B)/4`, `18s+24b` and `5s+7b` have different charges. Likewise a
word with a changed exit needs redispatch; it cannot be substituted into a
fixed continuation as an exact-output rewrite.

## Remaining theorem obligation

For a complete physical sorting tape and ordinary adjacency count `a`,

```text
T = n-1-a(initial)+H,     H = N_neutral + 2*N_destroying.
```

Thus a strict record requires a uniform bound on the actual overhead, or an
equivalent positive linear saving from a fully specified total strategy.
Neither a successful finite census nor an inventory of available contractions
establishes that bound. General coverage, every setup and terminal flip, and
the actual successor state must stay in the same proof.
