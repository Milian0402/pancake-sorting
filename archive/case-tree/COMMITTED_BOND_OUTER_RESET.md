# Commit-all reset wrapper for the outer controller

## Result

The committed-bond state introduced in PR #51 is compatible with every ordinary
physical macro in the archived controller.

At a dispatch boundary, commit every target-cycle edge that is currently
physically adjacent. This makes the committed components exactly the maximal
target-adjacency runs. Execute the selected archived macro while committing only
its declared landings and leaving accidental intermediate target adjacencies
uncommitted. At the macro exit, commit every target edge that still survives.

> **Commit-all reset theorem.** The source and exit committed-bond potentials
> are exactly the source and exit maximal-run potentials used by the archived
> certificate. Every nondeficient archived physical leaf therefore has exactly
> its original endpoint score under the committed-bond execution.

This closes a major composition concern. Ordinary archive macros do not need a
new attachment quotient merely to coexist with marked state.

## 1. Free reset

For a physical stack `pi`, let

```text
F(pi) = target-cycle edges physically adjacent in pi.
```

A marked state has a committed subset `M <= F(pi)`. Adding an edge from
`F(pi)-M` merges two adjacent committed components. At weights

```text
(singleton, block) = (1799,2395),
```

the possible potential drops are

```text
SS: 2*1799 - 2395 = 1203,
SB: 1799,
BB: 2395.
```

Thus replacing `M` by `F(pi)` never increases the potential. After the reset,
committed components are exactly maximal physical target runs.

The verifier independently checks this monotonicity over every marked stack
through seven pancakes:

```text
marked states:          32,920
optional commitments:   48,986
maximum observed drop:  10,198
```

The finite check is regression evidence. The three merge identities above are
the arbitrary-size proof.

## 2. Archived cuts preserve source commitments

The archived certificate has 2,295 physical leaves and one starred induction
discharge. Across the physical leaves it contains 15,915 prefix-reversal
transitions.

The existing concrete cut-lifting audit proves for every transition that:

1. the marker lies between symbolic objects;
2. the selected prefix contains a named run;
3. the physical cut is at a whole-run boundary; and
4. whole-run reversal projects back to the symbolic state.

At source reset, every maximal run is one committed component. Therefore every
first cut is at a committed-component boundary and preserves all commitments.

After a declared landing, the controller commits that target edge and the
symbolic transition collapses the two objects. Every later marker remains
between symbolic objects, so no later archived cut crosses the new commitment.
An accidental target adjacency is not collapsed and remains uncommitted, so it
does not constrain a later cut.

A symbolic prefix that materializes to zero or one physical pancake is omitted.
Its tag transport is still applied and the certificate continues to charge the
flip, making the physical execution only cheaper.

## 3. Endpoint identity

Let `Phi_M` be the committed-run potential and `Phi_max` the maximal-run
potential.

At the source reset,

```text
M = F(pi_before),
Phi_M(pi_before) = Phi_max(pi_before).
```

At the exit reset,

```text
M = F(pi_after),
Phi_M(pi_after) = Phi_max(pi_after).
```

Consequently, for every archived word of `d` flips,

```text
Phi_M(before) - Phi_M(after) - 1100*d
 =
Phi_max(before) - Phi_max(after) - 1100*d.             (1)
```

This is an exact identity, not a dominance estimate. Intermediate accidental
bonds disappear from both sides because they were never committed.

## 4. Near-record census

At `(1799,2395,1100)`, equation (1) lifts every already-paying physical leaf
unchanged:

```text
paying physical leaves:     1,987
deficient physical leaves:    308
```

The residual deficits are exactly

```text
307 leaves with deficit 11,
  1 leaf  with deficit 22.
```

Thus committed-bond semantics introduces no new obstruction among the 1,987
ordinary paying leaves. It also does not hide the 308 real P2-family debts.
Those still require replacement or amortization.

## 5. What this closes

The theorem removes the global obligation

```text
prove that ordinary archived macros can coexist with persistent commitments.
```

The answer is a wrapper:

```text
commit all at dispatch
-> execute archived object word
-> commit declared landings only
-> commit all at exit.
```

The special stateful repair can opt out of the final reset while it needs to
cut an accidental target adjacency later. Once it exits to the outer
controller, it performs the reset for free and returns to the ordinary maximal
run interface.

## 6. Remaining proof boundary

This theorem does not settle:

1. the 308 deficient physical leaves;
2. nonexact exits from the special `9-9i` controller;
3. attachment-aware succession between special repairs;
4. the unique starred induction transition;
5. the complete cycle-credit certificate; or
6. global termination.

Combined with the observation-assisted one-return theorem, the exact recurrent
`9-9i` branch is no longer the main obstruction. The remaining target is now
the finite set of nonexact and other deficient P2 exits.

## 7. Reproduction

```sh
python3 src/verify_committed_bond_outer_reset.py \
  --maximum-n 7 \
  --json-out /tmp/committed-bond-outer-reset.json

python3 -m pytest -q tests/test_committed_bond_outer_reset.py
```
