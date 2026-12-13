# The `9-1c-p` typed induction candidate

The unique starred archive leaf is

```text
B~C _ D I _ ~A _ ~G*H _
```

with zero physical flips. It must not be inserted into a fixed-size action
graph as a free deletion, and its archived `delta S = -1` must not be counted
as 1799 units of potential credit.

## Guarded cyclic contraction

The controller matcher requires `~G*H` to materialize as a committed
target path with at least one atom before `G`, followed by `G-H`. In the target
cycle the local order is `G-H-I`. Delete `H`, replace target edges `G-H,H-I`
by `G-I`, and recursively sort the quotient cycle.

For a quotient prefix reversal, include `H` in the physical prefix exactly
when `G` is included. Since `G-H` remains inside one committed component, the
lifted cut never breaks it and deletion commutes with reversal.

The dynamic commitment map is:

```text
ordinary quotient bond e  <->  the same physical bond e
quotient bond G-I         <->  physical bonds G-H and H-I
```

Therefore commit-all reset commutes with contraction. The nontrivial
predecessor part keeps the distinguished component a block in both states, so
the committed-component potential is identical. A terminal quotient cyclic
run expands to a terminal full cyclic run, and the recursion rank drops from
`n` to `n-1`.

## What is verified

`src/verify_star_induction.py` pins and replays the full archive, locks the
exact star source, checks contraction/expansion of commitments, checks
commit-all reset before and after every enumerated legal flip, and checks
terminal expansion. Through `n=9`, it covers 540,208 commitment maps and
2,573,456 post-flip reset checks.

The arbitrary-size core is machine-checked in `proof/StarInduction.lean`. It
proves, for arbitrary spectator lists and arbitrary natural size, that deletion
commutes with a legal prefix reversal, the two G-H-I port orientations map to
G-I, all spectator commitments survive the dynamic commitment round trip, the
whole potential is identical, and the recursive size rank is strict.

## Physical premise bridge

The archive does not provide a standalone grammar for `*`, so the controller
does not infer one from punctuation. `src/verify_star_premise_bridge.py` gives
the sole marked child an explicit guarded matcher. It independently checks the
exact archived child, its exact reconstructed parent, the forward guard
round-trip, the `G-H-I` target path, both component orientations, and the free
commitment inequality. The forward coverage audit now rebuilds this child
instead of exempting it.

Lean proves for an arbitrary nonempty predecessor list that this matcher
exposes the physical `G-H` bond and has at least three atoms. Combined with the
existing all-size contraction proof, the typed leaf is now permitted by the
global gate. The remaining ordinary deficient leaves are discharged separately
by the source-replacement and anchored-terminal verifiers described in
`RECORD_1799_1100_PROOF.md`.

Reproduce the star proof with:

```sh
python3 src/verify_star_induction.py --maximum-n 9
```
