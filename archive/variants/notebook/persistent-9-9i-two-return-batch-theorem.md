# Persistent `9-9i` two-return batch theorem

## Statement

Work at the near-record weights

```text
(singleton, block, flip) = (1799, 2395, 1100).
```

Consider two successive exact fine returns through the archived `9-9i` P2
macro. After the second return, apply the committed fixed-word or
one-observation policy in `persistent_9_9i_two_return_certificate`.

> Every branch represented by the exact two-return positional image has
> nonnegative total score, including both incoming P2 debts and the observation
> charge. Its score is at least `559/8 = 69.875`.

The finite certificate contains 286 positional modes. Fixed words of at most
eight flips close 279 modes. The remaining seven modes close after one
specified target-neighbor observation, over all 191 generated outcomes.

## Accounting

A P2 macro has

```text
(delta blocks, delta singletons, flips) = (-2, -1, 6).
```

At the target weights its deficit is

```text
2395*(-2) + 1799*(-1) + 1100*6 = 11.
```

Two returns therefore cost 22. The minimum continuation slack is 92. At scale
64 the observation costs 8 micro-units, hence every branch has margin

```text
92*64 - 22*64 - 8 = 4472,
```

or `4472/64 = 559/8` score units.

`verify_persistent_9_9i_certificate.py` pins these quantities. The separate
`verify_persistent_9_9i_universe.py` implementation reconstructs the positional
universe, observation outcomes and path accounting without importing the mode
constructor, observation expander or gap verifier used by the certificate
builder.

## Stateful substitution

The certified controller fragment has the following history:

```text
ordinary exact 9-9i source
    -> one exact return remembered
    -> second exact return classified into one of 286 modes
    -> fixed word, or one observation followed by a fixed word
    -> universal root redispatch
```

The first exact return alone is not declared paying. The second return and the
selected continuation discharge both return debts. The fragment therefore
cannot be flattened into a one-return rule.

For facet accounting let

```text
L = -(18*deltaS + 24*deltaB + 11*flips)
R = -deltaS - 5*deltaB.
```

At facet parameter `m`, physical target credit is `m*L - R`. An observation
adds `1/8` to the adverse constant term. The stateful fragment compiler retains
these exact values branch by branch rather than replacing the certificate by a
single score measured only at `m=100`.

## Proof boundary

This theorem closes only the branch with two recognized exact `9-9i` returns.
It does not prove

```text
f(n) <= 1799n/1100 + O(1).
```

A complete controller still needs sound targets for paths that do not make the
first or second exact fine return, the other hidden P2 successors, the typed
induction rule, and a global termination rank. The fragment compiler emits
those exits as open ports rather than inventing edges.

## Reproduction

```sh
python3 src/verify_persistent_9_9i_certificate.py
python3 src/verify_persistent_9_9i_universe.py
python3 src/compile_persistent_9_9i_controller_fragment.py \
  --output /tmp/persistent_9_9i_controller_fragment.json
python3 src/verify_persistent_9_9i_controller_fragment.py \
  /tmp/persistent_9_9i_controller_fragment.json
python3 -m pytest -q \
  tests/test_persistent_9_9i_certificate.py \
  tests/test_persistent_9_9i_modes.py \
  tests/test_persistent_9_9i_independent_verifier.py \
  tests/test_persistent_9_9i_controller_fragment.py
```
