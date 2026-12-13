# Exact refutation of the fixed one-return `9-9i` escape

## Verdict

The proposed one-return fixed whole-gap controller is false.

At weights

```text
(singleton, block, flip) = (1799, 2395, 1100),
```

the archived exact `9-9i` return incurs 11 units of debt. Its twelve retained
positional modes are useful, but one of them,

```text
core-g0-oldE-g0,
```

has no fixed whole-gap continuation with slack at least 11.

The exact optimum in that calculus is instead

```text
best continuation slack = -11,
best word               = 8,12,11,6,10,4.
```

The return followed by this best continuation therefore has combined margin

```text
-11 - 11 = -22.
```

This kills the claim that every exact fine return can be closed after one
traversal without observation or additional state.

## Why the finite exhaustion is complete

The blocked mode has seven tracked tokens and five declared target edges. A
normalized prefix reversal changes only its cut boundary. Every already
adjacent declared pair has already been collapsed, so one flip can create at
most one new declared contraction.

A contraction lowers the tracked singleton/block potential by at most 2395. If
a word has `m` contractions and `s` noncontracting flips, then

```text
slack <= m*(2395-1100) - 1100*s
      = 1295*m - 1100*s.
```

Here `m <= 5`. A word with slack at least 11 must consequently have `s <= 5`.
No longer word can evade the search.

Gap identities and orientations can also be quotiented away. With end credit
zero, the transition predicate asks only whether an object is a gap, while the
potential counts only tracked tokens. Erasing gap labels commutes with every
object cut and token contraction. Every paying full-state path would therefore
project to a paying quotient path.

The exact zero-one exhaustion visits all 327,155 quotient states reachable with
at most five noncontracting flips. Its maximum slack is `-11`.
`verify_one_return_9_9i_escape.py` independently repeats the exhaustion by
saturating all zero-setup contractions inside six setup layers and replays the
best word with the repository's gap-aware path verifier.

## Consequence

The negative result is narrow but decisive. It does not refute:

1. observing one target endpoint before continuing;
2. a continuation that cuts inside a gap or otherwise enriches the action
   language;
3. a different persistent-history invariant; or
4. the existing two-return certificate.

The next valid route is the committed-bond interpretation of the two-return
certificate. In that state space, uncommitted physical target adjacencies are
not treated as banked potential and may later be cut. That is a separate proof
architecture and should not be confused with this failed one-return fixed-word
claim.

## Reproduce

```sh
python3 src/audit_one_return_9_9i_escape.py \
  --output /tmp/one-return-9-9i-refutation.json

python3 src/verify_one_return_9_9i_escape.py \
  /tmp/one-return-9-9i-refutation.json

python3 -m pytest -q tests/test_one_return_9_9i_escape.py
```
