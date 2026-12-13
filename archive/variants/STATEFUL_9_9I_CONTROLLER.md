# Stateful two-return controller for the `9-9i` recurrence

## Theorem proved here

Use the near-record potential

```text
Phi = 1799 S + 2395 B
```

and charge `1100` per prefix reversal. An exact fine `9-9i` return has

```text
(Delta B, Delta S, flips) = (-2, -1, 6)
```

and therefore score

```text
2395*(-2) + 1799*(-1) + 1100*6 = 11.
```

Two consecutive exact returns accumulate debt `22`.

> **Conditional two-return theorem.** For every concrete stack on which two
> consecutive archived `9-9i` actions both return to the exact fine `9-9i`
> interface, there is a continuation of at most eight prefix reversals, with at
> most one target-neighbor observation, that repays both return deficits. Every
> branch pays strictly at `(1799,2395,1100)`.

The exact double-return image contains 286 positional modes. Of these, 279 use a
fixed continuation. The other seven inspect one specified free endpoint. The
complete observation expansion has 191 outcomes, each with a fixed
continuation. No concrete outcome is selected by the algorithm after seeing a
coarser mode: every target-neighbor outcome is represented.

## Exact inequality

The independent path verifier reports continuation slack

```text
g = Phi(before) - Phi(after) - 1100*d.
```

All arithmetic is checked at scale 64. The two return deficits cost

```text
64*22 = 1408.
```

A target-neighbor observation is conservatively charged eight additional
micro-units. Thus every fixed branch satisfies

```text
64*g - 1408 >= 92,
```

and every observed branch satisfies

```text
64*g - 1408 - 8 >= 92.
```

Equivalently, the complete two-return action plus continuation has score at
most `-92/64 = -23/16`. The theorem is strict, not merely zero-slack.

## Executable proof graph

`src/compile_stateful_9_9i_controller.py` compiles the certificate into an
acyclic adversarial controller:

```text
conditional entry
  -> one of 286 exact double-return modes
  -> fixed escape, or one complete observation branch
  -> paid outer exit.
```

The graph has:

```text
479 states
947 edges
470 complete adversarial branches
maximum 20 physical flips, including the two six-flip returns
minimum branch margin 92 micro-units
```

A separate rank proves termination:

```text
entry: 3, double-return mode: 2, observed outcome: 1, exit: 0.
```

Every graph edge strictly lowers the rank. The independent verifier regenerates
all 286 modes, regenerates all 191 observation outcomes, replays every
continuation from the raw certificate, checks the graph edge-for-edge, and then
enumerates every root-to-exit branch.

## Algorithmic consequence

The arbitrary-depth exact-return family cannot remain a positive recurrent
class. After the second consecutive exact return, invoke this controller instead
of executing a third archived `9-9i` return. The resulting macro has at most 20
flips and pays the near-record potential with strict margin on every positional
mode and every observation outcome.

This is a real stateful improvement over the published action on that recurrent
class. It replaces an unbounded sequence of 11-point deficits by a bounded,
strictly paying escape.

## Proof boundary

This theorem is conditional on reaching the exact double-return interface. It
does not classify:

1. a nonexact successor after the first or second `9-9i` action;
2. hidden successors of the other deficient P2-family leaves; or
3. the complete attachment-aware recurrent quotient.

Consequently it is not, by itself, a new general pancake-sorting upper bound.
The remaining global step is to compile every deficient outer-controller exit
into a congruent attachment mode, use this controller on its exact branch, and
verify that the resulting complete graph has no positive target cycle.

## Reproduce

```sh
python3 src/verify_persistent_9_9i_certificate.py \
  --json-out /tmp/persistent_9_9i_audit.json

python3 src/compile_stateful_9_9i_controller.py \
  --output /tmp/stateful_9_9i_controller.json

python3 src/verify_stateful_9_9i_controller.py \
  /tmp/stateful_9_9i_controller.json

pytest -q \
  tests/test_persistent_9_9i_certificate.py \
  tests/test_stateful_9_9i_controller.py
```
