# Complete exact one-return `9-9i` controller

## Theorem

Use the committed-bond potential from PR #51,

```text
Phi_M = 1799 S_M + 2395 B_M,
```

and charge `1100` per prefix reversal. Every exact archived `9-9i` self-return
incurs debt `11` and enters one of twelve positional modes.

> **Exact one-return theorem.** Every one of the twelve exact fine return modes
> has a deterministic continuation after a single archived return. Eleven modes
> use fixed object-boundary words. The remaining mode observes one target
> neighbor and then uses one of twenty fixed words. Every terminal branch has
> continuation slack at least `92`, uses at most eight further prefix
> reversals, and uses at most one observation.

Thus the complete return plus continuation uses at most

```text
6 + 8 = 14
```

physical prefix reversals. At scale `64`, charging `1/8` for the single
observation, the minimum net margin is

```text
64*92 - 64*11 - 8 = 5176,
```

or `647/8` in unscaled units.

## Twelve-mode policy

The fixed modes and retained words are

```text
core-g1-oldE-g0 : 8,5,7,4,10,6,3
core-g1-oldE-g1 : 8,2,11,7,2
core-g2-oldE-g0 : 10,7,9,6,10,4,7
core-g2-oldE-g1 : 10,4,11,5,2
core-g2-oldE-g2 : 10,2,11,5,2
core-g2-oldE-E  : 8,2,9,5,2
core-g3-oldE-g0 : 5,7,11,6,9,1,4
core-g3-oldE-g1 : 1,2,11,6,2,8,4
core-g3-oldE-g2 : 3,5,11,4,9,1,6
core-g3-oldE-g3 : 1,2,11,2,6,8,5
core-g3-oldE-E  : 3,5,9,4,7,1,4
```

Their continuation slacks are respectively

```text
92, 493, 92, 493, 493, 493, 92, 92, 92, 92, 688.
```

The remaining mode, `core-g0-oldE-g0`, observes endpoint `9`. Its twenty
canonical outcomes all escape directly. Hence the complete controller has

```text
11 fixed branches + 20 observed branches = 31 terminal branches.
```

This replaces the earlier endpoint-8 policy, which needed a second observation
on three children and had 93 terminal branches.

## Soundness

`build_all_exact_one_return_9_9i_certificate.py` regenerates the twelve exact
modes from the symbolic return identity and replays every word using the
repository gap-aware verifier.

`verify_all_exact_one_return_9_9i_independent.py` does not import the return-mode
constructor or either certificate builder. It independently reconstructs the
twelve modes from the hidden-target source identity, invokes the separate
independent observation verifier for the blocked mode, and replays every fixed
word. It checks all 31 terminal branches and the exact summary.

The committed-bond lifting theorem supplies arbitrary-size soundness. Each
symbolic token and every hidden gap component is a committed run. Object cuts
are committed-component boundaries. Declared target landings are committed;
undeclared physical target adjacencies remain uncommitted. Therefore target
completion and gap contents cannot lower the certified slack.

Some symbolic cuts become zero- or one-pancake physical prefixes when gaps are
empty. PR #51 proves that these are virtual tag updates or free commitments.
The physical no-op is omitted while the abstract step remains charged, so the
bound is conservative.

A single zero-flip observation followed by a finite reversal word gives an
immediate termination rank `1 > 0`.

## Consequence

The arbitrary-depth exact `9-9i` recurrence is eliminated after one traversal.
The previous two-return controller remains an independent cross-check but is no
longer needed for exact self-returns.

This does not yet prove the general `1799n/1100 + O(1)` bound. The remaining
work is confined to nonexact successors, other deficient P2 leaves, the
induction interface, the complete cycle graph, and global termination.

## Reproduction

```sh
python3 src/build_all_exact_one_return_9_9i_certificate.py \
  --output /tmp/all-exact-one-return.json
python3 src/verify_all_exact_one_return_9_9i_independent.py \
  /tmp/all-exact-one-return.json
python3 -m pytest -q \
  tests/test_observed_one_return_9_9i.py \
  tests/test_all_exact_one_return_9_9i.py
```
