# Observation-assisted replacement for `8-1b-p`

## Result

After [setup](PUBLISHED_18_11.md#setup), inspect the archived P2 leaf with
`python3 scripts/cases_2009.py --show 8-1b-p` from the repository root.
It has vector `(-2,-1,6)` and therefore misses the near-record target
`(1799,2395,1100)` by `11`. The previous fixed object-boundary search found no
paying word through depth eight.

That depth result is not the actual obstruction. Observe the anonymous free end
of the block `P~`. In the canonical endpoint graph this is endpoint `3`. The
complete target-neighbor expansion has nineteen outcomes.

> **Replacement theorem.** Every one of the nineteen observation outcomes has
> a fixed object-boundary prefix-reversal word with nonnegative target score.
> The minimum slack is `92`, the maximum word length is seven, and only one
> zero-flip observation is used.

Charging the conservative observation cost `1/8`, the minimum margin is

```text
92 - 1/8 = 735/8,
64*92 - 8 = 5880.
```

Thus `8-1b-p` can be replaced directly. The archived six-flip P2 action is not
executed, so there is no incoming eleven-unit debt to repay.

## Endpoint reconstruction

Canonicalize the symbolic source as

```text
(0,1) (2,3) _ (4,5) _ (6,7) (8) _ (9) _ (10) _
```

with declared target relations

```text
0-7, 1-10, 2-5, 8-9.
```

These are respectively the visible relations `A-B`, `C-D`, `P-Q`, and `H-I`.
The internal token paths represent the four displayed blocks. Endpoint `3` is
the unnamed free end of `P~`.

A target-neighbor observation at endpoint `3` enumerates:

1. every compatible already tracked free endpoint; and
2. a fresh singleton, forward block endpoint, or reverse block endpoint in
   every elastic gap.

Target-degree conflicts and premature disconnected cycles are rejected. After
canonical renaming there are exactly nineteen children.

## Certificate

The retained path slacks are

```text
493, 688, 195, 195, 195, 195, 195, 894, 493,
 92,  92,  92,  92, 195, 195, 195, 195, 195, 195.
```

The longest paths have seven flips. All cuts lie between symbolic objects.
Under the committed-bond lifting theorem, they are therefore cuts between
committed components for arbitrary gap materializations. Declared landings are
committed. Other physical target adjacencies remain uncommitted and cannot
invalidate either the action or the score.

`build_observed_8_1b_p_replacement.py` regenerates the canonical observation
children with the repository expansion code and replays every path using the
gap-aware verifier.

`verify_observed_8_1b_p_independent.py` uses the independent observation and
replay implementation introduced for the exact one-return controller. It does
not import the builder, `cyclic_cases`, or the repository path verifier. It
regenerates all nineteen children, rejects duplicate outcomes, and checks every
path and margin.

## Consequence

The leaf previously retained as the hardest row of the nine-case near-record
probe is now closed by one observation. This does not by itself close all 308
deficient leaves, but it removes the strongest bounded-search obstruction to
observation-assisted P2 replacement.

## Reproduction

```sh
python3 src/build_observed_8_1b_p_replacement.py \
  --output /tmp/observed-8-1b-p.json
python3 src/verify_observed_8_1b_p_independent.py \
  /tmp/observed-8-1b-p.json
python3 -m pytest -q tests/test_observed_8_1b_p_replacement.py
```
