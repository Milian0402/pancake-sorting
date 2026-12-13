# Persistent 9-9i completion obstruction

## Result

The 286-mode two-return artifact is internally valid only in its declared-edge
abstraction. It is not sound under arbitrary completion of the target cycle.
A legal completion of `exact-double-0` turns symbolic slack `92` into physical
slack `-2910`.

This refutes the positional interface, not the candidate weights and not every
history-aware refinement.

## Exact witness

The committed mode is

```text
0~1 _ 2 _ 3 _ 4 5~6 _ 7 _ 8~9 _ 10~11 _ 12~13 _
```

with declared target edges

```text
0-6, 1-4, 2-9, 3-11, 4-7, 5-13.
```

The target cycle

```text
12,13,5,6,0,1,4,7,8,9,2,3,11,10
```

adds exactly `7-8`, `2-3`, and `10-12`. Empty gaps give the concrete stack
`0,1,...,13`. The stored object cuts

```text
12,9,11,6,14,8,11
```

lift to physical prefix lengths

```text
10,7,10,6,14,6,13.
```

The final stack is

```text
8,9,2,1,0,6,5,13,12,11,10,3,4,7.
```

## Exact accounting

The symbolic partition omits two target bonds already present at entry:

- `2-3`, worth `2*1799 - 2395 = 1203`;
- `7-8`, worth `1799`.

The hidden initial credit is therefore `3002`. The symbolic calculation is

```text
19171 - 11379 - 7*1100 = 92.
```

The true calculation is

```text
92 - 3002 = -2910.
```

After the two accumulated 11-point return losses, the scaled batch margin is

```text
64*(-2910) - 64*(2*11) = -187648.
```

## Smallest remaining theorem

A sound successor interface must establish one of these facts:

1. this cyclic order, orientation, or gap occupancy is unreachable after two
   exact `9-9i` returns; or
2. the state retains cyclic component order, orientation, occupied completion
   junctions, and the debit from every initially present completion bond that a
   continuation can destroy.

Positional mode alone is not a congruence for physical potential change. No
coefficient below `18/11` follows until this completion-state theorem, the full
recurrent graph, and termination are independently verified.

## Reproduction

```sh
PYTHONHASHSEED=0 python3 \
  src/verify_persistent_9_9i_completion_obstruction.py \
  --json-out /tmp/persistent_9_9i_completion_counterexample.json

diff -u \
  data/persistent_9_9i_completion_counterexample.json \
  /tmp/persistent_9_9i_completion_counterexample.json

python3 -m pytest -q \
  tests/test_persistent_9_9i_completion_obstruction.py
```
