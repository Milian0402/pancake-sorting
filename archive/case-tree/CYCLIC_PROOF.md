# Cyclic-adjacency route to a `13/8` pancake bound

This branch changes the proof representation, not the pancake operation. Target
adjacency is taken on the cycle

```text
1 - 2 - ... - n - 1.
```

The existing exact finite scanner already uses this target-cycle symmetry. The
symbolic tree on `main` instead uses the path `1-2-...-n`, which forces a
special branch whenever a missing target neighbor is `1` or `n`. Those boundary
closures are the main source of the divergent close-child chains recorded in
`RESEARCH.md`.

## Reduction to ordinary sorting

A maximal cyclic run is a contiguous stack segment that walks around the target
cycle in either direction. Suppose every nonterminal cyclic case has a macro of
`d >= 1` prefix flips satisfying

```text
8d + 13 S(after) + 18 B(after)
    <= 13 S(before) + 18 B(before),
```

where `S` is the number of singleton cyclic runs and `B` the number of longer
cyclic runs. Repeating paying macros must terminate because the integer
potential drops by at least eight each time.

Initially,

```text
13S + 18B <= 13n,
```

because each longer run contains at least two pancakes. The terminal state is
one cyclic run and has potential `18`. Hence the macros spend at most

```text
(13n - 18) / 8
```

flips.

A one-run cyclic permutation is a rotation of the identity or of its reverse.
Write an ascending rotation as `A B`, where `A=[k,...,n]` and
`B=[1,...,k-1]`. Prefix lengths

```text
|A|, n, |B|
```

sort it. A descending rotation is `B^R A^R`; prefix lengths

```text
n, |A|, n, |B|
```

sort it. Trivial length-one flips are omitted. Thus the terminal correction
costs at most four flips, and a closed symbolic tree would prove

```text
f(n) <= 13n/8 + 7/4 = 13n/8 + O(1).
```

This coefficient is below both `5/3` and `18/11`.

## Why the expansion has no boundary branch

Every value has exactly two neighbors on the target cycle. For a tracked free
endpoint `u`, its missing neighbor is either:

1. a tracked endpoint with one free target-degree slot; or
2. an endpoint of an untracked maximal run lying in a positional gap.

These alternatives are exhaustive. Adding a tracked edge normally extends the
abstract target path. If it closes a cycle, injectivity into `C_n` makes the
case valid only when that cycle contains every tracked endpoint. The tracked
paths then cover all target values, every positional gap is forced empty, and
the case receives the `cycle` marker.

The expander chooses, among all free endpoints, the one with the fewest unique
canonical children. This changes branching order only. Every chosen endpoint
still gets the complete disjunction above.

## Proof status

The reduction and expansion rule are testable independently and are implemented
here. They do not by themselves prove `13/8`. A proof exists only when
`run_cyclic_tree.py` reports a zero frontier and every retained macro has passed
`verify_certificates`.

The runner exits nonzero while a frontier remains. Its output contains every
round, independently replayed paths, parent-child edges, and a machine-readable
summary. A successful run therefore means tree closure, not merely
finite-permutation success.
