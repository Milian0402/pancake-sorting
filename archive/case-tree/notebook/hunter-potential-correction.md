# Correcting the Hunter potential experiment

Status: exact finite mathematics and independent implementations. **No new
asymptotic upper bound is claimed.**

## Verdict

The merged three-halves experiment used the wrong object in two places:

1. it treated ordinary linear `|a-b|=1` runs as Hunter blocks, omitting the
   cyclic adjacency between `0` and `n-1` and the fixed partner-closure rule;
2. it measured distance to the identity, whereas Hunter's potential phase ends
   when the permutation is one cyclic target run.

The counterexample is immediate:

```text
1 0 5 4 3 2
```

For `n=6`, this entire word is one cyclic target run and every value has its
fixed partner in that run. Thus Hunter's counts are `S=0, B=1`, `nu=2`, and the
correct phase distance is zero. The retired checker split it into two linear
runs and assigned four flips to reach the identity.

Consequently the old finite `d <= nu + 1/2` table, the claimed descending-run
"tight set", and all conclusions that used that classification are withdrawn.
Concrete flip identities remain identities, but they are no longer evidence
that their families bind Hunter's potential.

## Correct definition

Use zero-based values and the fixed matching

```text
(0,1), (2,3), ..., (n-2,n-1).
```

Two consecutive stack values are target-adjacent when they differ by `+1` or
`-1` modulo `n`. These adjacencies partition the stack into maximal cyclic
runs, Hunter's relation `~`.

A value is free when its fixed partner lies in a different `~`-run. Within one
`~`-run, all values whose partners also lie in that run form one Hunter block.
Let `S` count free values and `B` count these blocks. Then

```text
nu = 3S/2 + 2B.
```

The phase terminal set is every rotation of `0,1,...,n-1` and every reversal
of such a rotation. At a terminal, `S=0`, `B=1`, and `nu=2`.

`src/hunter_potential.py` is a definition-level reference implementation.
`src/exhaust_potential_gap.c` is an independent optimized implementation.
The tests exhaustively compare two Python derivations through `n=6` and pin the
six-pancake regression above.

## Correct exact result through n=10

Let `D(pi)` be exact prefix-reversal distance from `pi` to the complete
one-cyclic-run terminal set. Define

```text
gap2(pi) = 2D(pi) - 3S(pi) - 4B(pi) = 2(D(pi)-nu(pi)).
```

The complete prefix graph was scanned for every even `n <= 10`:

| n | states | max D | max gap2 | max nonterminal gap2 |
| ---: | ---: | ---: | ---: | ---: |
| 2 | 2 | 0 | -4 | none |
| 4 | 24 | 2 | -4 | -6 |
| 6 | 720 | 5 | -4 | -6 |
| 8 | 40,320 | 8 | -4 | -6 |
| 10 | 3,628,800 | 10 | -4 | -6 |

Thus, for every checked state,

```text
D(pi) <= nu(pi) - 2,
```

and every checked nonterminal has the stronger inequality

```text
D(pi) <= nu(pi) - 3.
```

The only states attaining `gap2=-4` are terminals. This is substantially
stronger finite evidence than the withdrawn experiment, but it is still finite
evidence. It does not supply an `n`-uniform strategy.

Reproduce:

```bash
cc -O3 -std=c11 src/exhaust_potential_gap.c -o exhaust_potential_gap
./exhaust_potential_gap 10
```

The retained byte-for-byte output is
`data/hunter_potential_gap_exact.tsv`.

## The corrected frontier says both good and bad things

For each `n >= 4`, call a nonterminal state *frontier-tight* when it attains the
checked maximum `gap2=-6`, equivalently `D=nu-3`.

The scanner also inspects the exact shortest-path DAG.

| n | frontier states | no paying optimal first flip | shortest paying optimal macro depth 1 / 2 / 3 |
| ---: | ---: | ---: | ---: |
| 4 | 8 | 0 | 8 / 0 / 0 |
| 6 | 54 | 24 | 30 / 24 / 0 |
| 8 | 216 | 144 | 72 / 136 / 8 |
| 10 | 700 | 520 | 180 / 490 / 30 |

A "paying" prefix of length `l` lowers `nu` by at least `l`. At `n=10`, 520
of the 700 frontier states have no distance-decreasing first flip that pays for
itself. The null-setup phenomenon therefore survives the corrected model and
is not an artifact of the retired checker.

At the same time, every checked frontier state has an optimal paying prefix of
length at most three. This is the most useful new clue: the corrected finite
frontier does not presently demand the long macros suggested by the wrong
potential. A plausible paper-style attack is now to classify these one-, two-,
and three-flip frontier macros under Hunter's actual equivalence relation and
prove a finite symbolic coverage lemma.

The quantifiers matter. The table does **not** show that every arbitrary-size
state has such a macro, nor that a macro selected from finite exact distance is
recognizable from bounded symbolic information.

## Exact quotient: 700 states become 70 obligations

There is a natural order-`n` group of value relabelings preserving both the
target cycle and the fixed matching:

```text
v -> v + 2k              (mod n),
v -> 1 - v + 2k          (mod n).
```

These are the even rotations and matching-preserving reflections. They preserve
every prefix cut depth, Hunter's counts, the terminal set, and exact distance.
Their action on a permutation is free, so every orbit has exactly `n` states.

The compressed raw frontier and its exact quotient are retained in
`data/hunter_frontier_exact.tsv.gz` and `data/hunter_frontier_orbits.tsv`:

| n | frontier states | orbits | macro depths 1 / 2 / 3 |
| ---: | ---: | ---: | ---: |
| 4 | 8 | 2 | 2 / 0 / 0 |
| 6 | 54 | 9 | 5 / 4 / 0 |
| 8 | 216 | 27 | 9 / 17 / 1 |
| 10 | 700 | 70 | 18 / 49 / 3 |

The quotient script independently verifies that each relabeling preserves
partnerhood and target adjacency, that every orbit is complete, that all orbit
members agree on the exact metrics, and that the retained cut sequence pays on
the canonical representative.

This is the most actionable finite artifact from the corrected route. Instead
of an informal family guess, the next symbolic proof attempt has a deterministic
catalog of 70 representative `n=10` obligations, only three of which need a
three-flip macro. The remaining quantifier is explicit: prove that a finite or
parameterized symbolic family subsumes these representatives and every larger
state.

## What survives from the earlier 3/2 work

Still valid as stated within their own models:

- Hunter's original prefix-plus-suffix theorem and potential accounting;
- the explicit batching word identity, because it is an algebraic identity on
  whole blocks;
- the signed-strip exhaustive results, as finite facts about that abstract
  strip model;
- the concrete two-pair handoff word identity;
- the observation that Case 4 is the only Hunter case whose published move
  uses a suffix reversal.

Withdrawn or downgraded:

- the old exact `nu+1/2` table and its "necessary condition" language;
- the descending-run tight-set characterization;
- the claim that shuttle families are the binding Hunter configurations;
- greedy and bounded-lookahead gap measurements that used the retired `nu`;
- the arbitrary-`B` all-block claim unless and until its proof, rather than
  only its finite pair-block checks, is committed and reviewed.

## Remaining theorem

The record is still unchanged. To prove prefix-only `3/2`, one needs an
`n`-uniform construction taking every state to one cyclic target run in

```text
nu(initial) - 2 + O(1)
```

prefix reversals. The corrected finite scan says this target is compatible with
every state through `n=10` and that its exact frontier admits paying optimal
macros of depth at most three. Turning that observation into a symbolic
coverage theorem is now the cleanest live task.
