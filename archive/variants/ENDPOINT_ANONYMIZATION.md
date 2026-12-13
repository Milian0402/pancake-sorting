# Endpoint anonymization

## Why this is the next language upgrade

The archived 18/11 certificate uses up to 12 objects, but 69.6% of its block
instances retain at most one labelled end. The reveal game already forgets a
whole token; it could not forget one endpoint while preserving the run. At caps
8 through 12, that distinction keeps dead names alive, prevents states from
quotienting together, and makes the champion-scale search much larger than the
published proof language requires.

This change adds the missing reference semantics before any further cloud
search or C++ optimization.

## Semantics

`x` is an anonymous endpoint occurrence. Repeated `x` symbols do not denote the
same target value. Each occurrence is an independent forgotten endpoint.

An `anonymize:k` action decodes `k` as `2 * token_index + side` and:

1. applies only to one named end of a nonsingleton block;
2. keeps the block and its potential class unchanged;
3. replaces that end with `x`;
4. discards declared edges incident to the forgotten name; and
5. costs one micro-charge, like observation and whole-token forgetting.

The edge deletion deliberately over-approximates reality by freeing capacity at
the edge's other named endpoint. That gives the adversary extra branches, so it
is conservative.

Anonymous endpoints are positional occurrences, not permanently inaccessible
values. A later observation of a named endpoint branches over each anonymous
occurrence as a possible target neighbor. That occurrence is re-materialized
with a fresh name before the observed edge is added. This includes the important
case where the hidden end of the same block is rediscovered and the observation
closes the spanning target cycle.

At a later flip junction, an anonymous endpoint may merge or fail to merge. If
the merge absorbs the hidden meeting ends and closes the entire named cycle,
the successor is cycle-marked and all gaps are forced empty. A flip whose
abstract prefix is unchanged is still retained when anonymous ends occur:
reversing an `x,x` block can change which concrete hidden value reaches the
junction even though its printed token is symmetric.

Singletons are never partially anonymized. `x,x` therefore always means an
unlabelled block, not a singleton.

## Components

- `cyclic_cases.py` adds the anonymous endpoint language, canonicalization,
  observation rediscovery, validation, parsing, and endpoint forgetting.
- `anonymized_reveal_game.py` adds the search action and anonymous flip
  semantics while leaving the established searcher unchanged.
- `verify_anonymized_reveal_game.py` independently derives anonymous junctions
  and delegates file, observation, closure, and credit checks to the existing
  verifier.
- `model_check_anonymized_reveal_policy.py` extends the certificate-driven
  small-n concrete witness checker, including concrete rediscovery of hidden
  endpoints during observation.
- `xval_anonymized_semantics.py` compares generated actions against the
  verifier derivation across a bounded reachable frontier.
- `xval_anonymized_reveal_game.py` independently reconstructs bounded concrete
  witnesses, executes physical prefix flips, and checks transition coverage and
  potential drops without using the certificate model checker.
- `measure_endpoint_quotient.py` measures how many labels and unique states are
  removed when currently edge-irrelevant block ends are explicitly anonymized.

## Validation performed

The reference implementation passed:

- 24 committed semantic and integration regression tests;
- Python compilation for every changed module;
- exact action-set and drop agreement across 5,000 reachable states and 64,574
  actions, including 22,996 independently derived flip actions; and
- concrete bounded coverage across 500 symbolic states, 18,840 compatible
  concrete witnesses, and 226,824 action checks.

The concrete checker found a missing observation branch in the first version:
a named endpoint could have its missing target neighbor at an anonymous end.
The language now re-materializes that occurrence, and the counterexample is a
regression test in both the symbolic expansion and certificate model checker.

## Commands

After [reconstructing the inputs](../case-tree/PUBLISHED_18_11.md#setup),
run from `archive/variants`. The [endpoint modules](endpoint) preserve
the version of the reveal game that supports anonymous labels. The
case-tree snapshot uses a different representation. The first command
after setup should read 2,051 seeds and 500 tight seeds.

```bash
export PYTHONPATH="$PWD/endpoint:$PWD/../case-tree/src"
python src/measure_endpoint_quotient.py \
  ../case-tree/data/champion_seeds.tsv ../case-tree/data/champion_tight_seeds.tsv
python -m pytest -q tests/test_endpoint_anonymization.py tests/test_context_control_assault.py

python src/anonymized_reveal_game.py \
  --singleton 18 --block 24 --flip-cost 11 \
  --token-cap 8 --state-cap 2000000 --credit-cap 64 \
  --certificate /tmp/anonymous.tsv

python src/verify_anonymized_reveal_game.py /tmp/anonymous.tsv \
  --singleton 18 --block 24 --flip-cost 11

python src/model_check_anonymized_reveal_policy.py /tmp/anonymous.tsv \
  --singleton 18 --block 24 --flip-cost 11 --max-n 9

python src/xval_anonymized_semantics.py \
  --state-cap 5000 --depth 4

python src/xval_anonymized_reveal_game.py \
  --state-cap 500 --depth 3 --max-n 6
```

## Deliberate limit

`reveal_core.cpp` is not changed here. The Python implementation is the
executable reference contract. The next gate is to run the quotient measurement
on the champion-derived seeds, then port the action to C++ and require exact
Python/C++ action-set agreement before spending compute on cap-8 or larger
searches.
