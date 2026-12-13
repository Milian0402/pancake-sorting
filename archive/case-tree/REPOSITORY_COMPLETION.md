# Repository completion map

## Source of truth

- `data/proof_status.json`: generated machine-readable frontier.
- `src/verify_repository_status.py`: fast fail-closed status verifier.
- `src/verify_near_record_global_bound.py`: canonical full theorem gate.
- `RECORD_1799_1100_PROOF.md`: audited mathematical narrative.

Historical experiment files remain useful evidence, but none may enable a
record claim unless the canonical gate reports `PROVED` with no open
obligations.

## Verification tiers

```bash
make verify          # deterministic status plus quick counterexample checks
make verify-full     # complete pytest suite, requires pinned Lean
```

`src/check_environment.py` reports missing prerequisites instead of converting
formal proof failures into skips. `tests/conftest.py` makes `src/` importable in
a clean checkout.

## Exact mathematical frontier

The candidate is

```text
f(n) <= 1799n/1100 + O(1).
```

It is not a theorem. Two gates remain:

1. replace the refuted positional two-return `9-9i` interface with a
   completion-aware reachable state;
2. retain exact post-close successors for both hard `8-8c` policies and prove
   nonnegative gain on every reachable cycle with a strict global rank.

The first gate has a committed physical counterexample, not merely an absent
proof. The second has a conservative `-401` self-cycle, not yet a concrete
repeating permutation.

## Branch policy

New proof work should branch from current `main` and change the generated status
ledger in the same commit as any claimed theorem progress. Old experimental
branches are evidence archives, not alternative sources of truth. A branch may
be merged only when its assertions are consumed by an independent verifier and
the canonical gate remains internally consistent.
