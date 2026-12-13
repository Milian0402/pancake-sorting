# Completion reconciliation for the exact `9-9i` branch

## Result

The `exact-double-0` witness in
`PERSISTENT_9_9I_COMPLETION_OBSTRUCTION.md` is a valid counterexample to the
**maximal-run positional interface**. It is not a counterexample to the
repository's committed-bond controller.

For the marked state `(pi,M)`, only target bonds in `M` contribute to the
potential. Physically present target adjacencies outside `M` are deliberately
uncommitted. They supply no entry credit and incur no debt if a later legal cut
destroys them.

The exact seven-flip word has committed-bond gain `92` on every Hamiltonian
completion of its declared target forest. After two exact return debts and the
single observation charge, its batch margin is

```text
92 - 22 - 1/8 = 559/8,
64*92 - 64*22 - 8 = 4472.
```

Thus completion independence of this exact two-return branch is closed under
the persistent committed-bond semantics. The global `1799/1100` theorem remains
blocked by the separate `8-8c-a` and `8-8c-n` hard-episode recurrence.

## Why both calculations are correct

For the displayed completion, the ordinary maximal-run potential sees two
additional entry adjacencies:

```text
2-3: 1203
7-8: 1799
```

Their total credit is `3002`. The seven-flip word destroys both, so maximal-run
slack is

```text
92 - 3002 = -2910.
```

In the marked controller those accidental bonds are outside `M`. The source
committed components are precisely the symbolic token objects. Every cut is at
a committed-component boundary, declared landings are added to `M`, and no
commitment is forgotten. Consequently the endpoint calculation is the symbolic
one:

```text
19171 - 11379 - 7*1100 = 92.
```

This distinction is required. Calling the maximal-run counterexample a physical
refutation of the marked controller mixes two different potentials.

## Exhaustive completion theorem

The required target forest has three path components:

```text
7-4-1-0-6-5-13-12
2-9-8
3-11-10
```

It has exactly eight undirected Hamiltonian-cycle completions. The independent
verifier enumerates all of them, checks degree two and connectedness, replays
the committed object word, and separately evaluates maximal-run endpoints.

```text
target completions:       8
committed gain range:    92 .. 92
maximal-run gain range: -2910 .. 92
maximal-run blockers:     3
```

The arbitrary-completion part is not inferred from this finite count alone.
The lifting argument is structural: target edges outside `M` do not occur in
the marked potential, and a reversal cut between committed components preserves
every old edge of `M`. The eight-completion census independently checks the
specific finite forest and prevents the witness from drifting.

## Remaining theorem boundary

The exact branch can now be composed with the commit-all outer reset theorem.
The unresolved obligation is to materialize every physical close outcome of
`8-8c-a` and `8-8c-n`, preserve stable target and commitment identities through
redispatch, and prove that the resulting exact episode graph has no negative
directed cycle together with a strict global termination rank.

## Reproduction

```sh
PYTHONHASHSEED=0 python3 \
  src/verify_committed_bond_completion_reconciliation.py \
  --json-out /tmp/committed-bond-completion-reconciliation.json

python3 -m pytest -q \
  tests/test_committed_bond_completion_reconciliation.py \
  tests/test_persistent_9_9i_completion_obstruction.py \
  tests/test_committed_bond_lifting.py \
  tests/test_committed_bond_outer_reset.py
```
