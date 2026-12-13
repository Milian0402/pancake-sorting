# Current near-record status

The active candidate is `1799/1100`, not the historical `13/8` target below.
It is **not proved**. The positional two-return `9-9i` interface has a verified
physical completion counterexample with slack `-2910`, and the hard `8-8c`
post-reset successor graph remains open. Run `make verify` for the current
machine-readable ledger. See `PERSISTENT_9_9I_COMPLETION_OBSTRUCTION.md`.

The remainder of this file is retained as historical `13/8` research context.

---

# Frozen proof target: `13/8`

The repository now has one improvement target:

```text
f(n) <= 13n/8 + O(1).
```

> **2026-08-06 update.** The route to this target now runs through the reveal
> game ([GAME_PROOF.md](GAME_PROOF.md)), which replaces both the recursive
> endpoint tree and the whole-token compound-macro language analyzed below.
> The bounded no-go recorded in this file is explained there: the whole-token
> language cannot express the classic drop-and-read-the-reveal chase at all,
> so its sustained rate is capped below every interesting target. Machine
> results so far: [REVEAL_GAME_RESULTS.md](REVEAL_GAME_RESULTS.md). The
> analysis below is retained as the record of why the language change was
> necessary.

`4/3` and `11/10` remain finite experiments only. No coefficient below `13/8`
should drive new implementation work until the `13/8` transition proof is
closed or a verified obstruction refutes the chosen invariant.

This document distinguishes a theorem, a conditional reduction, and finite
search evidence. The current work is **not yet a theorem**.

## Why the recursive endpoint tree was stopped

The previous sound tree uses

```text
Phi = 13 S + 26 B - 2 T,
```

with flip cost `8`, where `S` and `B` count tracked singleton and nonsingleton
cyclic-run parts and `T` counts block-occupied stack ends. It has the correct
envelope `Phi <= 13n`, and a closed tree would imply

```text
f(n) <= 13n/8 + 5/4.
```

The independent gap verifier rejects four optimistic paths and leaves 62 real
round-four obligations. Expanding those cases recursively is not the intended
next step: the earlier path-adjacency tree grows by roughly a factor of eight or
nine per round and propagates near-identical closure children.

The 62-case file in `data/sound_frontier_62.tsv` is therefore frozen as the
obstruction corpus for compound moves and amortized debt.

## Structural compression of the 62 obligations

`extract_chain_families.py` canonically relabels the endpoint multigraph. It
keeps block-internal edges distinct from declared target adjacencies and does
not use stack endpoint numbers as labels.

The 62 obligations reduce to exactly five unlabeled target-path topologies:

| family | cases |
| --- | ---: |
| F1 | 4 |
| F2 | 12 |
| F3 | 8 |
| F4 | 26 |
| F5 | 12 |

All 62 ordered placements remain distinct case variants. The compression is
therefore useful for discovering parameterized chain macros, but it does not
silently identify stack orientations or boundary placements.

The committed manifest is lossless and can be regenerated with the reproduction
commands below.

## Gates-Papadimitriou accounting at `13/8`

For the simpler potential

```text
P = 13 S + 18 B,
```

with flip cost `8`, the nine base cases have slacks

```text
case:   1  2  3  4   5  6  7  8  9
slack:  0  5 -1  5  10  2  2 -1 -1
```

Thus only cases 3, 8, and 9 incur debt, each by one unit. The published
compound moves have positive `13/8` slack:

```text
3-3:  drop 2 singletons and 2 blocks in 7 flips, slack 6
8-8:  drop 1 singleton  and 1 block  in 3 flips, slack 7
```

`check_gp_accounting.py` verifies this table exactly. The missing theorem is not
the arithmetic. It is exhaustive transition coverage showing that every debt
occurrence is routed into a repaying compound configuration.

## Bounded whole-token transition experiment

`search_compound_transitions.py` searches macros that reverse whole tracked
objects only. It preserves gap identity and orientation and retains one shortest
path to every exact symbolic state reached within the depth bound. The searcher
and `verify_compound_transitions.py` have separate parsers, transition models,
and canonical matchers. The verifier then independently:

1. preserves gap identity and orientation;
2. checks all relevant gap end types;
3. computes worst-case potential slack;
4. contracts consumed endpoint constraints; and
5. verifies the declared target partition up to endpoint relabeling.

At depth at most three, the fixed 62 sources produce:

```text
46,580 exact search states
1,077 independently replayed transition instances (592 source-target pairs)
62/62 sources with at least one transition
30 sources that can reach a directly paying round-four leaf
32 sources trapped in three SCCs of sizes 12, 12, and 8
```

Every supplied transition has negative weight. Searching the 32 trapped states
at exact depth four adds 1,358 transition instances. The combined 2,435
instances represent 648 source-target pairs, but do not change the trapped set
or its SCC sizes.

This is a bounded no-go result for the supplied macro language. In each trapped
finite component, selecting one supplied negative transition per state must
create a negative policy cycle. Bounded credits cannot repair that cycle.

It does **not** show that `13/8` is false, or rule out deeper whole-token macros
and unmatched intermediate case types. It shows that this regenerated bounded
corpus has no escape. The next useful extension is likely a block-interior cut,
a parameterized chain move, or a larger outcome language.

## Correct finite proof object

Hidden gap contents make a compound macro an action with several possible
outcomes. The algorithm selects an action; the concrete filling selects an
outcome. For each outcome `u -> v` with verified weight `w`, bounded integer
credits must satisfy

```text
w + q(u) - q(v) >= 0.
```

The repository now contains two certificate layers:

- `solve_credit_certificate.py` and `verify_credit_certificate.py` for a fixed
  directed transition graph;
- `solve_policy_credit_certificate.py` and
  `verify_policy_credit_certificate.py` for alternative macros with
  adversarial outcome sets.

For a fixed policy, feasibility is equivalent to absence of a negative directed
cycle. The policy solver performs exact action backtracking and prunes partial
policies as soon as their selected outcomes already contain a negative cycle.
The independent verifier checks every outcome inequality and binds the policy
and credits to the exact graph with SHA-256.

## The theorem acceptance gate

A future result may be called a `13/8` theorem only after all of the following
are machine checked:

1. **Control:** the archived `18/11` leaf macros now replay independently, but
   their exhaustive coverage and the mapping into this repository's case
   language must still be reconstructed. See `PUBLISHED_18_11.md`.
2. **Coverage:** every arbitrary nonterminal permutation reaches either a
   paying macro or one of the finite boundary states.
3. **Actions:** every open boundary state has a selected compound macro,
   including block-interior cuts where required.
4. **Outcomes:** every possible hidden-gap outcome of each selected macro is
   represented and independently replayed.
5. **Credits:** the selected outcome graph has an independently verified bounded
   credit certificate and no negative cycle.
6. **Envelope:** terminal accounting yields `13n/8 + O(1)`.

Until then, the accurate description is:

> A sound `13/8` candidate with a five-family obstruction corpus, a falsified
> whole-token macro language, and a proof-producing policy/credit framework.

## Reproduction

```sh
python src/extract_chain_families.py \
  data/sound_frontier_62.tsv /tmp/families.tsv \
  --summary /tmp/families.json --expect-cases 62 --expect-families 5

python src/check_gp_accounting.py data/gp_case_accounting.tsv

python src/verify_compound_transitions.py \
  data/sound_round4_cases.tsv \
  data/compound_candidates_depth3.tsv \
  /tmp/compound_verified.tsv

python src/analyze_compound_graph.py \
  data/sound_round4_verified.tsv \
  /tmp/compound_verified.tsv \
  /tmp/compound_report.json \
  --expect-hard 62 --expect-transitions 1077
```

The bounded candidate search can be regenerated manually with:

```sh
python src/search_compound_transitions.py \
  data/sound_round4_cases.tsv \
  data/sound_frontier_62.tsv \
  /tmp/compound_candidates.tsv \
  --max-depth 3 --expect-sources 62
```

Full local validation regenerates both the depth-three corpus and the exact
depth-four additions, byte-compares them with the committed snapshots, and then
runs the separate replay verifier and graph analysis.
