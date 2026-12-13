# World-record cycle oracle

The optimization target is the smallest asymptotic coefficient in

```text
f(n) <= alpha n + O(1).
```

For ordinary pancake sorting, a successful result must beat `18/11`. The
relevant obstruction is not an isolated leaf whose local arithmetic is tight.
It is a recurrent policy cycle whose total slack is zero.

## Why the previous solver misclassified `5/3`

The reveal-game solver charges observation and forgetting artificial
micro-costs to prohibit zero-flip stalling. That is sound for proving a ratio
strictly inside a policy's frontier, but it makes an exactly break-even policy
look infeasible. In particular, a genuine `5/3` strategy with zero raw slack
cannot also pay positive observation charges forever.

`src/record_cycle_oracle.py` separates the two obligations:

1. **Flip accounting:** observation and forgetting cost zero.
2. **Termination:** the chosen zero-flip transition graph must be acyclic.

The second condition yields an integer ranking function independently of the
potential accounting. Exact break-even policies can therefore be recognized
without permitting an infinite zero-flip play.

## Exact analysis

For every outcome edge the certificate determines a merge vector

```text
(delta singletons, delta blocks, flips).
```

At potential weights `(A, B)` and flip cost `C`, the raw edge weight is

```text
A * delta_singletons + B * delta_blocks - C * flips.
```

The oracle performs Bellman-Ford over exact rational numbers. A negative cycle
is an explicit counterexample. Otherwise the shortest-path potential makes
every reduced edge nonnegative. The zero-reduced-edge subgraph contains exactly
the zero-slack recurrent cycles.

An exact cutting-plane LP then minimizes `A/C` globally for the fixed policy,
with `C=1` and `0 <= B <= 2A`. Each violated constraint is returned by a
negative-cycle separation oracle. When separation stops, the candidate is
feasible on every recurrent cycle and is therefore the exact optimum. Simple
cycle enumeration is used only to describe the final critical SCCs, never to
justify the optimum.

Every optimum report includes nonnegative per-state rational credits, while
every zero-flip DAG includes a strict integer termination rank.

For a reveal-game policy, summing the edge inequalities until a sink gives

```text
flips before sink
    <= (A/C) * n + (credit[root] - credit[sink]) / C.
```

The sink then finishes in at most four more prefix reversals. Thus the report
proves an explicit additive constant as well as the coefficient. Optimizing the
coefficient does not require charging logical actions or mixing this finite
terminal correction into the recurrent-cycle economics.

`src/verify_record_cycle_proof.py` is a separate, deliberately small checker. It
does not import the optimizer. It independently parses the policy and checks all
rational edge inequalities and every termination-rank decrease in the retained
JSON proof object.

## New checked result: the cap-5 policy already contains Gates

Running the oracle on

```text
data/reveal_certificates/lazy_9_12_5_cap5.tsv
```

finds:

```text
original search weights: (A, B, C) = (9, 12, 5), ratio 9/5
exact fixed-policy optimum: (A, B, C) = (5, 7, 3), ratio 5/3
zero-flip graph: acyclic
```

Thus the existing 50-state, 110-outcome policy is not intrinsically a `1.8`
policy. Reweighted with a separate termination rank, it exactly recovers the
Gates-Papadimitriou coefficient `5/3`. The earlier cap-5 “refutation” of `5/3`
was caused by the positive micro-charges and credit cap, not by insufficient
tracked structure.

At normalized flip cost `C = 1`, both root credits are `4/3` and the unique
terminal sink has credit `1`. Including its four-flip completion gives the
explicit unconditional bound

```text
f(n) <= 5n/3 + 13/3.
```

At the optimum, one 29-state critical SCC remains. Its distinct simple-cycle
vectors are:

```text
(2, -1, 1)
(1,  1, 4)
(3,  0, 5) = (2, -1, 1) + (1, 1, 4)
(2,  2, 8) = 2 * (1, 1, 4)
```

Only the first two are primitive. Both are exactly tight at `(5, 7, 3)`. Any
attempt to push this particular policy below `5/3` must change an action on
both primitive critical-cycle families. Spending search outside that SCC cannot
change the coefficient.

The machine-readable report is retained in
`data/lazy_9_12_5_cap5_record_analysis.json`. Its 50 rational state credits and
50-state termination ranking are independently checked against all 110 outcomes.
The retained report was generated in an isolated worktree with semantic replay
marked as skipped; the normal oracle command first invokes the repository's
independent reveal-game outcome derivation, and the source policy is already a
committed certificate whose transition semantics were checked separately.

## World-record workflow

The same process should now be applied to a complete, independently verified
`18/11` policy:

1. reconstruct the published coverage policy, not only its 2,296 leaf macros;
2. verify every adversarial outcome and prove the zero-flip graph acyclic;
3. run the exact fixed-policy optimizer;
4. if the optimum is below `18/11`, emit the rational certificate immediately;
5. if the optimum is exactly `18/11`, generate alternatives only for actions
   inside the returned critical SCCs and rerun policy optimization.

The archived leaf file is insufficient for step 1 because its case-tree
coverage is absent. Until coverage is reconstructed, claims about recurrent
`18/11` cycles remain conditional.

## Commands

```bash
python src/record_cycle_oracle.py \
  data/reveal_certificates/lazy_9_12_5_cap5.tsv \
  --singleton 9 --block 12 --flip-cost 5

python src/verify_record_cycle_proof.py \
  data/reveal_certificates/lazy_9_12_5_cap5.tsv \
  data/lazy_9_12_5_cap5_record_analysis.json \
  --singleton 9 --block 12 --flip-cost 5

python -m pytest -q tests/test_record_cycle_oracle.py
```

The first command invokes the independent reveal-game outcome derivation before
doing cycle analysis. `--skip-semantic-verification` is available only for
isolated algorithm tests. The second command checks the retained rational proof
without trusting the optimizer.
