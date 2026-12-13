# Exact control for a faster pancake bound

## Verdict

The published `18/11` proof is the intended control. Its 2,296 leaf macros
replay and its reconstructed actions pass the forward check. The independent
coverage gate now discharges every reconstructed coordinate and parent-derived
marginal cell. It also closes every subset of the known raw roles and validates
a constructed maximal-run-endpoint observation language. The whole-control
assault can now start bounded leaf search without the missing historical
generator.

A faster result is therefore judged by one complete question:

> Can every leaf that fails proposed weights be replaced by an independently
> replayed paying macro while leaving the universal outer control unchanged?

No partial crack count is a theorem.

## Whole-control gate

`src/one_shot_record_assault.py`:

1. rechecks the archived leaf replay;
2. reruns the coverage and forward audits, stopping if either is incomplete;
3. extracts every leaf failing the requested weights;
4. runs `src/leaf_control_exact.cpp` on those leaves;
5. independently replays every reported replacement; and
6. emits one fail-closed target verdict only after the control gate closes.

Step 2 now exits cleanly. Passing `--skip-control-checks` is allowed for bounded
leaf experiments only. Even if every failing leaf receives a paying
replacement, the tool reports `candidate_replacements_complete` until concrete
replacement lifting, carried-spectator stability, successor congruence,
induction and termination are checked.

The native verdicts mean:

- `cracked`: a paying path was found and replayed;
- `holds`: the complete target-relevant graph was exhausted in the fixed
  object-boundary, no-splitting calculus;
- `resource_limit`: the case remains unresolved.

The exact search includes the cut after the first tracked object. That move can
reverse the orientation of the top block and create a paying boundary merge.

## Exact P1 obstruction

For published leaf `8-1b-e-b`, the archived six-flip macro pays at `(18,24,11)` with cuts
`9,7,8,4,9,3` and ledger `(delta S, delta B, flips) = (-5,+1,6)`.

Exact search returns `holds` at `13/8`, `49/30`, and
`(1799,2400,1100)`. At `13/8` it visits 11,646,215 nodes and 10,862,675
distinct states through the complete potential ceiling of 16.

This proves that those direct targets need more than pure leaf swapping in the
fixed calculus. It does not rule out every sub-record weight pair.

## Near-record P2 audit

The rational target

```text
(A,B,C) = (1799,2395,1100)
```

has coefficient `1799/1100 = 18/11 - 1/1100`. The P1 macro still pays, while a
published P2 macro misses by 11 scaled units.

`src/audit_near_record_p2.py` retains six previously verified five-flip P2
replacements and performs exact depth-eight search on three sibling cells. Two
additional cells crack at depth seven; one returns `holds_through_depth` at
eight. `src/verify_near_record_p2.py` independently replays the positive rows
and re-exhausts the negative row in an endpoint-only quotient.

This nine-row result is a bounded audit. It neither classifies every P2 leaf nor
proves the near-record target.

## Reproduce

```bash
c++ -O3 -DNDEBUG -march=native -std=c++20 \
  -Wall -Wextra -Wpedantic -Werror \
  src/leaf_control_exact.cpp -o /tmp/leaf_control_exact

python3 src/one_shot_record_assault.py \
  --searcher /tmp/leaf_control_exact \
  --singleton 18 --block 24 --flip-cost 11 \
  --table-mb 64 --seconds-per-case 60 \
  --results /tmp/control_18_11.tsv \
  --report /tmp/control_18_11.json

awk '$1 == "8-1b-e-b"' data/failing_252.tsv | \
  /tmp/leaf_control_exact /dev/stdin 13 18 8 1024 60

PYTHONHASHSEED=0 python3 src/audit_near_record_p2.py \
  --output /tmp/near_record_p2_probe.tsv
diff -u data/near_record_p2_probe.tsv /tmp/near_record_p2_probe.tsv
python3 src/verify_near_record_p2.py data/near_record_p2_probe.tsv
```

## Theorem gate

For target weights `(A,B,C)`, complete replacement of every failing leaf would
prove

```text
f(n) <= max(A/C, B/(2C)) n + O(1).
```

A new bound counts only after every failing leaf closes, every replacement
replays independently, the substituted outer control is re-audited, and the
resulting policy is checked on complete small permutation sets.

The record is unchanged.
