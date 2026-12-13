# Reproduction and evidence boundary

Run from the repository root. Both research checkers use only the Python
standard library; their conditions remain active under `python -O`.

```bash
python3 research/2026-09-13/checks/continue_replay.py > /tmp/continue.json
cmp research/2026-09-13/results/continue.json /tmp/continue.json
python3 research/2026-09-13/checks/faster_replay.py > /tmp/faster.json
cmp research/2026-09-13/results/faster.json /tmp/faster.json
make verify
```

`make verify-research` runs just the two standalone checkers. `make verify`
also runs the repository's existing proof-status gate and fast pytest suite.
Install pytest in your usual environment for that existing suite. The source
controller packages are not dependencies of the new checkers.

## Reproduced on September 13, 2026

| Check | Result |
| --- | --- |
| Exact affine-length signed-word traces | Both ten-to-nine identities have identical complete exits for the stated parameter guards. |
| Concrete rewrite substitutions | 120 first-family and 1,024 second-family signed-gap cases pass; three invalid guard inputs are rejected. |
| Mixed inverse loop | All 153 tails for sizes 7 through 11 return to the same planning state; adjoining a complete endpoint sorter compiles to a valid physical tape. |
| Ordinary-run spectrum | All 5,914 permutations of sizes 0 through 7 agree with their inverses. |
| Full physical-overhead identity | 11,824 complete tapes pass, including deliberately neutral and destructive flips. These use an independent elementary sorter, not the unrecovered adaptive controller. |
| Canonical protected seven-value witness | Complete 39-node exclusion through five flips; the six physical cuts `6,5,7,13,5,13` attain the target. |
| All 48 top-entry protected arrangements | 40 have a word of at most five flips; eight are excluded through five. Only the canonical six-flip upper witness is newly replayed here. |
| 32-value restart state | Four one-flip pair joins reach the exact marked residual; all committed bonds survive. |
| Positive repairs from that residual | Exact five- and eight-flip exits and every intermediate `F,B,L` count pass. The eight-flip integer gain is 225; plain-account gain is 1/4. |
| General four-pair word | Exact signed trace and 7,776 deterministic substitutions pass, including empty spectators and all 32 orientations. Empty `V` makes the last cut an identity; at most five physical flips are charged. |
| Existing repository checks | `make verify`: proof-status check, both new research checkers, and 44 existing tests pass. |

The local runs used Python 3.14, and the existing test suite used a temporary
environment with pytest 9.1.1. Normal and optimized Python runs produced
byte-identical JSON for both new checkers. Syntax compilation passed.
The retained results are [continue.json](results/continue.json) and
[faster.json](results/faster.json).

## Review and update on September 15, 2026

Review found that the paired-state counter checked partner closure across
all committed blocks together. It could accept separate blocks that split
a prescribed pair, such as `[0 1 2] [3 4 5]`. The counter now checks each
connected block separately. Six focused regression cases cover rejection
in normal and optimized Python, valid separate and joined blocks, free
intervals, and reversal. The seed-score proof also explicitly deletes
identity flips before its finite-word argument.

`make verify` passes the proof-status gate, both research checkers, and
**50 tests**, including the six new cases. Both standalone checkers still
produce byte-identical committed result JSON in normal and optimized Python.
The existing witness counts and gains are unchanged. Local documentation
links resolve. These runs used Python 3.14.3 and pytest 9.1.1; the full
Lean/slow suite was not run.

## Not reproduced or not established

- The original adaptive controller's 57,700-action census, finite Bellman
  equality counts, and complete sorting runs are source-reported. The new
  spectrum and overhead checks do not replace that census.
- The Coverage(166) source reports an exhaustive negative 24-choice/81-node
  certificate. This snapshot reproduces reachability and the positive repairs,
  not that original negative search. Its exact library and certificate remain
  necessary to independently certify the entire exclusion.
- Other large case libraries, exact-distance searches and controller bundles
  referenced in the histories were not retrieved. Their reported counts remain
  historical, not fresh test results.
- `make verify-full`, including the pinned Lean toolchain and slow checks, was
  not run. This change does not modify the existing formal certificates.
- No universal coefficient below `18/11` is proved. All-size statements rely on
  the explicit mathematical arguments and their guards, not finite samples.
