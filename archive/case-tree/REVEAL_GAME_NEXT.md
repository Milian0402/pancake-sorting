# Reveal game: the road below 1.8

Ordered by expected value per unit of work, based on what the descent showed.

## 1. A compiled solver core — DONE

`src/reveal_core.cpp` reimplements canonicalization, the full outcome
enumeration, and the lazy solver; `src/xval_reveal_core.py` proved exact
agreement with the Python semantics over every cap-3 state, and its
certificates replay through the independent verifier. Throughput is roughly
50k explored states per second (about 20x PyPy): the 1.8 closure at cap 4
reproduces, trace-identical, in 1.7 seconds. Twelve-million-state sweeps of
the open rungs at caps 4 and 5 are now routine.

## 2. Smarter exploration than optimistic wandering

The unseeded lazy explorer expands where the optimistic measure walks, and
with unexplored states counted as free, that guidance degenerates near the
frontier: it spreads breadth-first through junk states instead of deepening
the juggling lines a certificate needs. Certificate seeding (warm-starting
from an easier ratio's closure) is implemented and being evaluated. Further
options, in order of ambition: prioritize expansion of states with more
declared edges (structure-rich states are where certificates live), guide by
the high-low gap along the current best policy, and policy-iteration probes
that evaluate one candidate policy exactly instead of pricing the whole
fringe.

## 3. State-language upgrades

- End credits (the `-2T` term of the earlier sound tree): worth about two
  raw units of slack exactly in the endgame configurations where the cap-3
  descent's binding debts sit. Requires end-type branching in flip outcomes;
  the old conservative gap-end enumeration in
  `verify_gap_end_certificates.py` is the template.
- Non-edges (remembering refuted adjacencies): prunes repeated adversary
  denials; cheap to add to the case language, moderate state growth.
- Block-interior cuts: the action PROOF_STATUS.md already called for, and
  per Hunter's barrier analysis (arXiv:2211.14678) the only known way past
  3/2 asymptotically. In the game this is a flip at a non-boundary position
  with adversarial outcomes over where the cut lands inside the block.

## 4. Where the ratios should fall

Cap 3 is exactly 1.8. Gates-Papadimitriou's analysis juggles about four to
five tracked entities with four-flip repair sequences, which corresponds to
caps 5-6 here; the published 18/11 uses strictly deeper composition. The
descent so far always closed each rung with the block weight near 4A/3, the
proportion both published proofs use, so the weight space is behaving as
expected and the binding constraint is search reach, not the potential
shape.

## 5. Publication-shaped follow-through

The game formulation itself appears to be new (checked against the
literature in August 2026). Even at 1.8 the artifact is: a sound,
independently verified, exhaustively model-checked, fully machine-generated
upper-bound pipeline for prefix reversals. If a compiled search closes 5/3,
that is a machine re-derivation of Gates-Papadimitriou; anything below
18/11 = 1.6363 is a new record.

## Wave-1 post-mortem (2026-08-07, cloud)

Twenty cap-6 attempts at 25M-state budgets timed out at four hours without
verdicts and were stopped; cost on the order of tens of dollars, zero
information. Root causes, all fixable: budgets sized on the local M5 Max
while Modal's cores run this workload several times slower; a flat four-hour
timeout instead of budget-calibrated ones; ordered result collection hiding
partial progress; and a flat 24GB memory reservation. Any future wave (which
requires explicit approval) must first run a one-container calibration
attempt to measure cloud states-per-second, then size budgets to finish in
half the timeout, collect results as completed, and reserve memory per
budget. With the adaptive check cadence and those fixes, the same twenty
attempts would cost a third as much and actually report.

## The cap-6 decision (2026-08-09)

Cap 5 is closed as a chapter: `1.8` proven, `5/3` exactly refuted at both
Gates weights under the 64-flip credit bound, the record-side rungs open at
12M states. The Gates fight and everything below it now provably lives at
cap 6 or higher. Three funded paths, none launched without approval:

1. Local cap-6 probes now: free, RAM-bounded (48GB) to modest budgets;
   worth one calibration probe to measure the cap-6 state economy.
2. Calibrated single-core Modal wave at cap 6: the post-mortem protocol
   (calibrate one container, size budgets to finish, as-completed results,
   usage-billed memory), roughly $40-100 inside the ~$350 credits.
3. The multithreaded core (about a week of engineering): 8-16x per attempt,
   after which both local and cloud attempts at caps 6-7 with 50-200M
   budgets become routine; the serious record assault runs on top of this.
