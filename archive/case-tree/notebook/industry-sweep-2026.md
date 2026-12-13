# Industry sweep, August 2026: what to add to the record campaign

Purpose: a hard, current sweep of everything outside this repo that could
raise the probability of a certified f(n) <= cn + O(1) with c < 18/11,
priced against the campaign's existing assets (verified three-layer
pipeline, clean accounting, anonymize port in progress, 2,051 champion
seeds, Modal fleet, the caps 6-7 descent as the live experiment).
Sources checked 2026-08-18; links at the bottom of each section.

## 0. Headline

The 2009 record has NO visible active competition. The single biggest
external lever is not a faster solver and not a neural oracle: it is
certified-SAT technology (Heule school, now routine and cheap) used as a
second, proof-emitting engine on exactly the verdicts our campaign bets
weeks on. Everything else is seasoning. Stacked, the adds move a ~30%
baseline to ~40-45%. Nothing on Earth in 2026 moves it near 100%: the
dominant residual risk is mathematical (n-uniform compilation of the
sub-18/11 rate into a bounded-cap language), and only our own cap-6/7
experiment answers that.

## 1. Literature movement 2020-2026 (route: exploit, small)

Upper bound: NO movement. 18/11 (Chitturi, Fahle, Meng, Morales, Shields,
Sudborough, Voit 2009) stands. Chitturi's own group moved to prefix
TRANSPOSITIONS (improved bound, TCS 2021) and n-broom sorting (2024); the
2022 arXiv 2211.14678 is a variant problem. Sudborough inactive. Nobody
is visibly re-attacking the prefix-reversal upper bound.

Lower bound: Peczarski, "Note on pancake sorting", Information Processing
Letters 191 (Jan 2026), DOI 10.1016/j.ipl.2025.106597. Paywalled; NO
arXiv/OA copy exists (Unpaywall: closed, no repository version). From the
abstract and indexed fragments: a GENERALIZED framework for the lower
bound built on "guarded pancake blocks"; re-derives Gates-Papadimitriou
17/16 and Heydari-Sudborough 15/14 as guarded-block constructions (GP =
alternating guarded blocks of lengths 7 and 9); enumerates small guarded
blocks (none of length <= 6, exactly six of length 7). No new numeric
bound claimed in the visible abstract.

Why it matters to an UPPER-bound campaign: guarded blocks are the
published catalogue of adversary gadgets - permutation families where any
strategy is forced to waste flips. That is the same object as our
restart-rate notebook's anti-oriented domino ladder. Uses here:
(a) guarded-block families as cheap PRE-SOLVE stress tests: a candidate
rung whose policy class dies on a guarded-block seed dies in seconds,
before a multi-hour full-space solve; (b) a sanity map of where the true
constant can live - if Peczarski's obvious next paper (computer search
over longer guarded blocks) lifts the lower bound past 15/14, our target
rungs 8/5, 14/9, 3/2 all stay comfortably above it; (c) his hard families
belong in the concrete model-check corpus for any record-parity claim.

Burnt line (adjacent, not ours): Jager + Oijid, arXiv 2601.09447 (Jan
2026): exact T(n) = floor((3n+3)/2) for the -I_n burnt stack, n odd
(construction + machine verification for n = 24, 26). Signals the only
group doing exact-flip craft right now (Umea/Lyon); their discipline is
the same as our three-layer rule, nothing to import beyond confidence
that the niche is alive. Pancake-graph structure work (Konstantinova et
al. on generating sets/girth, arXiv 2511.16959; Blanco-Buehrle spectra,
arXiv 2506.08345) does not transfer to bounds.

Sources: sciencedirect.com/science/article/abs/pii/S0020019025000419,
arxiv.org/abs/2601.09447, arxiv.org/abs/2511.16959,
arxiv.org/abs/2506.08345, iuuk.mff.cuni.cz/~cibulka/pancakes/ (frozen
2013), dblp journals/ipl/Peczarski26.

## 2. Massive certified SAT (route: ADD, the big one)

2026 state of the art, calibrated: Schur five (2017) 2-petabyte certified
proof; Boolean Pythagorean triples 35,000 CPU-hours, 200 TB DRAT, 2 days
on 800 cores; Ramsey R(3,8)=28 CERTIFIED in 6.2 CPU-hours (8 h wall) and
R(3,9)=36 in ~26 h wall with 289 GiB verified certificates (arXiv
2502.06055, Feb 2025). Cube-and-conquer is a commodity pattern and is
EXACTLY our Modal fan-out shape. SAT-modulo-symmetries (SMS,
Kirchweger-Szeider line) handles canonical-form-only search with lazy
propagators, now including FORMALLY VERIFIED generation via Lean
(Kirchweger-Manrique-Szeider 2026) and smart cubing (CP 2026). LRAT
certificates now import into Lean4 by reflection (LRAT-Catcher, arXiv
2607.00815). And the finite-to-infinite pattern we need was just
demonstrated end to end: Kirchweger-Peitl-Subercaseaux-Szeider (arXiv
2511.08386, Nov 2025) recast part of Dvorak's asymptotic argument on
Norin's antipodal-coloring conjecture as SAT and extracted an improved
0.3125n + O(1) theorem. Asymptotic constants via SAT case analysis is a
published, working recipe.

Fit to this campaign: our live question "does a cap-K bounded-credit
certificate exist for rung A/c" is finite and PLAIN-SAT encodable: the
certificate is a positional progress measure (per-state bounded credit +
one action choice; exists-action/forall-outcome compiles to clauses
because outcomes are finite). Consequences:
- A model = a certificate our existing independent verifier already
  checks. An UNSAT + DRAT/LRAT = a CHECKABLE PROOF of refutation. Today
  our infeasibility verdicts are replayed computations, not proof
  objects - and the campaign's own history prices that gap: the
  micro-cost artifact hid 7/4 and 5/3 behind false refutations for a
  month. A second engine that certifies "no" verdicts is insurance at
  the exact failure mode that has actually bitten us.
- Economics: per-rung at cap 5 our specialized solver is ~90 s and
  pennies; a SAT encoding of the same instance will not beat that. The
  SAT case wins at the MARGINS: certified refutations, incremental
  assumptions across the rung ladder, cube-and-conquer sharding at cap
  6-7 where single-process memory (2 GB byte budget) is our wall, and
  record-grade credibility of the final artifact (a DRAT-certified case
  analysis would exceed the 2009 paper's evidentiary standard; Lean
  import via LRAT-Catcher is available for the paper stage).
- The risk is the encoding: explicit state enumeration then SAT is
  pointless (the game solver already owns that regime); the win needs
  the SMS trick - a lazy propagator (IPASIR-UP) that generates canonical
  reveal-states on demand. That is 1-2 weeks of our engineering, real
  research risk, done AFTER the anonymize xval gate, not instead of it.

Cost: 1-2 weeks; < $200 Modal for R(3,9)-scale runs; kissat + drat-trim
are free. Uplift: +6 absolute points (mechanism: weeks not lost to false
refutations at caps 6-7, plus an independent engine agreeing at the
record rung).

Sources: arxiv.org/abs/2502.06055, arxiv.org/abs/2511.08386,
cs.utexas.edu/~marijn/ (Schur five, Pythagorean triples),
dl.acm.org/doi/10.1145/3670405 (SMS), Springer 978-3-032-32589-1_8
(SMS+Lean 2026), arxiv.org/abs/2607.00815 (LRAT-Catcher),
arxiv.org/abs/2501.17201 (smart cubing).

## 3. Mean-payoff / energy game solvers (route: adopt narrowly)

What is new: "Fast value iteration" (Cadilhac-Casares-Ohlmann, TACAS
2025, arXiv 2110.07346v3): a potential-reduction (GKK 1988) framework
unifying Schewe's optimal strategy improvement and quasi-dominions, with
symmetric variants "highly efficient in practice" (termination unproven)
and competitive with top parity solvers. Ohlmann (arXiv 2603.07555, Mar
2026): a new deterministic SYMMETRIC RECURSIVE mean-payoff algorithm -
theory paper (correctness + pseudocode + candidate subexponential), no
benchmark section; best proven pseudo-poly bound is still Brim's
O(nmW log W); no deterministic subexponential algorithm is known. Oink
(2018) remains the practical reference implementation. Symbolic/BDD
energy mu-calculus (2020) exists but expects regular structure; our
canonicalized token graphs are irregular, BDDs are a poor fit.

Honest fit: generic solvers need the explicit arena, so they inherit our
REAL bottleneck - state generation and memory - while dropping our
packed (credit, stall) specialization. Per REVEAL_GAME_RESULTS.md the
cap-5 full space splits ~50 s generation / ~40 s solve: the solve phase
is not yet dominant, and no shelf solver touches generation. The one
transferable idea with teeth: GKK-style potential acceleration of the
lifting schedule + champion-certificate warm starts (warm-starting from
any sound lower assignment is exactly what the potential-reduction
literature licenses; seeding is already in our plan). Swap-in of Oink or
a 2026 solver: NOT recommended. Expected uplift from lift acceleration
if cap-6 profiling shows solve dominance: +2 points, 2-4 days, $0.

Sources: arxiv.org/abs/2110.07346, arxiv.org/abs/2603.07555,
arxiv.org/abs/1801.03859 (Oink), arxiv.org/abs/2005.00641 (energy
mu-calculus).

## 4. Neural / LLM-guided search (route: ADD, conditional)

What actually landed proofs by 2026: AlphaEvolve improved 14 matmul
benchmarks, five Ramsey lower bounds, kissing number in D11, and - the
relevant part - the Google TCS collaboration produced finite GADGETS
lifted by humans into theorems (MAX-4-CUT inapproximability 0.9883 ->
0.987 via a 19-variable gadget; Ramanujan-graph constructions to 163
nodes; a 10,000x branch-and-bound speedup found by the system for its
own verification). The stated pattern: "AI discovers a structure within
the proof, not the proof itself"; verified computation does the lifting.
The recipe is commodity now - reinforced LLM evolutionary search
reproduced it on Zarankiewicz numbers outside DeepMind (arXiv
2605.01120, May 2026). AlphaProof (Nature, Nov 2025) is IMO-silver at
FORMAL proofs but combinatorics remains its weak axis; it is not a
prover for a 10^7-state case analysis and does not apply here.

Fit: our pipeline IS the AlphaEvolve architecture with the evolution
loop missing - a sound evaluator (three-layer verifier) that makes wrong
proposals harmless, and discrete structures to discover: seed policies /
macro libraries for caps 6-7 warm starts, token-language variants (which
observe/anonymize actions to enable), cube orderings. Where it pays: the
regime where cap-6 is FEASIBLE but our champion seeds cannot find the
witness within budget - the one failure mode raw compute does not fix.
Build the inner loop on Modal (mutate seed/macro sets, score = verified
rung closure at cheap caps, promote). 3-5 days + $100-500 API. Uplift:
+5 points, conditional on a cap-6 stall (it is the unblocker for
"feasible but unfound"). Run it only after the anonymize baseline
exists, per the one-mechanism-per-phase rule.

Sources: deepmind.google/blog/alphaevolve..., research.google/blog/
ai-as-a-research-partner..., arxiv.org/abs/2605.01120,
nature.com/articles/s41586-025-09833-y.

## 5. Who we are racing (route: monitor, quarterly)

Nobody, on the upper bound. Peczarski (Warsaw) owns the lower-bound
line and his guarded-block enumeration points DOWN the gap, not at our
record. Jager-Oijid own burnt exact values. Konstantinova's and
Blanco-Buehrle's groups do pancake-graph structure. Chitturi's group
does other metrics. Risk of being scooped on c < 18/11 in the next 6-12
months: LOW (~5%). Consequence: speed matters less than soundness;
weight the SAT-certification add above any raw-speed add.

## 6. Stack-ranked adds to the current plan

Current plan baseline (anonymize + clean accounting + champion seeding +
caps 6-7 + Modal fan-out): P(certified c < 18/11 in ~3 months) ~ 30%.
Basis: the pipeline is real (1.8 -> 7/4 -> 5/3 fell in one evening once
accounting was clean) but the record regime needs the anonymized
language at caps 5-7 where the state space multiplies ~10x per cap and
the binding unknown - does cap-4-class positional information compile
n-UNIFORMLY into bounded credits - is exactly the kind of question that
has killed two mechanisms on contact (cocked refit, C-term).

1. SAT refutation-certification lane (sec 2). +6 pts, 1-2 wks, <$200.
   Encode cap-K rung certificate existence; run on every rung the game
   solver REFUTES at caps 6-7 and on the final record rung as the
   second engine. The one add aimed at our historically demonstrated
   failure mode.
2. Guarded-block adversary seeds (sec 1). +2 pts, 1-2 days, ~$35
   (buy the IPL paper; no OA copy exists). Cheap pre-solve rung
   filters + hard families for the model-check corpus.
3. AlphaEvolve-style inner loop for seeds/macros (sec 4). +5 pts
   CONDITIONAL on cap-6 stalling with feasibility open; 3-5 days,
   $100-500. Do not start before the anonymize baseline.
4. GKK/potential lift acceleration (sec 3). +2 pts, 2-4 days, $0.
   Only if cap-6 profiling shows solve-phase dominance over generation.
5. Skips, deliberate: generic solver swap-ins (Oink/BDD - wrong
   bottleneck), AlphaProof/Lean formalization now (LRAT-Catcher makes
   it a paper-stage option, not a campaign lever), lower-bound work
   (different campaign).

Stacked honestly (sub-additive, the adds insure overlapping risks):
~30% -> ~42%. The residual majority risk is the mathematics: the wall
transfers to every certificate language, feasibility does not, and no
2026 tool - SAT, solver, or neural - removes that. What moves the
number hardest is our own next datum: a clean 18/11-parity certificate
at cap 5-6 jumps the stack to ~60%+; a clean refutation through cap 7
drops the language line to ~5% and routes to Phase 4, where sections 2
and 5 still pay (a DRAT-certified barrier + no competition = the
definitive account).
