# Phase 1b implementation design: clean accounting + anonymize in reveal_core.cpp

## Clean accounting (PR #9's separation, solver form)
Replace micro-costs with a stall budget that RESETS on flips:
- Value becomes a lexicographic pair (q, s): q = flip credit exactly as
  today (int64, scale 64), s = zero-flip stall depth since the last
  flip (int16, cap SMAX = 64).
- Zero-flip actions (observe, forget, anonymize): q unchanged, s + 1,
  value = top if s + 1 > SMAX.
- Flip actions: q += cost - drop as today, s := 0.
- Lift ordering lexicographic (q, s); finite lattice, monotone, so
  liftLow/solveHigh/booleanScreen terminate unchanged in structure.
Soundness: any certified policy has bounded zero-flip chains between
flips (acyclic zero-flip subgraph along plays = PR #9's termination
rank), while flips are priced alone, so exactly break-even flip
policies are admissible (the 5/3-at-cap-5 class PR #9 exposed).
Strictly more permissive than micro-costs, strictly terminating.
Toggle: CLI arg `clean` appended to lazy/eager modes; old behavior
default for reproducibility.
Validation gate 1: clean lazy at (5,7,3) cap 5 must be FEASIBLE
(PR #9's retained 50-state policy is the witness) and (9,12,5) must
stay feasible at caps 3-5; the independent verifier must be extended
to check (q, s) transitions per row and replay both.

## Anonymize action (PR #8's semantics, compiled form)
PR #8: anonymize(i) = derive_forget(case, -i-1): keep token i, drop
one endpoint id (the token keeps position and the OTHER endpoint's
identity/edges; the dropped end becomes anonymous like a gap-side).
Port: in reveal_core's token (u,v) representation, anonymizing an end
replaces that endpoint id with the anonymous marker used by gap ends,
removing its edges; canonicalization must treat anonymous ends
uniformly (PR #8's collapse_pair/endpoint_capacity overrides are the
reference). Enumerate anonymize as a zero-flip action (stall-charged).
Validation gate 2: xval against PR #8's Python (worktree
scratchpad/pr8) on ALL cap-3 states: identical action sets, outcome
sets, and drops (the xval_reveal_core.py pattern, swapped to
anonymized_reveal_game with install()).

## The descent (the experiment)
Enriched clean lazy at caps 5, 6, 7 against (7,9,4), (12,16,7), and
3/2-adjacent rungs; 12M-state budgets, single process, 2GB byte
budget, watchdog. NO result counts until the extended independent
verifier replays it (standing referee warning). Gates: any sub-1.8
closes clean -> ping (phase 2); clean refutation through cap 7 ->
ping (publish road).

## Packed-value implementation spec (reveal_core.cpp, minimal diff)
Pack (q, s) into one int64: v = q*128 + s, s in [0,64]. Lexicographic
order = numeric order on v. Under `wt.clean` (new flag, CLI trailing
token "clean" on lazy mode only):
- ctor: creditCapPacked = credit*128 + 64; top = (credit+1)*128;
  sink/terminal values multiply by 128; initial low 0, high top as now.
- expand(): store edges as today (weight = drop - cost, SCALE units);
  flips have cost >= wt.scale; zero-flip actions have cost < wt.scale
  (micro or 0) - the cost field distinguishes them.
- transfer helper used in liftLow, solveHighPhase, frontierUnderLow,
  and the certificate walker:
    zero-flip: v_src_req = v_out + 1; infeasible if (v_out & 127) >= 64
    flip:      q_src = max(0, (v_out >> 7) - weight); v_src = q_src << 7
  (weight stays unscaled; only q components shift by 7 bits = *128)
- solveHighPhase liftLimit and all creditCap comparisons use the
  packed cap; booleanScreen unchanged.
- certificate emission divides q back out (v >> 7) and records s
  (v & 127); the Python verifier gains the same two-component check.
Validation gate 1 exact commands:
  ./reveal_core lazy 5 7 3 5 64 12000000 4096 ... clean  -> feasible
  ./reveal_core lazy 9 12 5 3 64 2000000 4096 ... clean  -> feasible
  then (7,9,4) cap 3 clean = first genuinely new datum (micro-refuted
  rungs are not clean-refuted, the PR #9 lesson).

## Record-claim checklist (any rung at or below 18/11)
Before ANY record-parity or record-beating claim: (1) three layers as
always, model check extended to n <= 9; (2) fresh rebuild of
reveal_core (no -march=native, plain -O2) must reproduce the verdict;
(3) GAME_PROOF.md gains the clean-accounting soundness section
(telescoping with real costs + stall-acyclicity termination witness)
before the claim is written anywhere; (4) the certificate SHA-pinned
in the results doc; (5) the claim states exactly: f(n) <= (A/c) n +
O(1) for ordinary (unburnt) pancake sorting, cyclic-case language,
with the O(1) explicit from the terminal rotation bound.

## Anonymize port plan (reveal_core.cpp)
Semantics from PR #8 (cyclic_cases.anonymize_endpoint + the verifier's
derive_flip anonymous-junction handling):
1. Representation: reserve ANON = MAX_NODE-1; ANON never appears in
   edges, never renumbered by canonicalize (fixed point of the orbit
   map), capacity bookkeeping skips it.
2. Action: for each block token with a named end: anonymize(token,
   side) = zero-flip single-outcome action (drop 0, stall-charged);
   successor = strip the id, discard its incident edges, canonicalize.
   Not for singletons, gaps, cycles, already-ANON ends.
3. THE HARD PART: flip enumeration at anonymous junctions - a flip
   whose junction touches an ANON end branches adversarially over the
   identities the end could have (fresh node, or any compatible named
   node = the coincidence outcomes). Port derive_flip's outcome
   enumeration exactly; this is where the state space earns its size.
4. xval gate: cap-3 exact agreement with PR #8's Python
   (anonymized_reveal_game.install() + their xval pattern) - action
   sets, outcome sets, drops, byte-identical canonical forms.
5. Then: enriched clean descent, zone rungs, caps 4-6, three lanes.
