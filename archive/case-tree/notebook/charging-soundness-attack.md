# Referee attack: the cocked-pair charging scheme

Role: hostile referee. Target: the Phase 1 mechanism in PLAN.md (commit
7b2e3bd, "the cocked-pair potential term replaces information transport").
Everything below is measured, not argued from taste; all checks are
single-process Python, seconds, PYTHONHASHSEED=0, code in the appendix.

**Verdict up front.** The scheme has one arithmetically sound piece (the
telescoping identity, attack 3) and four holes, one of them fatal:

1. The conservation claim ("mid-chain flips fire one cocked pair and cock
   the next") is false. Fires uncock. Measured re-cock rate of a firing:
   23 to 39 percent, exhaustively, and 0 of 3 on the scheme's own flagship
   trace. The count is kept alive by windfall cocks manufactured as side
   effects of full-information cut choices, which is precisely what an
   anonymous certificate cannot buy.
2. Collateral damage is not an edge case: 14 to 20 percent of ALL legal
   never-break flips destroy a cocked pair without firing it, and 17
   percent of states force such a flip in every play to the goal. There
   exist fully stuck states (308 at n=7) where every legal flip is dead,
   so the per-flip potential form `1 <= r*m + p*dC` certifies nothing at
   any (r, p).
3. No double-counting: the exact telescoping identity closes. This attack
   fails and is recorded honestly.
4. Fatal: in the repo's own certificate calculus the abstract C-term is
   VACUOUS (bounded credits already quantify over every bounded abstract
   potential, including p*C; three-line proof below), so the existing
   cap-4 saturation refutations of 7/4, 12/7, 13/8, 5/3, 18/11 carry over
   to the C-enriched game. The only non-vacuous reading charges concrete
   cocked-ness, and that is unsound under anonymity (hidden voids violate
   the strong-matching exactness clause) unless cocked-ness is observed,
   which is a language enrichment, i.e. exactly the information-transport
   mechanism PLAN.md claims to have replaced.
5. On the published tree the C-feature is inert where it matters: 557 of
   558 tight-leaf final states carry zero certifiable cocked pairs. Step
   1a's LP refit is therefore predicted infeasible below 18/11 with a
   near-zero C-column on the binding constraints, and "Feasible = the
   record, immediately" would be unearned even if it came back feasible,
   because feature soundness is exactly what the refit does not test.

## 0. The claim, pinned down

PLAN.md: "C = cocked pairs (adjacent objects whose outer ends are
value-adjacent: one flip from merging). Mid-chain flips conserve C and pay
at 1 flip/merge through the merge drop alone; chain starts cost extra; C
telescopes... The record question reduces to the worst-case RESTART rate
(adversarial uncocking), measured rare at n=9."

Formalization used throughout (the only one that makes the trace's fires
legal): stack top first; objects are maximal cyclic runs; a pair (U, L) of
stack-adjacent objects, U above L, is **cocked** iff topval(U) is
target-adjacent to topval(L). **Firing** the top pair = flip cut |O1|,
reversing O1 onto O2. Facts derived before measuring, each checked by the
enumerations:

- **F1.** A prefix reversal changes exactly one stack junction, so a flip
  creates at most one adjacency, and the new adjacency always involves the
  OLD TOP element. Corollary: only the pair at the stack top is one flip
  from merging. Every buried "cocked pair" is at least two flips from
  merging, and can be unfireable outright (the ([3,4],2) pair in the
  swing-13 trace can never merge 3 onto 2 in one flip from any of its
  states; the 2-3 adjacency finally appears only as the free cyclic wrap).
  So the definition's justification "one flip from merging" is false for
  every non-top pair, which is exactly the pairs the parking story needs.
- **F2.** The upper object of a cocked pair is a block of length >= 2
  (a singleton upper would make the junction itself an adjacency,
  contradicting object maximality).
- **F3.** An adjacent fire has dC in {-1, 0}: it destroys the fired pair
  and can create at most the new top pair. "Conservation" of a fire is
  therefore exactly the re-cock event, nothing else.
- **F4.** Two cocked pairs cannot share an endpoint value (the upper
  block's top end has a unique free target-neighbor), used in attack 3.

## 1. Conservation is false; the count lives on windfalls

### 1a. Exhaustive local enumeration after a firing

For every permutation whose top pair is cocked, fire it and ask whether the
new top pair is cocked (by F3 this is the full conservation question for a
fire):

| n | states with fireable top cock | fire re-cocks | rate |
|---|---|---|---|
| 7 | 462 of 5040 (9.2%) | 182 | 39.4% |
| 8 | 2448 of 40320 (6.1%) | 736 | 30.1% |
| 9 | 15714 of 362880 (4.3%) | 3582 | 22.8% |

The mechanism's central sentence fails 60 to 77 percent of the time, with
the failure rate rising in n (the re-cock needs one specific value, the
free neighbor of the merged block's new top end, to sit exactly at the next
near-end; unconditioned that is O(1/n), and the adversary makes it 0).

### 1b. The flagship trace refutes its own reading

Instrumenting data/swing13_trace.txt flip by flip (start
(1,7,8,9,5,3,6,4,2), n=9, 7 flips, 6 merges):

| cut | kind | merge | C before -> after | created | destroyed unfired |
|---|---|---|---|---|---|
| 4 | positioning | 0 | 0 -> 1 | (1,9) | |
| 3 | adjacent fire | 1 | 1 -> 0 | | |
| 6 | distance fire | 1 | 0 -> 0 | | |
| 7 | distance fire | 1 | 0 -> 2 | (2,3), (5,6) | |
| 5 | adjacent fire | 1 | 2 -> 1 | | |
| 8 | distance fire | 1 | 1 -> 1 | (4,5) | (2,3) |
| 2 | adjacent fire | 1 | 1 -> 0 | | |

Every one of the three adjacent fires has dC = -1: no fire ever cocks the
next pair. Three of the six merges are distance fires that no cocked pair
describes at all (the pair being merged was not stack-adjacent). All the
cock supply comes from one flip, cut 7, a merge whose reversal deposits two
cocks as side effects, plus the single positioning flip. And cut 8 destroys
a banked cock unfired while manufacturing a different one. The trace is not
a chain that conserves C; it is a full-information play whose cut choices
keep repurchasing C out of merge flips.

### 1c. Exhaustive optimal play says the same

Optimal never-break plays (backward BFS to the single-run goal, exhaustive,
deterministic tie-break) over all starts:

| | n=7 (all 5040) | n=8 (all 40320) | n=9 (540 worst starts) |
|---|---|---|---|
| flips / merges | 1.0660 | 1.0621 | 1.1250 |
| merges consuming a counted cock | 39.0% | 34.5% | 20.8% |
| merges never cocked (distance fires) | 61.0% | 65.5% | 79.2% |
| adjacent fires that re-cock | 24.4% | 26.3% | 26.0% |
| cocks created by positioning flips | 140 of 10542 (1.3%) | 1488 of 97616 (1.5%) | 0 of 1422 (0%) |
| cocks created as merge-flip windfalls | 96.1% | 96.6% | 100% |
| non-merge flips creating no cock | 90.5% | 89.1% | 100% |
| max C ever held | 2 | 2 | 2 |

Three readings, all bad for the scheme:

- The offline rate (1.06 to 1.12, even sharper than swing 12's numbers) is
  real, but it is NOT carried by cocked pairs: at n=9 four merges in five
  are never cocked, and not a single cock at the worst starts was created
  by a dedicated positioning flip. "Only chain starts cost an extra
  positioning flip" inverts the truth: optimal play almost never buys cocks
  with positioning flips; it gets them as windfalls of merge-flip cut
  selection, and its non-merge flips are transport moves C cannot see.
- Max C = 2 along every optimal play (and C <= 3 statically, 144 states in
  362880). The "parking chain" in C-units has depth 2, a near-boolean, not
  a stock that can amortize anything per-n.
- The per-flip window arithmetic: a positioning flip needs p >= 1, a
  non-re-cocking fire needs r >= 1 + p >= 2. With re-cock rates of 23 to
  39 percent, any per-flip C-potential is pinned at r >= 2, the exact wall
  where every previous local scheme died, before anonymity is even
  switched on.

## 2. Collateral damage: voiding is structural, not exceptional

The firing flip and every transport flip reverse their whole prefix.
Consequences, measured:

- **Static:** 19.7% (n=7), 16.1% (n=8), 13.7% (n=9) of ALL legal
  never-break flips destroy at least one cocked pair without firing it.
  Mass uncocks exist: stack (1,2,3,7,5,4,6), cut 6, destroys (1,7) and
  (5,6) in one non-merging flip (dC = -2, m = 0).
- **Along optimal play:** cocks destroyed unfired equal 46% (n=7), 43%
  (n=8), 37% (n=9 worst) of all cocks created. Roughly half of them by
  engulfing (the pair inside the prefix, orientation toggled), half by
  cut-at-junction (material inserted between U and L). The engulf case is
  the swing-2 involution: reversing a parked pair flips its orientation,
  so cocked-ness toggles with the parity of transports over it. A bounded,
  monotone certificate must book each void when it happens; it cannot see
  the future re-toggle.
- **"Keep parked material below the working zone" is unmaintainable.** The
  merged block accumulates at the top (F1: fires leave it there). Parked
  cocks form a LIFO stack under it: the block can cheaply consume only the
  topmost parked object, and every deeper merge engulfs the shallower
  parked pairs and toggles them. The endgame is forced: final assembly
  must bring the block down through everything parked. The flagship trace
  shows it in miniature: cut 8 moves the big block down through the parked
  ([3,4],2) cock and destroys it unfired; the play survives because the
  lost adjacency happens to be the one free wrap, an O(1) coincidence, not
  a mechanism.
- **Dead flips are forced.** Call a flip dead if m = 0 and dC <= 0: the
  per-flip inequality 1 <= r*m + p*dC fails on it for every r, p >= 0.
  Backward reachability through non-dead flips only: 17.8% of n=7 states
  and 16.7% of n=8 states cannot reach the goal without a dead flip, and
  308 (n=7) / 1504 (n=8) states are fully stuck, every legal flip dead.
  Example, n=7: (1,2,3,4,6,7,5). It even HOLDS a cock ([6,7] over [5]),
  but the cock is buried; every flip either transports without cocking or
  exchanges the buried cock for another (engulf toggle), net zero. So the
  literal "potential term p*C" cannot certify ANY finite ratio, not
  merely miss 18/11: it has no legal move at one state in six. The scheme
  must retreat to macro/leaf amortization with bounded credits, where
  attack 4 applies.

## 3. Double-counting: the one attack that fails

Can one physical adjacency be charged twice, once as a cocked credit and
once as a merge drop? Write the ledger exactly. Per flip f, cost 1, merges
m_f in {0,1} (F1), and dC_f. Define the deficit d_f = 1 - m_f - dC_f.
Summing over any play:

    F  =  M  +  (C_end - C_start)  +  SUM_f d_f

(Checked on the trace: 7 = 6 + 0 + 1; the +1 is three non-re-cocking fires
minus cut 7's windfall pair.) In the potential form Phi = r*D - p*C the
credit and the drop are payments for DIFFERENT flips (the positioning flip
and the firing flip), the fired pair's +p and -p cancel inside the
telescope, and F4 rules out two cocks sharing an endpoint value, so no
adjacency can sit under two simultaneous credits. Accidental start cocks
enter with a favorable sign (F <= r*M - p*C_start + p*C_end). One O(1)
leak: a cock whose adjacency finalizes as the spanning wrap is destroyed
unfired and its p is never recovered by a merge drop; one wrap per sort,
harmless. Verdict: arithmetically consistent, not the hole. What IS
misleading is the prose form "chains pay 1 flip per merge through the
merge drop alone": the identity shows the deficit term SUM d_f is exactly
the count of non-re-cocking fires minus windfalls, i.e. the conservation
failure of attack 1 is where the money moves; the prose hides it.

## 4. The fatal hole: vacuous as weights, unsound as concrete accounting

The repo's certificate form (GAME_PROOF.md) is: per outcome,
weight + q[source] - q[target] >= 0, integer credits q >= 0, sinks
bottomed. Two possible homes for the C-term:

**(a) C as a function of the abstract state (declared cocks over tracked
tokens).** Then the C-term adds NOTHING. Lemma: if a certificate exists
for weights augmented by p * (C(target) - C(source)) on every edge, then a
plain certificate exists at the same (A, B, c), same cap. Proof: let Cmax
= max declared C over the state set (<= tokens - 1 <= cap - 1) and set
q'[s] = q[s] + p * (Cmax - C(s)). Then q' >= 0, bounded, sinks still
bottomed, and weight + q'[src] - q'[tgt] equals the augmented inequality,
term for term. QED. The same substitution works for ANY bounded abstract
feature, any sign. The energy-game solver's progress measures already
range over exactly this space: bounded credits ARE arbitrary bounded
abstract potentials. Consequences:

- The recorded cap-4 FULL-SPACE saturation refutations (7/4, 12/7, 13/8,
  5/3 at both weight vectors, 18/11 at the published weights, over all
  543,641 states) refute the C-enriched game at cap 4 too. Step 1b at cap
  4 is a foregone conclusion; it cannot revive any refuted rung. Caveat
  kept honest: where a refutation was run under a finite credit bound
  (the cap-5 runs), the transformation costs p*Cmax of headroom, so those
  refutations carry over only up to that headroom; the cap-4 saturations
  as recorded ("definitive at this cap") close fully.
- Any sub-1.8 rung the C-weighted solver DOES close at caps 5-6 would
  equally have been closable without the C-term; at best C is a search
  heuristic (a warm-start ordering), not new certificate power. The gate
  "C-term refuted through cap 6 -> KILL" is therefore miscalibrated in
  both directions: a kill says nothing the plain game didn't already say,
  and a pass wasn't the C-term's doing.

**(b) C as concrete cocked-ness (charging the real stack).** This is the
only reading with new content, and it is unsound in the game's own terms.
Strong matching guarantees "the concrete potential cannot secretly rise"
for the run-count potential. The cocked count has no such guarantee: C is
not even a function of the abstract state. Witness, n=8: the stacks
(1,2,3,4,8,6,5,7) and (1,2,3,4,8,5,6,7) both match "tracked top block,
everything below anonymous" and have C = 2 and C = 1. A flip through the
anonymous region can destroy hidden cocks (the same witness: cut 7 on the
first stack destroys (1,8) and (6,7), no merge), so the concrete
Phi = A*s + B*b - p*C rises by 2p while every declared drop says 0: the
lower-bound direction of the soundness lemma is violated in a matching
reality. The three-layer discipline would catch this at layer 3 IF the
concrete replay recomputes concrete C; nothing in PLAN.md's step 1b says
it will, and a solver + abstract verifier pass with an un-extended layer 3
would emit a false record claim. To restore soundness you must forbid
undeclared cocks the way strong matching forbids extending boundaries:
observe cocked-ness at every boundary of every outcome. That multiplies
the outcome branching (the cap-4 anonymized space is already 3M+ states,
swing 13) and, decisively, it converts the C-term into OBSERVATIONS, i.e.
tracked information: two tokens plus a declared edge per parked cock, held
across leaf boundaries. That is the enriched-language program, renamed.
PLAN.md's framing "the mechanism is a third potential term, NOT
information transport" is exactly wrong: as a potential term it is vacuous
(a); as anything more it is information transport (b), with the token
budget swing 11 priced (two carried units per boundary, floor 15/11) and
the cap arithmetic swing 13 measured. Caps 4-6 minus the three-token
working zone leave room for at most ONE parked cock; the offline rate's
parking depth is 2-3.

**The published-tree census (step 1a, pre-computed).** Parsing all 2,296
leaves of data/published_18_11_certificate.txt.gz (558 tight, matching the
audit): certifiable cocks (adjacent tokens, named consecutive-letter top
ends, block upper) in TIGHT-leaf final states: 557 of 558 have ZERO (one
has one). Initial states: 549 of 558 zero. Even the unsound gap-blind
optimistic count is zero for 85% of tight finals. Mid-macro, only 30 of
558 tight leaves ever hold even one certifiable cock. So on the binding
P1/P2 self-loops the C-feature's boundary-to-boundary delta is 0: the
C-column vanishes on exactly the constraints that pin 11a >= 18c, and the
step-1a refit LP must reproduce 18/11. Prediction registered now: step 1a
returns infeasible-below-18/11 with an inert C-column, NOT the
"cocked-ness invariants" failure pattern PLAN.md expects. And had it come
back feasible, "Feasible = the record, immediately" would still be false:
the refit tests arithmetic over declared states, not the soundness of the
feature's concrete accounting, which is the actual gap (see (b), and
compare swing 11's own caveat discipline, dropped in PLAN.md's Phase 1).

## 5. Boundary with the six falsified banking schemes

The graveyard, for the record: (i) swing 2, two-frame conjugation credit,
killed by the orientation involution; (ii) swing 4, Cibulka re-weighting,
killed by optimality of the original weights; (iii) swing 5 v1, steering
bank without obligations, invalid (the satisfier formed pairs forever);
(iv) swing 5 final, scalar G-stock with iteration-4 family obligations,
infeasible below 2.0 (the binding wrong-end ABSORPTION has no chain analog
to bank, the adversary routes every absorption through the 3-flip
variant); (v) swing 6, same LP with corrected measured menus, still 2.0,
two independently built obligation models agreeing; (vi) swing 11,
compound-restricted banking over the audited tree, reproduces the 18/11
pin at k=0, its 15/11 figure explicitly a necessary condition contingent
on carrying units across anonymous boundaries.

What genuinely distinguishes cocked pairs from the G-stock: the GRANT
moment. G granted credit at steering/formation time and hoped to spend at
merge; it died because the adversary controlled the path between grant and
spend. A cocked pair is granted only AFTER the expensive positioning is
done, and a granted TOP cock really is spendable in one flip. That is a
real design improvement and it closes swing 5's specific spend-routing
hole. But it only relocates the adversarial surface, in two pieces:

- **Grant starvation.** Under anonymity the +1 outcome of a positioning
  flip is not forced: whether the flip cocks depends on the value below,
  which is a reveal the adversary answers. Guaranteed grants need the
  partner tracked with a declared edge, the two-token price. Untracked,
  the grant branch is adversarial and the measured unconditioned re-cock /
  cock rates (sections 1a, 1c) are the generous ceiling.
- **Hold taxation.** Between grant and spend, every transport over the
  parked pair toggles or destroys it (measured: 37 to 46 percent of
  granted cocks die unfired even under full-information optimal play, and
  one legal flip in six or seven voids some cock). The family-obligation
  form of the argument survives transposition: where the G-adversary
  routed the SPEND into the creditless variant, the C-adversary routes
  the REVEALS so grants misfire and routes the required transports so
  holds toggle odd. Nothing in the scheme prevents it; the stuck states
  of section 2 are its static shadow.

One boundary fact cuts the other way and must be conceded: tracked-token
play provably beats the 2.0 wall (the 1.8 certificates at caps 3-5), so
"every local credit scheme dies at 2.0" does NOT apply to the reveal game
as such. But by the vacuity lemma the C-term adds no power to that game;
what beats 2.0 is the tokens, and the question "does C push tokens below
1.8" is answered by (a): whatever caps 5-7 can do, they can do without C.
The scalar G-stock died at 2.0 because it was blind structure; C avoids
blindness only by being made of tokens, at which point it is the token
budget, already priced, already the campaign's known frontier.

## 6. What a non-vacuous Phase 1 would look like

- Run step 1a only as the registered-prediction check (cheap, and my
  census can be cross-validated by it): expected inert C-column,
  infeasible below 18/11. Its informative content is the 557/558 zero
  row, which is already computed above.
- Drop step 1b's "add C to the weights" at cap 4 entirely (vacuous by the
  lemma against the recorded saturations). If a weights-level experiment
  is wanted at caps 5-6, run the PLAIN game at the same budgets; any
  difference attributable to the C-term is, by the lemma, a solver
  artifact worth knowing about as engineering, not mechanism validation.
- The experiment that actually tests the reframe is the one the pre-pivot
  PLAN already named: PR 8's anonymize action plus PR 9's clean accounting
  merged into the compiled core, descent at caps 5-7. If cocked-ness is
  to be first-class, add it as an OBSERVATION (declared edge between the
  block's far end and the next near-end) and extend layer-3 concrete
  replay to recompute concrete C per flip; budget for the outcome-space
  multiplication, and expect the cap arithmetic (two tokens per parked
  cock, depth 2-3 needed) to be the binding constraint, exactly as swing
  13 left it.

## Reproduction

All checks: single process, seconds. `PYTHONHASHSEED=0 python3 <script>`.
Scripts inlined below; they need only the standard library.

- `attack_checks.py`: static fire enumeration (n=7,8,9), C distribution,
  collateral census over all legal flips, exhaustive optimal never-break
  plays with per-flip instrumentation (n=7,8 all starts; n=9 the 540
  diameter starts), per-flip LP feasibility scan.
- `cert_cock_census.py data/published_18_11_certificate.txt.gz`: parses
  all 2,296 macro trajectories, counts certifiable and optimistic cocks
  in initial, final, and mid-macro states, tight subset separately.
- `dead_flip_check.py`: backward reachability through non-dead flips;
  stuck-state census.
- Trace ledger: the ten-line driver in appendix A.4 replays
  data/swing13_trace.txt and prints the table of section 1b.

### A.1 attack_checks.py

```python
"""Hostile-referee checks for the cocked-pair charging scheme.

Model: cyclic pancake (values on C_n), never-break play (cuts only at
object boundaries, full-stack flip allowed), goal = single cyclic run.
Objects = maximal cyclic runs. Cocked pair (U,L) = adjacent objects,
topval(U) target-adjacent to topval(L).  Fire of the TOP pair = flip
cut=|O1| (reverses O1 onto O2, merging topval(O1)-topval(O2)).

Run: PYTHONHASHSEED=0 python3 attack_checks.py
"""
import sys, time
from collections import deque, Counter
from itertools import permutations

def adj(a, b, n):
    d = (a - b) % n
    return d == 1 or d == n - 1

def objects(s, n):
    obs = []; st = 0
    for i in range(len(s) - 1):
        if not adj(s[i], s[i + 1], n):
            obs.append((st, i)); st = i + 1
    obs.append((st, len(s) - 1))
    return obs

def cocks(s, n):
    """frozenset value-pairs of cocked adjacent object pairs."""
    obs = objects(s, n)
    out = set()
    for i in range(len(obs) - 1):
        tU = s[obs[i][0]]; tL = s[obs[i + 1][0]]
        if adj(tU, tL, n):
            out.add(frozenset((tU, tL)))
    return out

def cock_positions(s, n):
    obs = objects(s, n)
    out = {}
    for i in range(len(obs) - 1):
        tU = s[obs[i][0]]; tL = s[obs[i + 1][0]]
        if adj(tU, tL, n):
            out[frozenset((tU, tL))] = (obs[i], obs[i + 1])
    return out

def flip(s, k):
    return s[:k][::-1] + s[k:]

def valid(s, k, n):
    return k == n or not adj(s[k - 1], s[k], n)

def bfs(n):
    goals = set()
    for a in range(1, n + 1):
        for d in (1, -1):
            goals.add(tuple(((a - 1 + d * i) % n) + 1 for i in range(n)))
    dist = {}
    dq = deque()
    for g in goals:
        dist[g] = 0; dq.append(g)
    while dq:
        t = dq.popleft(); dt = dist[t]
        for k in range(2, n + 1):
            s = flip(t, k)
            if s in dist: continue
            if valid(s, k, n):
                dist[s] = dt + 1; dq.append(s)
    return dist

def play_stats(n, dist, starts, label):
    F = M = 0
    dC_by_m = {0: Counter(), 1: Counter()}
    adjacent_fires = 0; adjacent_fires_recock = 0
    distance_fires = 0; distance_fires_with_new_cocks = 0
    cocked_merges = 0; uncocked_merges = 0
    destroyed_unfired = 0; destroyed_unfired_engulfed = 0; destroyed_unfired_junction = 0
    created_total = 0; created_by_positioning = 0; created_by_merge_windfall = 0
    positioning_dead = 0      # m=0 and dC<=0  (kills per-flip form outright)
    maxC = 0
    per_start_ratio = []
    recs = set()
    ever_cocked_pairs = 0; fired_pairs = 0
    for s0 in starts:
        s = s0
        f0 = dist[s]; m0 = 0
        born = set(); died_fired = set()
        while dist[s] > 0:
            ch = None
            for k in range(2, n + 1):
                if not valid(s, k, n): continue
                t = flip(s, k)
                if dist.get(t, 10 ** 9) == dist[s] - 1:
                    ch = (k, t); break   # smallest k deterministic
            k, t = ch
            m = 1 if (k < n and adj(s[0], s[k], n)) else 0
            cb = cock_positions(s, n); ca = cocks(t, n)
            cbs = set(cb)
            created = ca - cbs; destroyed = cbs - ca
            dC = len(ca) - len(cbs)
            F += 1; M += m; m0 += m
            maxC = max(maxC, len(cbs), len(ca))
            dC_by_m[m][dC] += 1
            recs.add((m, dC))
            born |= created
            if m == 0:
                if dC >= 1: created_by_positioning += len(created)
                else: positioning_dead += 1
            fired = frozenset((s[0], s[k])) if m else None
            e1 = objects(s, n)[0][1]
            if m:
                if k == e1 + 1:
                    adjacent_fires += 1
                    obs2 = objects(t, n)
                    if len(obs2) >= 2 and adj(t[0], t[obs2[1][0]], n):
                        adjacent_fires_recock += 1
                else:
                    distance_fires += 1
                    if created: distance_fires_with_new_cocks += 1
                if fired in cbs:
                    cocked_merges += 1; died_fired.add(fired)
                else:
                    uncocked_merges += 1
                if created: created_by_merge_windfall += len(created)
            for d in destroyed:
                if d == fired: continue
                destroyed_unfired += 1
                (u0, u1), (l0, l1) = cb[d]
                if l1 <= k - 1: destroyed_unfired_engulfed += 1
                elif u1 <= k - 1 <= l0: destroyed_unfired_junction += 1
            created_total += len(created)
            s = t
        ever_cocked_pairs += len(born)
        fired_pairs += len(died_fired & born)
        if m0: per_start_ratio.append((f0 / m0, s0))
    per_start_ratio.sort(reverse=True)
    print(f"--- optimal never-break plays, {label} ---")
    print(f"plays: {len(starts)}  flips {F}  merges {M}  rate {F/M:.4f}  "
          f"positioning/merge {(F-M)/M:.4f}")
    print(f"worst single-start rate: {per_start_ratio[0][0]:.4f} at {per_start_ratio[0][1]}")
    print(f"dC histogram on MERGE flips: {dict(sorted(dC_by_m[1].items()))}")
    print(f"dC histogram on NON-merge flips: {dict(sorted(dC_by_m[0].items()))}")
    print(f"adjacent fires: {adjacent_fires}, of which re-cock the new top pair: "
          f"{adjacent_fires_recock} ({100*adjacent_fires_recock/max(1,adjacent_fires):.1f}%)")
    print(f"distance fires: {distance_fires}, with >=1 windfall cock created: "
          f"{distance_fires_with_new_cocks} ({100*distance_fires_with_new_cocks/max(1,distance_fires):.1f}%)")
    print(f"merges that consumed a counted cock: {cocked_merges} "
          f"({100*cocked_merges/max(1,M):.1f}%)  uncocked merges: {uncocked_merges} "
          f"({100*uncocked_merges/max(1,M):.1f}%)")
    print(f"cocks created: {created_total} (by positioning flips {created_by_positioning}, "
          f"as merge-flip windfalls {created_by_merge_windfall})")
    print(f"cocks destroyed UNFIRED: {destroyed_unfired} "
          f"(engulfed {destroyed_unfired_engulfed}, cut-at-junction {destroyed_unfired_junction}); "
          f"pairs ever cocked {ever_cocked_pairs}, later fired {fired_pairs} "
          f"({100*fired_pairs/max(1,ever_cocked_pairs):.1f}%)")
    print(f"non-merge flips with dC<=0 (fatal for the per-flip form): {positioning_dead}")
    print(f"max C seen: {maxC}")
    best = None
    for pi in range(0, 4 * 256 + 1):
        p = pi / 256
        ok = True; rreq = 1.0
        for (m, d) in recs:
            if m == 0:
                if p * d < 1: ok = False; break
            else:
                rreq = max(rreq, 1 - p * d)
        if ok:
            if best is None or rreq < best[0]: best = (rreq, p)
    if best is None:
        print("per-flip potential form 1 <= r*m + p*dC: INFEASIBLE for every p >= 0")
    else:
        print(f"per-flip potential form: min feasible r = {best[0]:.4f} at p = {best[1]:.4f} "
              f"(record needs r < 1.6364)")
    print()

def static_census(n):
    tot = 0; top_cocked = 0; recock = 0
    allflips = 0; mass = Counter(); nomerge_destroy = 0
    example = None
    C_hist = Counter()
    for s in permutations(range(1, n + 1)):
        obs = objects(s, n)
        C_hist[len(cocks(s, n))] += 1
        tot += 1
        if len(obs) < 2: continue
        e1 = obs[0][1]
        if adj(s[0], s[e1 + 1], n):
            top_cocked += 1
            t = flip(s, e1 + 1)
            obs2 = objects(t, n)
            if len(obs2) >= 2 and adj(t[0], t[obs2[1][0]], n):
                recock += 1
        cb = cock_positions(s, n)
        for k in range(2, n + 1):
            if not valid(s, k, n): continue
            allflips += 1
            t = flip(s, k)
            m = 1 if (k < n and adj(s[0], s[k], n)) else 0
            ca = cocks(t, n)
            fired = frozenset((s[0], s[k])) if m else None
            du = sum(1 for d in set(cb) - ca if d != fired)
            mass[du] += 1
            if du >= 1 and m == 0:
                nomerge_destroy += 1
                if example is None and du >= 2:
                    example = (s, k, sorted(tuple(sorted(x)) for x in set(cb) - ca))
    print(f"--- static census, n={n} ({tot} permutations) ---")
    print(f"C distribution over all states: {dict(sorted(C_hist.items()))}")
    print(f"states with the TOP pair cocked (fireable now): {top_cocked} "
          f"({100*top_cocked/tot:.2f}%)")
    print(f"of those, firing re-cocks the new top pair: {recock} "
          f"({100*recock/max(1,top_cocked):.2f}%)  [conservation rate of the fire]")
    print(f"all legal never-break flips: {allflips}; destroyed-unfired-cock histogram: "
          f"{dict(sorted(mass.items()))}")
    print(f"legal NON-merging flips that destroy >=1 cock: {nomerge_destroy} "
          f"({100*nomerge_destroy/allflips:.2f}% of all flips)")
    if example:
        s, k, lost = example
        print(f"example mass-uncock, no merge: stack {s}, cut {k} destroys cocks {lost}")
    print()

def main():
    t0 = time.time()
    for n in (7, 8):
        static_census(n)
    static_census(9)
    for n in (7, 8):
        dist = bfs(n)
        import math
        assert len(dist) == math.factorial(n), (n, len(dist))
        starts = sorted(dist)
        play_stats(n, dist, starts, f"n={n}, all {len(starts)} starts")
    n = 9
    dist = bfs(n)
    dmax = max(dist.values())
    worst = sorted(s for s in dist if dist[s] == dmax)
    print(f"n=9: never-break diameter {dmax}, {len(worst)} worst starts")
    play_stats(n, dist, worst, f"n=9, {len(worst)} worst starts")
    print(f"total time {time.time()-t0:.1f}s")

if __name__ == "__main__":
    main()
```

### A.2 cert_cock_census.py

```python
"""Count grantable cocked pairs in the published 18/11 certificate's states.

A cock is GRANTABLE on a pattern only if the verifier can certify it from
the pattern alone: two directly adjacent tokens (no gap between), upper
token a block whose top end is a NAMED letter, lower token's top end a
NAMED letter, letters alphabet-consecutive (the artifact's letters encode
value order).  OPTIMISTIC variant: ignore gaps, still requiring named ends.

Run: PYTHONHASHSEED=0 python3 cert_cock_census.py data/published_18_11_certificate.txt.gz
"""
import gzip, sys, re
from collections import Counter

def parse(path):
    txt = gzip.open(path, "rt").read()
    blocks = [b.strip().splitlines() for b in txt.split("\n\n") if b.strip()]
    leaves = []
    bad = 0
    for b in blocks:
        if len(b) < 3:
            bad += 1; continue
        name = b[0].strip("()")
        m = re.search(r"b:\s*(-?\d+)\s+s:\s*(-?\d+)\s+f:\s*(\d+)\s+score:\s*(\S+)", b[-1])
        if not m:
            bad += 1; continue
        states = [line.replace("|", " ").split() for line in b[1:-1]]
        leaves.append((name, states, m.group(1), m.group(2), m.group(3), m.group(4)))
    if bad:
        print(f"WARNING: {bad} unparsed blocks")
    return leaves

def toks(pattern):
    out = []
    for t in pattern:
        if set(t) <= {"_"}:
            out.append(("gap", t))
        else:
            out.append(("obj", t))
    return out

def obj_info(t):
    letters = [c for c in t if c.isalpha()]
    top = t[0]
    is_block = ("~" in t) or (len(letters) >= 2)
    return top, is_block, letters

def cock_counts(pattern):
    ts = toks(pattern)
    certain = 0
    optimistic = 0
    objs = [(i, t) for i, (k, t) in enumerate(ts) if k == "obj"]
    for a in range(len(objs) - 1):
        i1, t1 = objs[a]
        i2, t2 = objs[a + 1]
        topU, blockU, _ = obj_info(t1)
        topL, _, _ = obj_info(t2)
        if not (topU.isalpha() and topL.isalpha() and blockU):
            continue
        if abs(ord(topU.upper()) - ord(topL.upper())) != 1:
            continue
        optimistic += 1
        if i2 == i1 + 1:  # directly adjacent tokens, no gap
            certain += 1
    return certain, optimistic

def main(path):
    leaves = parse(path)
    print(f"parsed {len(leaves)} leaves")
    tight = [L for L in leaves if L[5] in ("0", "0/11")]
    print(f"tight (score 0/11) leaves: {len(tight)}")
    for label, group in (("ALL", leaves), ("TIGHT", tight)):
        n = len(group)
        if not n:
            continue
        cf = Counter(); of = Counter(); ci = Counter(); oi = Counter()
        mid_max_c = Counter(); mid_max_o = Counter(); gap_top = 0
        for name, states, b, s, f, score in group:
            c0, o0 = cock_counts(states[0])
            cF, oF = cock_counts(states[-1])
            cf[cF] += 1; of[oF] += 1; ci[c0] += 1; oi[o0] += 1
            mc = max(cock_counts(st)[0] for st in states)
            mo = max(cock_counts(st)[1] for st in states)
            mid_max_c[mc] += 1; mid_max_o[mo] += 1
            if states[-1] and set(states[-1][0]) <= {"_"}:
                gap_top += 1
        print(f"[{label}] leaves: {n}; gap-topped finals {gap_top} ({100*gap_top/n:.1f}%)")
        print(f"  certain cocks in FINAL states:   {dict(sorted(cf.items()))}")
        print(f"  optimistic cocks in FINAL states: {dict(sorted(of.items()))}")
        print(f"  certain cocks in INITIAL states:  {dict(sorted(ci.items()))}")
        print(f"  optimistic cocks in INITIAL states: {dict(sorted(oi.items()))}")
        print(f"  max certain cocks over whole macro: {dict(sorted(mid_max_c.items()))}")
        print(f"  max optimistic over whole macro:    {dict(sorted(mid_max_o.items()))}")

if __name__ == "__main__":
    main(sys.argv[1])
```

### A.3 dead_flip_check.py

```python
"""Can any play avoid dead flips (m=0 and dC<=0)?

Per-flip charging 1 <= r*m + p*dC is unsatisfiable on a dead flip for every
r, p >= 0.  So the literal potential form dies for every start from which
the goal is unreachable through non-dead flips alone.

Run: PYTHONHASHSEED=0 python3 dead_flip_check.py
"""
import time
from collections import deque
from itertools import permutations

def adj(a, b, n):
    d = (a - b) % n
    return d == 1 or d == n - 1

def cock_count(s, n):
    c = 0
    prev_top = 0
    for i in range(len(s) - 1):
        if not adj(s[i], s[i + 1], n):
            if adj(s[prev_top], s[i + 1], n):
                c += 1
            prev_top = i + 1
    return c

def flip(s, k):
    return s[:k][::-1] + s[k:]

def main():
    for n in (7, 8):
        t0 = time.time()
        goals = set()
        for a in range(1, n + 1):
            for d in (1, -1):
                goals.add(tuple(((a - 1 + d * i) % n) + 1 for i in range(n)))
        live = set(goals)
        dq = deque(goals)
        while dq:
            t = dq.popleft()
            for k in range(2, n + 1):
                s = flip(t, k)
                if s in live:
                    continue
                if not (k == n or not adj(s[k - 1], s[k], n)):
                    continue
                m = 1 if (k < n and adj(s[0], s[k], n)) else 0
                if m == 0 and cock_count(t, n) - cock_count(s, n) <= 0:
                    continue
                live.add(s)
                dq.append(s)
        total = 0; stuck = 0; dead_forced = 0
        example_stuck = None
        for s in permutations(range(1, n + 1)):
            total += 1
            if s in live:
                continue
            dead_forced += 1
            cs = cock_count(s, n)
            all_dead = True
            for k in range(2, n + 1):
                if not (k == n or not adj(s[k - 1], s[k], n)):
                    continue
                t = flip(s, k)
                m = 1 if (k < n and adj(s[0], s[k], n)) else 0
                if m == 1 or cock_count(t, n) - cs >= 1:
                    all_dead = False
                    break
            if all_dead:
                stuck += 1
                if example_stuck is None:
                    example_stuck = s
        print(f"n={n}: states {total}; goal-reachable via non-dead flips only: "
              f"{len(live)} ({100*len(live)/total:.2f}%)")
        print(f"  states forcing >=1 dead flip in EVERY play to goal: {dead_forced} "
              f"({100*dead_forced/total:.2f}%)")
        print(f"  fully stuck states (every legal flip dead): {stuck}"
              + (f", e.g. {example_stuck}" if example_stuck else ""))
        print(f"  time {time.time()-t0:.1f}s")

if __name__ == "__main__":
    main()
```

### A.4 trace ledger driver

```python
from attack_checks import adj, objects, cocks, flip
n = 9
s = (1, 7, 8, 9, 5, 3, 6, 4, 2)
for k in [4, 3, 6, 7, 5, 8, 2]:
    t = flip(s, k)
    m = 1 if (k < n and adj(s[0], s[k], n)) else 0
    cb, ca = cocks(s, n), cocks(t, n)
    e1 = objects(s, n)[0][1]
    kind = ("adjacent-fire" if k == e1 + 1 else "distance-fire") if m else "positioning"
    fired = frozenset((s[0], s[k])) if m else None
    du = [tuple(sorted(x)) for x in cb - ca if x != fired]
    print(k, kind, m, len(cb), "->", len(ca),
          sorted(tuple(sorted(x)) for x in ca - cb), du)
    s = t
```

### A.5 key raw outputs (2026-08-17, PYTHONHASHSEED=0, total 7s)

```text
--- static census, n=7 (5040 permutations) ---
C distribution over all states: {0: 3136, 1: 1680, 2: 224}
states with the TOP pair cocked (fireable now): 462 (9.17%)
of those, firing re-cocks the new top pair: 182 (39.39%)
all legal never-break flips: 21826; destroyed-unfired-cock histogram: {0: 16212, 1: 5138, 2: 476}
legal NON-merging flips that destroy >=1 cock: 4298 (19.69% of all flips)
example mass-uncock, no merge: stack (1, 2, 3, 7, 5, 4, 6), cut 6 destroys cocks [(1, 7), (5, 6)]

--- static census, n=8 ---
top pair cocked: 2448 (6.07%); fire re-cocks: 736 (30.07%)
non-merging cock-destroying flips: 34256 (16.07%)

--- static census, n=9 ---
C distribution: {0: 268344, 1: 82800, 2: 11592, 3: 144}
top pair cocked: 15714 (4.33%); fire re-cocks: 3582 (22.79%)
non-merging cock-destroying flips: 311238 (13.72%)

--- optimal plays n=7, all 5040 starts ---
flips 21490  merges 20160  rate 1.0660
dC on MERGE flips: {-2: 70, -1: 7658, 0: 6916, 1: 5180, 2: 336}
dC on NON-merge flips: {-1: 308, 0: 896, 1: 126}
adjacent fires 7854, re-cock 1918 (24.4%); distance fires 12306 (61.0% of merges)
cocks created 10542 (positioning 140, merge windfalls 10136)
destroyed UNFIRED 4816 (engulfed 1820, junction 2996)
non-merge flips with dC<=0: 1204;  max C: 2
per-flip potential form: INFEASIBLE for every p >= 0

--- optimal plays n=8, all 40320 starts ---
rate 1.0621; adjacent fires re-cock 26.3%; uncocked merges 65.5%
cocks created 97616 (positioning 1488); destroyed unfired 42032; max C 2
per-flip potential form: INFEASIBLE for every p >= 0

--- optimal plays n=9, 540 diameter starts (diameter 9) ---
rate 1.1250; adjacent fires re-cock 26.0%; uncocked merges 79.2%
cocks created 1422 (positioning 0, windfalls 1422); max C 2
per-flip potential form: INFEASIBLE for every p >= 0

--- dead_flip_check ---
n=7: reachable via non-dead flips only: 4144/5040 (82.22%); forced-dead 896 (17.78%);
     fully stuck 308, e.g. (1, 2, 3, 4, 6, 7, 5)
n=8: reachable 33568/40320 (83.25%); forced-dead 6752 (16.75%); fully stuck 1504

--- cert_cock_census on data/published_18_11_certificate.txt.gz ---
parsed 2296 leaves; tight (score 0/11): 558
[ALL]   gap-topped finals 1975 (86.0%)
        certain cocks in FINAL states: {0: 2291, 1: 5}
[TIGHT] gap-topped finals 491 (88.0%)
        certain cocks in FINAL states:   {0: 557, 1: 1}
        certain cocks in INITIAL states: {0: 549, 1: 9}
        max certain over whole macro:    {0: 528, 1: 29, 2: 1}
```
