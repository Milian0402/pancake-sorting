# Hostile referee report: cap-4 compilation and 2009 macro options

2026-08-18. This report attacks the two design notes written in this lane before either is allowed into `PLAN.md`.

Targets:

1. the direct attempt to compile the restart notebook's cap-4 positional strategy into an n-uniform certificate;
2. the proposal to import the audited 2009 case tree as composite game actions.

No computation or new bound is claimed here.

## 0. Referee verdict

### Direct compilation

The black-box claim is dead.

A strategy with four concrete known runs, exact positions, the exact remaining value pool, and arbitrary legal concrete cuts is not equivalent to a four-token n-uniform certificate. The difference is not bookkeeping. It includes information and moves that the certificate language deliberately quotients away.

A narrower theorem survives:

> A fixed-cap controller compiles only after proving a boundary-safe, target-local, attachment-local, n-oblivious normal form with one fixed potential vector, bounded energy deficit, and a finite zero-flip rank.

That theorem is useful because it isolates exact audit obligations. It does not show that the restart notebook's measured 4/3 policies satisfy them.

My current odds that the measured cap-4 controller compiles essentially unchanged are about 20 percent. My odds that a redesigned attachment-aware cap-6 to cap-8 certificate obtains some coefficient below 18/11 remain about 35 percent.

### Macro library

The abstract macro-substitution lemma survives review. It is exact.

The proposed direct import of all 2,296 archive records as ordinary reveal-game controllers does not yet survive. Three semantic gaps are potentially fatal:

1. published dispatch locates arbitrary named values, not only a missing neighbor of a tracked endpoint;
2. the archive verifier does not by itself establish that every scripted cut is an ordinary never-break reveal-game cut;
3. the starred leaf is induction, not an action.

All three have honest repairs: a checked finite `locate` observation, explicit split-aware macro semantics or a no-split census, and a separately typed induction rule. Until those are implemented and independently replayed, the macro architecture is a design, not a verified library.

My current odds that a careful compiler rederives 18/11 parity are about 60 percent. The macro library alone beating the record remains near 10 percent. The hybrid materially helping a new below-record policy remains near 30 percent.

`PLAN.md` should not change yet.

## 1. Claims under review

The direct note proposes an attachment-aware language with named and anonymous block ends, exact attachments, positive gaps, and finite parked roles. It proves a conditional compilation theorem for a controller whose actions already factor through that abstraction, with at most two transient fresh runs.

The macro note proposes acyclic option controllers, exact path vectors, worst-branch summaries, independent expansion, early exits, spectator preservation, and typed induction.

The review standard is stronger than internal plausibility:

- every physical cut must be legal on every matching reality;
- every hidden outcome must be represented;
- no policy choice may depend on information absent from the abstract state;
- no potential drop may be granted without concrete justification;
- no finite-n behavior may be promoted to an all-n theorem without a finite congruence and bounded credit;
- every composite object must expand to independently checked primitive semantics.

## 2. Direct compilation attack

### 2.1 Fatal to the black-box theorem: blind cuts through anonymous material

The restart minimax allows a flip at a slot boundary whenever that boundary is not known to lie inside a known block. That is a legal move in its concrete state because the controller knows the full concrete slot assignment. It is not a legal uniform action of a coarse certificate state containing an unresolved gap.

Take one abstract positional state with a long anonymous interval and a proposed cut inside it. It has at least two matching concrete completions:

- in completion `X`, the cut lies between two maximal runs;
- in completion `Y`, one hidden maximal run crosses the cut.

The same abstract action preserves the run potential in `X` and splits a run in `Y`. In `Y`, concrete potential can rise before any new junction pays for it.

For the typed potential

```text
Phi = A S + B B,
```

a single split can raise `Phi` by

```text
Gamma(A,B) = max(2A-B, A, B).
```

The three cases are:

- a length-two block split into two singletons: `+2A-B`;
- a block split into a singleton and a block: `+A`;
- a block split into two blocks: `+B`.

At `(A,B)=(18,24)`, the worst hidden charge is 24. The restart model did not charge this. No bounded-credit transformation can erase a charge that may recur linearly often.

Therefore there is no rate-preserving black-box compiler from the measured positional policy. Every compiled flip must be certified at a maximal-run boundary, or a separate theorem must bound all blind-split charges by `O(1)`. No such theorem is present.

### 2.2 Exact positions are more than four runs

A cap of four known runs does not imply a finite n-uniform state. Their exact slot positions carry approximately `log(n)` bits each. A strategy may distinguish two states solely by an anonymous gap length and choose different cut depths.

To quotient positions, one needs a common-action property:

> For every abstract attachment class, one visible action must be sound and affordable for every concrete gap length in that class.

The finite-horizon minimax does not establish this. It minimizes separately on each concrete state. Even if every state has a good action, their action sets may have empty intersection after quotienting.

A natural snapping lemma also fails. Moving a blind cut to the nearest tracked boundary changes which parked blocks are reversed. That changes their orientation parity, the next exposed target, and later merge availability. Prefix reversals are not local in cut depth.

### 2.3 The global value pool is an unbounded side channel

The positional game tracks exact values in `Z_n`, knows which values remain unplaced, and permits observations selected using that pool. A bounded endpoint graph does not generally encode:

- the exact cyclic distances between all known values;
- which target values remain available;
- whether a future placement is forced by pool exhaustion;
- which of two undeclared target neighbors has already been consumed elsewhere.

The reveal certificate intentionally retains only declared local adjacency and degree capacity. Two concrete states can have the same token order, orientations, attachments, and declared edges but different unused value pools. A positional policy may choose different observations or cuts.

Thus the normal form needs **target locality**:

> The action may depend only on the visible endpoint graph, endpoint capacities, positional attachment classes, and finite phase, not on numeric labels, undeclared cyclic distances, or the remaining pool except in a separately bounded terminal regime.

Equivariance under global rotation and reflection is insufficient. A rule can be equivariant while still using exact cyclic distances.

### 2.4 Dependence on n is not removed by symmetry

The finite strategy can know `n`, an exact gap length, and the number of unassigned values. An n-uniform certificate may have an explicit finite terminal family, but its recurrent policy cannot branch on arbitrary `n`.

Any compiler must prove that all n-dependence is confined to an `O(1)` terminal correction or factors through a finite state tag. Evidence through `n=9` does not prove this.

This matters especially because the restart notebook itself says cap 4 is only mildly binding at `n<=9`. The observed bounded values may be ignition and endgame effects rather than a recurrent cap-4 law.

### 2.5 One fixed block weight is required

The restart table reports the best strategy after scanning block weights. A theorem needs one fixed `(A,B,c)` for all `n` and every state.

It is not enough that:

- `B=5` is best at one size;
- `B=6` is best at another;
- or the reported `W` takes the better of them independently per cell.

Before treating the finite 4/3 result as even one candidate potential, the retained data must identify a single `B` whose controller and bounded deficit work across the whole tested family. If the minimizing `B` changes with `n`, the current headline combines different potential arguments.

I do not claim that this flaw occurs. I claim the notebook's compressed table does not discharge it.

### 2.6 Bounded finite values do not imply bounded all-n credit

The minimax controller was deliberately allowed unbounded credit. Values `W=1,0` at `n=8,9` do not prove a uniform credit bound. To compile into the energy game, one needs either:

- a finite quotient graph whose every recurrent cycle has nonnegative total weight; or
- a direct invariant giving a uniform deficit bound.

A controller can look good through a finite horizon while accumulating one unit of debt every ten merges. The coefficient then fails asymptotically although all small cases appear flat.

The conditional compiler therefore must take bounded energy as a hypothesis. It cannot derive it from cap size.

### 2.7 A concrete line is not a policy congruence

The notebook notes that extracted adversarial lines never forget and accumulate into one consistent permutation. That proves those particular lines are realizable. It does not prove that all histories merged into one proposed abstract state admit the same future policy.

A finite abstraction needs a history-congruence property:

```text
same abstract state  =>  same legal action menu and same abstract outcome set.
```

If two histories leave different hidden endpoint identities or parity commitments, merging them lets the adversary splice the worst prefix of one history to the worst suffix of another. The resulting abstract play may correspond to no concrete permutation, but the certificate must still beat it unless the state remembers the distinction.

Endpoint occurrence anonymity is conservative precisely because it admits such recombination. A positive result must survive that stronger adversary.

### 2.8 Cap accounting can exceed `K+2`

The proposed `K+2` transient bound is valid only under a strict action normal form:

- one fresh run at the landing junction;
- one fresh run at the revealed top;
- all prior bookkeeping already at cap `K`;
- no action simultaneously locates another target before the transient runs are forgotten or merged.

The positional controller may interleave several free observations before its next flip. If those observations retain exact runs, a literal translation can exceed `K+2`. A compiler needs a scheduling lemma that normalizes every logical phase to:

1. at most one target materialization;
2. one physical flip;
3. immediate canonical forget or anonymize;
4. then the next observation.

Without it, `K+2` is an aspiration rather than a cap proof.

### 2.9 Attachment-aware gaps may still be too coarse

Splitting a gap into `empty` and `positive` fixes the first attachment bug. It may not fix all future behavior.

A positive gap can contain:

- one singleton;
- one block;
- several runs;
- a run whose relevant target endpoint is at its upper boundary;
- the same target at its lower boundary;
- no relevant target.

The ordinary reveal semantics finitely branches when a gap first reaches a junction or top. That supports a congruence only for boundary-safe actions. A controller choosing a cut based on the position of an interior target still distinguishes unbounded subcases.

Thus `G+` is sufficient only after the boundary-safe and target-local hypotheses are proved. It is not itself the proof.

### 2.10 Parked and cocked roles do not add proof power

The direct note correctly avoids a new `C` potential. The referee confirms this restriction is mandatory.

A parked role is legal only as a derived predicate of visible data, such as:

- a tracked block orientation;
- an exact positional attachment;
- a declared target edge;
- a finite phase tag.

If anonymization deletes any named endpoint or edge supporting the predicate, the role must disappear immediately. It cannot remain as a promise about the hidden value.

Likewise, packing several physical runs into one displayed `parked` object is sound only as syntax that the verifier expands. It does not reduce the physical token count, potential, or adversarial branches.

### 2.11 Strengthened conditional theorem that survives

The following theorem remains plausible and appears correct.

**Conditional finite-congruence theorem.** Fix `K`. Suppose a concrete sorting controller satisfies all of:

1. **Boundary safety:** every physical cut is the whole stack or a visible certified maximal-run boundary.
2. **Attachment locality:** actions depend only on token order, orientation, exact attachment versus positive gap, and finite phase.
3. **Target locality:** actions depend only on the declared endpoint graph and capacities, not global labels, undeclared distances, or the value pool outside a finite terminal family.
4. **n-obliviousness:** recurrent action selection factors through those finite data.
5. **Finite observation schedule:** each logical step materializes only boundedly many fresh runs before canonical forgetting.
6. **Fixed weights:** one `(A,B,c)` applies to all states and all `n`.
7. **Bounded energy:** the controller has a uniform bounded deficit at those weights.
8. **Well-founded logical actions:** zero-flip transitions carry a finite decreasing rank.
9. **History congruence:** matching abstract states have the same abstract outcome cover.

Then the attachment-aware one-ended-endpoint language yields a finite n-uniform bounded-credit certificate. If each physical step creates at most one junction run and one top run before cleanup, the cap is at most `K+2`.

The proof is a standard finite quotient: canonicalize the finite visible structure, branch over the finite attachment and materialization outcomes, use strong matching for exact potential accounting, and assign each abstract state the supremum of the controller's remaining deficit. The hypotheses, not the quotient construction, contain the hard mathematics.

### 2.12 Direct-design falsifiers

The existing cap-4 policy fails to compile in its present form if any of the following occurs recurrently:

- it cuts with both sides inside unresolved anonymous material;
- it chooses cut depth from an exact gap length;
- it chooses an observation using undeclared cyclic distance or pool membership;
- no single `B` supports the reported 4/3 behavior;
- its deficit grows at larger `n`;
- two histories with the same proposed abstract state require different actions;
- its free observation phase needs more than the claimed transient cap;
- a parked role survives loss of its supporting endpoint information.

One counterexample of the first three types kills the unchanged-policy compiler. It does not kill the broader token-language search.

## 3. Macro-library attack

### 3.1 The macro-substitution lemma is sound

I tried the standard attacks against the option lemma:

- hidden internal debt;
- duplicated exits;
- adversarial branch selection;
- internal credit double counting;
- dependence on path length.

None succeeds for a finite acyclic fixed controller. Backward credits

```text
Q(v) = max_u [Q(u)-w(v,u)]
```

are exactly the expanded energy requirement. Summing path inequalities gives the converse. This part is theorem, not heuristic.

The dangers all lie in whether the archive actually compiles into such a controller.

### 3.2 Fatal to a naive import: a leaf is not a universal action

The 2,296 records are terminal leaves of a case analysis. Choosing a record presupposes the hidden case cell. An outer solver cannot inspect the concrete permutation and select the favorable leaf while its abstract source still represents several leaves.

Sound alternatives are only:

1. offer a leaf tail after the abstract state already entails its full fine cell; or
2. include all upstream information queries as adversarial branches in one node controller.

Any library interface that indexes only by coarse printed initial skeleton is an oracle.

### 3.3 Published dispatch is not the current `observe endpoint` primitive

The reconstructed 2009 tree repeatedly locates a named value or its partner across all gaps and shapes. The actual pancake algorithm knows the input permutation, so such case distinctions are physically free. The reveal game currently exposes a narrower zero-flip primitive: ask for a missing target neighbor of a tracked endpoint.

Those are not automatically the same operation.

A sound compiler needs a new checked action, for example:

```text
locate(template role r)
```

whose outcomes are exactly the audited fine cells for the named value or role. Its proof obligations are:

- the located value is uniquely defined in every matching concrete permutation;
- the outcome cells are disjoint or conservatively overlapping;
- their union covers every matching permutation;
- each child restores a strong-matching abstract state;
- a strict remaining-tree-depth rank prevents zero-flip loops.

This action is mathematically legitimate because an algorithm can inspect its full input for free. It is not legitimate to call it the existing endpoint observation without a reduction.

The macro note must therefore be read with `ordinary action` broadened to `independently verified primitive action`, including audited locate observations.

### 3.4 Unknown: do all archived cuts preserve tracked runs?

The current reveal game permits flips only at object boundaries. The archive verifier checks the textual prefix reversal, local contraction form, and net object accounting. That does not by itself prove that every `|` is a never-break boundary in every concrete realization of an elastic symbolic state.

Two possibilities:

- **No-split census clean:** every one of the 15,915 archived cuts lies at a certified maximal-run boundary. Then the simple expansion into reveal flips survives.
- **Some cuts split a tracked or hidden run:** the option library needs an extended split primitive with exact branch-dependent potential rise, or it must omit those options.

A split primitive can still be sound inside an atomic macro. The macro-substitution lemma does not require never-break play. But the semantic verifier must then track enough block length and cut position to lower-bound every split outcome. The present reveal transition checker does not provide that for free.

Until the cut census exists, saying the archive expands into ordinary reveal edges is premature.

### 3.5 Elastic gaps make cut identity delicate

An underscore denotes zero or more hidden elements. A bar adjacent to an underscore can mean a boundary before the entire gap, after the entire gap, or a degenerate attachment when the gap is empty. These can produce different concrete prefix lengths and orientation effects.

The fine attachment audit solved coverage classification, not automatically macro execution. For each scripted cut, the compiler must prove that its symbolic address denotes one legal concrete boundary in every matching embedding. If the address varies with gap length, the controller needs a prior locate or attachment split.

A cut may never mean `somewhere inside this underscore` unless a new concrete split analysis covers all such positions.

### 3.6 Accidental outcomes are not monotone benefits

A concrete branch may merge where the printed script expected no merge, expose a different top run, or close a cycle early. It is tempting to call that progress and continue the same script.

That is unsound. An extra merge can reverse a different prefix geometry, change block orientation, consume a named endpoint, or invalidate the next cut address. The only default-safe treatment is an immediate ordinary exit with its exact state and drop.

The option controller may continue only when an independently derived outcome matches the next controller node under an explicit embedding.

### 3.7 The starred leaf remains quarantined

The unique `9-1c-p` record deletes a singleton by induction. In an all-n proof this can be valid. In a fixed-n energy graph it is not a physical zero-flip edge.

A malformed macro importer would grant `A` units of potential for free and could manufacture a false below-record cycle.

The typed induction repair needs:

- strict `n -> n-1` rank;
- a concrete deletion map;
- relabeling of the remaining target cycle;
- reconstruction of a sorting sequence;
- separate constant accounting;
- independent verification.

Until that exists, controllers reaching the star must exit unresolved or be omitted. A parity reproduction that silently drops the branch does not cover all inputs.

### 3.8 Spectator lifting is a theorem, not syntactic substitution

A template macro may match a richer outer state with extra named runs in its gaps. Carrying those spectators through a prefix reversal changes:

- their order;
- every block orientation;
- which spectator reaches the top;
- which named endpoints meet at a junction;
- whether a declared edge causes an accidental merge.

An order-preserving entry embedding is insufficient. The compiler must execute the actual reversal on the full outer state. If it instead runs the archive string and pastes spectators back afterward, it is wrong.

The safest first library should admit exact audited entries only. General frame lifting should be generated by replaying base semantics on the full matched state and independently checked.

### 3.9 Net archive arithmetic is not enough for richer exits

The historical score records only net changes in selected singleton and block counts. A hybrid option that preserves extra endpoint information may exit in a state more detailed than the printed final line.

That is useful, but its vector must be recomputed from the actual strong-matching source and exit. It cannot inherit the archive's scalar score if spectators, accidental branches, or retained block distinctions alter the potential class.

Path vectors must be branch-specific. Two paths to the same canonical exit with different vectors keep the smaller scalar weight at the chosen `(A,B,c)`.

### 3.10 Dispatch controllers need overlap discipline

Fine cells in a proof tree may overlap under gap elasticity or coincidence canonicalization. Coverage can still be sound if every reality reaches at least one child. For an adversarial observation, overlapping children are harmless only if the adversary may choose any matching child and the controller beats all of them.

The compiler must not use overlap to let the strategy choose the cheaper child. It should either:

- emit all matching children as outcomes; or
- prove a deterministic canonical routing rule based solely on visible concrete facts.

This is especially important for swap-canonical partner names and subtree-skeleton witnesses used in the audit.

### 3.11 Internal adaptive choice must remain visible

A published sequence can be imported as one fixed path only if every next cut is determined by the current controller node. If the original prose says `choose whichever of x or y is nearer`, the controller must first branch on that comparison or encode both strategy actions at a visible state.

Atomic serialization cannot hide an online optimization over hidden facts. The option DAG must expose the information used by every internal choice.

### 3.12 Top anchoring and early exits

The outer reveal game requires a tracked token at the top. A macro path that ends with an elastic gap on top is not an ordinary exit.

A zero-flip reveal cascade must materialize or skip the gap until a top token is known, with all branches. The resulting extra token and endpoint names count against the cap. The macro summary cannot stop before this restoration merely because the archive leaf is syntactically complete.

### 3.13 Acyclicity is required at two levels

The physical published sequences are finite. The reconstructed dispatch tree is finite. Their combination is acyclic, which is favorable.

However, an outer solver may chain options and return to the same outer state. That is allowed only under ordinary energy credits. The option's internal depth rank does not prove global progress. Conversely, global energy surplus does not excuse a zero-flip cycle internal to one option.

The verifier must check both:

- internal controller acyclicity or strict logical rank;
- outer credit inequalities on option outcomes.

### 3.14 Independent expansion cannot share the compiler's semantic shortcuts

A verifier that reads the generated path vectors and checks only arithmetic is not independent. It must reconstruct:

- entry matching;
- locate outcomes;
- every concrete cut address;
- split or no-split status;
- full outcome closure;
- spectator transport;
- path vectors;
- induction typing.

The existing archive replay can be reused as one evidence layer, but it cannot serve as the new option verifier by assertion.

### 3.15 Macro-design falsifiers

The simple import is killed or substantially narrowed if any of these occurs:

- an archived cut has no n-uniform legal boundary interpretation;
- a required dispatch distinction cannot be expressed as a finite exhaustive locate action;
- off-script outcomes cannot be mapped to strong-matching exits;
- spectator lifting changes a path vector not represented by the compiler;
- the star branch lacks a checked induction reconstruction;
- a tree child is selected using hidden overlap rather than adversarial routing;
- a macro exit cannot be top-anchored within the claimed cap.

These falsify implementations, not the abstract macro-substitution lemma.

## 4. Interaction between the two designs

The two lines are not independent.

The direct compiler needs a finite way to replace exact positional knowledge. The audited tree demonstrates one such method: locate a finite number of semantically defined values, branch over their attachment cells, then execute a bounded maneuver. In that sense, the macro library is a constructive candidate compiler for selected positional tactics.

But it compiles the champion's tactics, not automatically the restart notebook's 4/3 policy. The interface needs a common invariant:

```text
visible top run
visible current target
one or two parked one-ended runs
attachment-fine separators
finite target-edge graph
finite phase
bounded deficit
```

A published option is useful only if its richer exit preserves this interface. A direct parking action is useful only if it can enter a published option without exact positions or global pool information.

The main risk is boundary information loss. The 2009 proof often ends macros gap-topped and anonymous, exactly where the restart strategy needs its next target parked one step early. Simply adding champion macros may reproduce 18/11 and still erase the information required to improve it.

The hybrid's real test is therefore not `does a macro pay?` It is:

> Does a verified depth-10 to depth-12 maneuver exit with one more useful named or one-ended positional relation than the historical case boundary, at bounded cap and without losing its arithmetic?

That is a precise, checkable design target.

## 5. Surviving program

### 5.1 Direct lane

Do not try to compile the finite minimax by state renaming. Audit it for the normal-form hypotheses:

1. classify every selected flip as visible-boundary, whole-stack, or blind;
2. record whether action choice uses exact gap length;
3. record whether it uses global value-pool or undeclared target distance;
4. identify one fixed `B` and one bounded-credit candidate;
5. quotient histories by the proposed attachment-aware state and search for action disagreement;
6. measure transient token count under an explicit observe-flip-cleanup schedule.

One recurrent blind cut or pool-dependent choice is an honest kill of that controller. It suggests redesign, not checker relaxation.

### 5.2 Macro lane

Start with one fully explicit nonstar leaf and one internal dispatch node.

For the leaf:

- establish an exact fine entry;
- census every cut for no-split legality;
- derive all outcomes;
- force at least one off-script branch;
- produce ordinary top-anchored exits;
- independently expand its summary credit.

For the node:

- define a finite locate action;
- replay all fine children;
- treat overlaps adversarially;
- attach verified leaf tails;
- check zero-flip rank.

Only after both close should the compiler scale to the archive.

### 5.3 Combined lane

Search for a splice state, not a complete new proof:

- entry reachable by a known clean-accounting reveal policy;
- one audited macro prefix of depth at least six;
- exit retaining a named or anonymous parked endpoint relation absent from the paper's boundary;
- exact vector at 18/11 and at one below-record rung;
- no increase in cap beyond the stated bound.

A single sound splice would establish that the hybrid action basis genuinely contains behavior neither constituent exposes alone. It still would not prove a bound.

## 6. What may be written into the plan later

Only after verification, `PLAN.md` may say one of:

- **Direct positive:** a specific normal-form controller compiles, with language, cap, weights, bounded credits, and all three verification layers named.
- **Direct kill:** the measured 4/3 controller recurrently uses blind cuts, pool information, or nonuniform gap lengths, so it does not compile unchanged.
- **Macro positive:** a generated option library independently expands to audited physical actions and reproduces 18/11 parity.
- **Macro kill:** a quantified fraction of archive maneuvers cannot be represented without split semantics or unbounded dispatch.
- **Hybrid positive:** at least one verified richer-exit splice exists and changes the reachable critical action set.

It may not say that cap-4 information `should` compile, that the 2,296 sequences are already actions, or that effective depth implies a better coefficient.

## 7. Record-claim firewall

Nothing in either design is a record claim.

A coefficient below 18/11 counts only after:

1. the outer solver emits a closed bounded-credit certificate at fixed `(A,B,c)`;
2. every macro is expanded or independently checked against equivalent primitive semantics;
3. zero-flip and induction ranks terminate;
4. an independent verifier recomputes all outcome sets, path vectors, and inequalities;
5. concrete model checking replays the expanded policy on all required small `n`;
6. the exact certificate and option-library hashes are pinned;
7. no checker or semantic restriction was weakened to admit the result.

The current honest result is narrower: the direct problem has been reduced to a normal-form theorem, and the macro contraction itself is sound once its semantic compiler obligations are met.
