# The 11/10 candidate: locality, compactness, and the missing theorem

2026-08-18. Pure mathematics and design only. No
new computation is reported here.

## Verdict first

The repository's fastest serious numerical candidate remains

```text
f(n) <= 11n/10 + O(1),
```

based on

```text
P = 11S + 18B + 3H + 2SB + BB - 4T + 2U + J
```

at flip cost ten. Its envelope is proved, every permutation through `n=12` has
a paying macro, 1,115 larger block-length systems have no recorded failure,
and one infinite hard-chain family has a uniform six-flip macro.

This sweep does not promote it to a theorem. It does isolate the exact theorem
that would do so and kills one tempting shortcut.

- A fixed bounded-length flip macro is local: its potential change depends on a
  bounded boundary diagram, regardless of how much spectator material it
  moves.
- It does not follow that a counterexample has bounded size. The property
  "there exists some paying macro" is not preserved under deleting spectators.
  Deletion can create target adjacencies, destroy hard links, expose new cuts,
  and make a formerly nonpaying state pay.
- Arbitrary stack order against target order is a permutation structure, and
  guarded pattern containment admits infinite families. There is no automatic
  finite-obstruction theorem from local coefficients alone.

The surviving route is an option-template coverage theorem: extract bounded
boundary diagrams from exact witnesses, prove that each diagram lifts through
elastic spectators, and identify every infinite residual family by a
parameterized macro. Near-infinite compute is useful for discovering those
families, but the final argument remains symbolic.

Therefore the immediate theorem campaign should prioritize the finite `S4`
stock-mode game from `harvest-reset-cycle-sweep.md`. The `11/10` program should
run in parallel as a higher-upside, lower-proofability lane.

## 1. What the candidate has actually established

The retained facts in `POTENTIAL_FRONTIER.md` are substantial.

1. The envelope is unconditional:

   ```text
   P <= 11n + 2.
   ```

2. A terminal cyclic run has bounded potential and needs at most a constant
   line-orientation correction.
3. Exact dynamic programming covers every target-dihedral orbit through
   `n=12`.
4. The first covering depth is at most `n` on the recorded range.
5. The compact scanner covers all tested orders and orientations of 1,115
   target-interval length systems, up to ten atomic intervals and total size
   48, using only never-break flips.
6. The parameterized hard-chain family

   ```text
   (1,2,2r,2r+1,2r-2,2r-1,...,4,5,3)
   ```

   has a uniform six-flip paying macro for every `r >= 4`.

These facts make `11/10` more than a random finite fit. They do not imply that
every arbitrary target-interval permutation has a paying macro.

## 2. Single-flip locality

Represent a concrete permutation by its maximal cyclic runs. The potential has
three layers.

```text
vertex terms:  11S + 18B
edge terms:    3H + 2SB + BB
end/mode terms: -4T + 2U + J
```

A prefix reversal preserves every pancake adjacency strictly inside the prefix
and strictly below it. It changes only:

1. the old cut adjacency, which may split one run;
2. the new landing adjacency, which may merge two runs;
3. the top and bottom run status;
4. the run-type and hard-link features at interfaces incident to the changed
   cut or merge.

Every internal pair of runs wholly reversed inside the prefix remains adjacent
in reverse order. Its `SS`, `SB`, or `BB` class is unchanged. If it is a hard
block-block pair, reversing the order and both block orientations preserves
same-orientation status and negates the signed endpoint gap, so `|gap|=3`
remains true.

### Single-flip locality lemma

The change in `P` under one prefix reversal is determined by:

- the top run and its oriented endpoints;
- the one or two run pieces incident to the cut;
- the run immediately below the cut;
- the target-cycle relations of their exposed endpoints at distances one and
  three;
- the bounded global modes `B=0` and `B=2 with both ends blocks`.

All other runs are spectators whose internal contributions cancel exactly.

This lemma is valid whether the cut is at a run boundary or inside one run. An
inside cut adds the two new run pieces to the local diagram and charges the
split exactly.

## 3. Bounded dependency cone of one macro

A sequence of `d` prefix reversals introduces at most `d` old cut locations and
at most `d` new landing interfaces. Merges can delete interfaces but cannot make
an untouched internal interface affect the score without first selecting one
of its endpoints in a later cut.

### Macro locality lemma

For a fixed `d`-flip script, there is a boundary diagram containing `O(d)` run
pieces and endpoint occurrences such that:

1. the script's legality is determined by the diagram and whether each selected
   cut is an actual object boundary or an explicitly represented split;
2. every change in `S`, `B`, `H`, `SB`, `BB`, `T`, `U`, and `J` is determined
   by the diagram;
3. arbitrary untouched intervals between diagram anchors may be carried as
   spectators without changing the computed potential difference, provided
   their boundary signatures and target relations to the anchors are retained;
4. the same script therefore lifts to every strong-matching realization of the
   diagram.

Proof: induct on the flips. Initially only the top and first cut neighborhood
are active. One flip moves and reverses spectator intervals as wholes, while
all their internal vertex and edge terms cancel. Add the new landing
neighborhood and any split pieces to the diagram. The number of new anchors is
bounded per flip. The single-flip locality lemma supplies the induction step.

This is the correct foundation for a universal option library. It explains why
large exact witnesses can often be compressed to small symbolic macros.

## 4. Why the naive compactness theorem fails

A tempting statement is:

> If every configuration up to some finite number of runs has a paying macro of
> depth at most `d`, then every configuration has one.

Locality of each chosen macro does not prove this statement. The quantifiers
are reversed.

```text
for every large state, there exists a macro
```

is not obtained from

```text
for every macro, its score depends on finitely many boundaries.
```

Three concrete obstructions defeat deletion-based compactness.

### 4.1 Deleting a spectator can create an adjacency

Two run endpoints separated in the target cycle or stack may become consecutive
after deletion. The smaller state can gain a one-flip merge or lose a split
cost that the large state did not have. A paying macro of the smaller state
need not lift back.

### 4.2 Hard links are not monotone under compression

The `H` feature asks whether two facing endpoints have signed target distance
three. Removing or contracting target material can turn a distance greater than
three into distance three, or destroy an existing distance-three relation.
The potential difference of a newly discovered smaller-state macro may rely on
that changed relation.

### 4.3 Stack order versus target order has infinite structure

The maximal runs form intervals in target-cycle order and an arbitrary
permutation in stack order, with orientation bits. Permutations under ordinary
or guarded pattern containment have infinite families; no Higman-style finite
basis follows merely from a finite alphabet of local run types. Long states can
encode genuinely new alternations even when each individual macro reads only a
small cone.

Therefore the existing `n <= 12` coverage and length-system stress suite cannot
be converted into an all-n theorem by declaring a finite cutoff. A proof of the
cutoff itself is the missing theorem.

## 5. The conditional finite-interface theorem that does survive

The following statement is sufficient and honest.

### Finite option-basis theorem

Fix a finite collection of symbolic option templates. Assume:

1. Every template has a strong-matching entry diagram with finitely many
   anchors, positive/empty gap distinctions, oriented run types, and all target
   relations needed at distances one and three.
2. Every primitive flip of the option is independently derived, including
   split branches, accidental merges, coincidences, and spectator transport.
3. Every option exit is a strong-matching symbolic state and its potential
   vector is an exact lower bound in every realization.
4. The template entries cover every nonterminal permutation, either directly
   or through a finite adversarial dispatch controller.
5. The option energy inequalities close at potential `P` and flip cost ten,
   and zero-flip dispatch has a separate terminating rank.

Then

```text
f(n) <= 11n/10 + O(1).
```

Proof: entry coverage selects one strategy option while retaining every
adversarial refinement branch. The macro locality lemma makes each expanded
option sound for arbitrary spectator size. Primitive energy inequalities
compose by the macro-substitution lemma. Telescoping gives total flip cost at
most the initial potential plus bounded root credit, and `P <= 11n+2` supplies
the envelope. QED.

This theorem is almost tautological, but it identifies what computation must
produce: a finite covering option basis, not a longer table of concrete
permutations.

## 6. A realistic discovery procedure with near-infinite compute

The computational object should be a dependency cone, not a whole permutation.

### Stage 1: retain witnesses

Modify the exact scanner to retain one Pareto-minimal paying sequence per state,
minimizing in order:

1. flip count;
2. number of distinct original cut interfaces;
3. number of endpoint identities used through target distance one or three;
4. number of split runs;
5. number of spectator intervals whose exact order matters.

### Stage 2: extract boundary diagrams

Replay each witness and mark every run piece or endpoint that ever becomes:

- stack top;
- incident to a cut;
- incident to a new junction;
- part of an `H` test;
- an end-mode witness.

Replace every unmarked interval by an elastic spectator region carrying only
its boundary signature. Independently verify the compressed option against all
symbolic outcomes.

### Stage 3: quotient and cover

Canonicalize diagrams under endpoint renaming, target reflection, stack
reversal, and spectator elasticity. Compute which exact states each verified
diagram covers. Re-run exact searches only on uncovered states.

This is counterexample-guided option-basis construction.

### Stage 4: mine infinite residual families

If cone size or uncovered witnesses grows with `n`, cluster the residuals by:

- target-order interval word;
- stack permutation pattern;
- orientation word;
- cut sequence as affine functions of the number of repeated cells.

Infer a parameterized macro, as already succeeded for the recorded hard-chain
family. Prove its feature vectors symbolically for all repetition counts.

### Stage 5: hostile closure

A candidate basis counts only after:

- an independent option parser and transition derivation;
- full attachment-aware coverage of universal roots;
- exact integer potential replay;
- small-n concrete model checking;
- a fresh build reproducing every retained certificate.

## 7. What would falsify the 11/10 program

The candidate should be downgraded if any of the following appears.

1. A family whose minimum paying deficit grows linearly with its repetition
   count under `P`.
2. Dependency-cone size growing linearly with `n` without a parameterized
   description.
3. An infinite residual family requiring block splits whose potential increase
   exceeds every available later gain.
4. Two symbolic realizations with the same proposed boundary diagram but
   incompatible optimal actions, forcing unbounded target-position state.
5. A valid exact counterexample at any finite `n` after the current horizon.

The first four are mathematical failures even if finite scans continue to pass.

## 8. Comparison with the stock-cycle attack

The `11/10` candidate has much larger upside. It also has a much larger proof
obligation.

| route | target | finite object currently isolated | principal missing theorem |
| --- | ---: | --- | --- |
| audited stock cycles | `13/8` initially | 184 six-flip `S4` templates and a small repair-mode game | repair density at most one per two harvests |
| potential frontier | `11/10` | exact finite witnesses plus one parameterized family | finite covering option basis or complete family classification |

The stock route can succeed by finding one small positive mean-payoff
controller. The `11/10` route must cover every possible run-order geometry.

## 9. Honest conclusion

This sweep does not prove `11/10` and does not find a valid finite cutoff. It
establishes a useful positive theorem and a useful kill.

- Positive: every bounded-depth witness has a finite sound boundary diagram, so
  exact paths can be compiled into n-uniform options without carrying the whole
  permutation.
- Kill: locality of individual witnesses does not imply a finite obstruction
  size for universal coverage. More scans alone cannot close the proof.

The fastest numerical candidate remains `11/10`. The strongest near-term proof
target remains the reset-tolerant `13/8` stock controller.

Subjective judgments, not measured probabilities:

- the `11/10` potential continues to pass substantially larger finite scans:
  75%;
- its witnesses compress into a small number of recurring parameterized
  families: 35%;
- the current potential admits a complete finite or parameterized all-n proof:
  15%;
- some refinement of the same dependency-cone program eventually proves a
  coefficient below `18/11`: 45%.

The next useful output from large compute is therefore not another yes/no
coverage row. It is the full dependency-cone corpus and the growth curve of its
minimal symbolic complexity.