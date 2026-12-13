# Ready P2 macros and the exact density theorem

Branch `agent/ready-p2-density`, 2026-08-19. Pure mathematics and design. No
solver run and no new pancake bound are claimed here.

## Verdict first

The two five-flip P2 examples found in `3-1a-p` and `3-1b-p` are instances of
one symbolic attachment family. The saving is not a numerical accident.

There are two mirror attachment forms. In each, a five-flip, never-break
sequence performs the usual P2 progress

```text
(Delta B, Delta S, F) = (-2, -1, 5)
```

and exits with a named singleton at the top whose singleton target partner is
still present. One further forced case-1 flip gives the six-flip macro

```text
ReadyQ: (Delta B, Delta S, F) = (-1, -3, 6).
```

This improves the archived common vector `Q=(-1,-3,7)` by one physical flip.
The proof below is symbolic and n-uniform: the underscores are elastic spectator
regions, every cut is at a represented object boundary, and only declared target
edges contract.

The remaining obstacle is recurrence. After the sixth flip the visible form is
three blocks separated by elastic gaps, with an anonymous top gap. Releasing to
the old dispatch loses exactly the orientation/attachment bit that made the
five-flip option available. Thus the final theorem cannot come from a leaf swap.
It must retain the run immediately above the last singleton target before firing
that target.

A clean graph theorem reduces the needed recurrence proof further. In any
finite attachment-mode controller, if there is no directed recurrent cycle made
entirely of slow six-flip P2 edges, then ready P2 edges occur with positive
asymptotic density. Any positive density already improves `18/11`.

## 1. Symbolic notation

A singleton is written by one lower-case letter. A block is an oriented pair
`x~X`, where `x` is its top-facing endpoint and `X` its bottom-facing endpoint.
An underscore denotes an arbitrary, possibly empty, sequence of untouched
maximal runs. Distinct underscores carry their spectator contents through all
flips.

A declared edge `u-v` means the two endpoint values are target-adjacent. No
other adjacency is assumed. Concatenated displayed objects are directly
attached in the physical stack; underscores separate elastic regions.

For a prefix cut, count displayed objects and underscores exactly as the
published certificate does. Reversal reverses the object order, reverses every
block orientation, and reverses every spectator region. A contraction happens
only at the new landing junction.

## 2. Ready P2, attachment form A

The entry pattern is

```text
a  p~P  _  q~Q  _  c  _  r~R  d  _  s~S  _
```

with declared target edges

```text
a-R,  a-S,  p-q,  c-d.
```

The crucial readiness condition is `p-q`: the target edge between the first two
blocks joins their two top-facing endpoints. The block `r~R` is directly
attached to singleton `d`. All other displayed interfaces are non-extending.

Apply the five cuts

```text
3, 11, 8, 8, 3.
```

The exact symbolic replay is

```text
start:
 a  p~P  _  q~Q  _  c  _  r~R  d  _  s~S  _

cut 3:
 _  P~p  a  q~Q  _  c  _  r~R  d  _  s~S  _

cut 11, contract a-S:
 S~s  _  d  R~r  _  c  _  Q~q  a~P  _

cut 8, contract p-q:
 q~p  _  a~Q  _  c  _  r~R  d~s~S  _

cut 8, contract a-R:
 S~s~d  R~r~a  _  c  _  Q~a  _  P~p~q  _

cut 3:
 d  _  s~r  _  c  _  Q~P  _  _.
```

Here concatenated endpoint strings only display ancestry. Semantically the
final state consists of singleton `d`, singleton `c`, and two blocks. The three
contracted target edges are `a-S`, `p-q`, and `a-R`; edge `c-d` remains unused.
Therefore

```text
Delta S = -1,
Delta B = -2,
F       = 5.
```

Every cut is at a displayed object boundary. A spectator underscore may be
empty or contain arbitrarily many maximal runs; it is only reversed and moved.
No hidden run is split, and no undeclared landing merge is needed. If an extra
merge occurs in a richer realization, it is a favorable side exit and must be
retained by the option verifier rather than silently ignored.

The concrete archived instance `3-1a-p` is obtained by the endpoint assignment

```text
a=0, p=1, P=2, q=3, Q=4, c=5,
r=6, R=7, d=8, s=9, S=10.
```

Its cuts are exactly `(3,11,8,8,3)`.

## 3. Ready P2, attachment form B

The mirror entry pattern is

```text
a  p~P  _  q~Q  _  c~C  d  _  e  _  s~S  _
```

with declared target edges

```text
a-C,  a-S,  p-q,  d-e.
```

Now `c~C` is directly attached to singleton `d`. Apply

```text
3, 11, 8, 8, 5.
```

The symbolic replay gives

```text
start:
 a  p~P  _  q~Q  _  c~C  d  _  e  _  s~S  _

cut 3:
 _  P~p  a  q~Q  _  c~C  d  _  e  _  s~S  _

cut 11, contract a-S:
 S~s  _  e  _  d  C~c  _  Q~q  a~P  _

cut 8, contract p-q:
 q~p  _  c~C  d  _  e  _  a~Q  _  P~p~q  _

cut 8, contract a-C:
 Q~a~d  C~c  _  e  _  d~s~S  _  P~p~q  _

cut 5:
 d  _  e  _  s~c  _  Q~P  _  _.
```

Again the semantic final state has two singletons and two blocks; the unused
edge is `d-e`. Hence the same vector `(-2,-1,5)` holds. The archived instance
`3-1b-p` is the corresponding numeric assignment, with cuts
`(3,11,8,8,5)`.

The displayed ancestry strings are not a substitute for independent replay.
They are a compact hand proof of the endpoint transformations. A checker should
represent a merged run by its two surviving oriented endpoints and a set of
consumed declared edges.

## 4. Appending the forced singleton merge

In form A the five-flip exit is

```text
d  _  B1  _  c  _  B2  _  _
```

with declared edge `c-d`. Flip the prefix ending immediately above `c`. In the
minimal displayed form this is cut 4. The landing junction is `d-c`, so the two
singletons merge. In form B the corresponding cut is 2.

Thus both forms have a six-flip extension

```text
ReadyQ:
    Delta S = -3,
    Delta B = -1,
    F       = 6.
```

At the published weights `(A,B,c)=(18,24,11)`, its slack is

```text
3*18 + 1*24 - 6*11 = 12.
```

At the `13/8` weights `(13,18,8)`, its slack is

```text
3*13 + 1*18 - 6*8 = 9.
```

The old common vector `Q=(-1,-3,7)` has only one unit of published slack. The
ready attachment therefore exposes an eleven-unit physical saving at the old
normalization.

The six-flip exit has the coarse shape

```text
_  B  _  B  _  B  _.
```

This explains why the archived leaf-succession graph cannot exploit the saving:
the named top and the endpoint parity are discarded exactly at the boundary.

## 5. The parked-predecessor refinement

Before firing the final `d-c` merge, refine the underscore immediately above
`c` into its bottommost maximal run `X` plus a possibly empty remainder. This
is a zero-flip observation in the full-information sorting algorithm and a
finite attachment refinement in the certificate language:

```text
...  remainder  X  c  ...
```

After the `d-c` flip, `X` is the new top run, with known reversed orientation.
If one free target neighbor `Y` of the exposed endpoint of `X` is also tracked,
the controller does not return to an anonymous gap-topped root. It returns to a
parked mode

```text
Top(X), target(Y), attachment-class, orientation-bit.
```

This is the smallest information that can carry the ready saving across the
leaf boundary. It is structural, not a scalar credit. Strong matching ties `X`
to the actual run directly above `c`; anonymizing that occurrence destroys the
parked promise.

The refinement is n-uniform. For a positive gap there are only four placement
classes for a materialized run: only run, attached above, attached below, or
strictly interior. The macro uses the attached-below class.

## 6. Positive-density theorem

The record cycle has two P1 maneuvers for every P2 maneuver:

```text
2 P1 + P2:
    singleton consumption K = 11,
    flips F = 18.
```

Replacing one slow P2 by a ready five-flip P2 saves one physical flip while
preserving the count vector.

### Ranked ready-density theorem

Assume an n-uniform finite controller has a finite attachment mode set `M` and
executes the same recurrent count balance as the audited P1/P2 controller, up
to `O(1)` transients. Mark each P2 edge as

```text
ready: cost 5,
slow:  cost 6.
```

Suppose there is an integer rank

```text
r : M -> {0,1,...,h}
```

such that every slow P2 transition strictly decreases `r`, while P1 and
zero-flip cleanup transitions do not increase it above `h`. A ready P2 may
reset the rank arbitrarily.

Then among `q` recurrent P2 executions, at least

```text
q/(h+1) - O(1)
```

are ready. Consequently

```text
F <= 18q - q/(h+1) + O(1),
K  = 11q + O(1),
```

and

```text
f(n) <= [(18h+17)/(11h+11)] n + O(1)
     <  (18/11)n + O(1).
```

Proof: between two ready resets there can be at most `h` slow P2 transitions,
because each strictly decreases a nonnegative integer rank. Sum the saved flips
and telescope the bounded initial and terminal mode effects. The ordinary
P1/P2 run accounting converts recurrent batch cost to the singleton coefficient;
initial blocks are completed by the classical two-flips-per-merge routine as in
`global-restart-harvest-reduction.md`.

Examples:

| rank height `h` | coefficient |
|---:|---:|
| 0 | `17/11 = 1.54545...` |
| 1 | `35/22 = 1.59090...` |
| 2 | `53/33 = 1.60606...` |
| 3 | `71/44 = 1.61363...` |

Any finite height wins. The rank need not be small for the theorem to improve
the record.

### Equivalent cycle criterion

A rank exists exactly when the directed subgraph formed by slow P2 edges and
zero-cost mode transitions has no recurrent directed cycle containing a P2
edge. More generally, in any finite mode graph, if every recurrent cycle with a
P2 edge contains at least one ready edge, then the minimum ready density over
cycles is a positive rational number `rho`. The resulting coefficient is

```text
18/11 - rho/11.
```

This is a finite mean-payoff certificate. A verifier may either check a rank or
check exact cycle means and reconstruct a bounded potential by Bellman-Ford.

## 7. Why the old interface cannot satisfy the theorem

After `ReadyQ`, the coarse exit starts with an underscore. Under the archived
strongest safe interpretation, that leading gap may contain a completely fresh
copy of any future P2 entry pattern. Therefore an all-slow P2 self-loop is
admitted immediately. No bounded credit can remove it.

The parked-predecessor refinement blocks that resplicing. The actual run `X`
which becomes top is named before the final flip, and its orientation and one
target relation persist into the next mode. The adversary may still choose all
slow outcomes, but it must do so within a finite, history-congruent attachment
graph. The final proof obligation is exactly to show that graph has no all-slow
cycle.

## 8. Hostile referee checks

1. **The five-flip macro is not universal P2.** Replacing `p-q` by a top-to-
   bottom edge gives the otherwise identical slow `q` form, whose minimum in
   the same object calculus is six flips. Readiness is a real orientation fact.
2. **A favorable leaf is not a strategy action.** The entry pattern must be
   entailed by the current mode or reached through exhaustive refinement.
3. **The sixth flip loses the anchor unless the predecessor is retained.** A
   proof that appends case 1 and then canonicalizes to `_ B _ B _ B _` has
   thrown away the only new information.
4. **A bounded mode without a rank proves nothing.** Finite memory can contain
   an all-slow directed cycle. The cycle or rank certificate is mandatory.
5. **Extra merges are side exits.** They may improve arithmetic but can destroy
   the scripted continuation. Every such branch must be emitted and either
   re-enter the mode graph or terminate with verified surplus.
6. **No hidden cuts.** Every cut above is at a displayed boundary. Refining the
   predecessor of `c` must materialize an entire maximal run, not an arbitrary
   slot inside a hidden block.
7. **No claim below `18/11` yet.** The mode graph and its rank have not been
   constructed or independently replayed.

## 9. Exact next certificate

The smallest decisive artifact is not the failed 302-leaf standalone audit. It
is

```text
ready_p2_modes.tsv
```

whose rows contain:

- a ready or slow P2 entry mode;
- the chosen expanded option;
- every attachment-aware exit after retaining the predecessor of the final
  singleton target;
- the next mode under each adversarial branch;
- a rank value, or enough edge data to compute the minimum ready cycle density.

The entry compiler should start from the two symbolic families above, then add
the otherwise identical top-to-bottom slow forms. It should not expose all 302
historical leaves as independent actions.

The first acceptance gate is binary:

```text
Does the slow-only mode graph contain a recurrent P2 cycle?
```

If no, the ranked theorem immediately yields a strict improvement over
`18/11`; the exact coefficient follows from the longest slow path or the minimum
cycle ready density. If yes, the cycle is the exact attachment pattern requiring
a new primitive maneuver.
