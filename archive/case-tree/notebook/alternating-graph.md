# The alternating graph, and why the record needs a global argument

**Status.** No new upper bound is claimed. This note does three things.

1. It records why every route to a bound below `18n/11` in this repository
   stops at the same place, a statement about how often hard configurations
   can recur, and why no local argument can supply it.
2. It sets up the classical alternating (breakpoint) graph for signed stacks
   under prefix reversal with a cyclic target, proves the exact rules by
   which one flip changes it, and derives an exact cost formula. On stacks
   whose graph is a single path, the whole state reduces to a short sequence
   of (gap, up/down) pairs with explicit update rules.
3. It reports exact optimal costs for every signed stack of up to 7 blocks,
   and states the trade-off between the pair-forming phase and the final
   all-block phase that any record through Hunter's potential has to meet.

Code: `src/alternating_graph.py` (rules, gap sequences, exact tables).
Summary: `data/unit_game/alternating_graph_summary.json`.

## 1. The common obstruction

- **The published bound is locally tight.** Chitturi et al. prove `18n/11`
  by a case analysis in which every case pays at rate `18/11` or better and
  the worst cases pay exactly `18/11`. A finer case analysis can only improve
  the bound if those worst cases cannot recur densely.
- **The repository's case-tree pipeline** (`RECORD_1799_1100_PROOF.md`) has
  exactly this gap as its second open gate: a hard `8-8c` episode is not
  terminal, strict descent allows linearly many of them, and the conservative
  successor quotient has a losing cycle. `HARD_LEAF_CLOSURE.md` identifies
  the resisting structure as a chain of target-adjacent singletons whose
  joins cannot be paid locally.
- **The unit-game route** needs the debt of one explicit strategy to stay
  below `3/11` per free pair. Its losses come only from stuck tops
  (`notebook/stuck-top-lookahead.md`), and how often those can be forced is
  exactly the open statement. No potential built from local features
  certifies any of the players tried, even with a four- or eight-segment
  look-ahead fitted on one sample and tested on another.

The reason local arguments fail is visible in Lemma 3.1 of
`notebook/idle-flips-and-bail-out.md`: one flip turns over the orientation
class of every pair of blocks it separates, however far apart they are. The
information that decides whether a hard configuration comes back is a
parity spread over the whole stack. The alternating graph below is the object
in which those parities have local dynamics.

## 2. The alternating graph

Take `r` signed atoms (blocks), labelled `1..r` in cyclic target order. Each
atom has a head and a tail; `+i` has its tail on top, `-i` its head. Nodes are
the `2r` atom ends.

- **Gray edges** join target-adjacent ends: the head of `i` and the tail of
  `i+1`, cyclically. They form a perfect matching.
- **Black edges** join the bottom node of position `j` to the top node of
  position `j+1`, for `j = 1..r-1`.

Only the top node `tau` of position 1 and the bottom node of position `r` have
no black edge, so the graph is one alternating path starting at `tau` plus
alternating cycles. An *adjacency* (two atoms already joined) is a black edge
parallel to a gray edge, a cycle of length 2. A black edge on the path is
*up* if the path, read from `tau`, meets its top-node end first, and *down*
otherwise.

**Lemma 2.1 (exchange).** A flip of the first `k < r` atoms removes the black
edge `e_k` below position `k` and adds a black edge from `tau` to the top node
of position `k+1`; the bottom node of position `k` becomes the new `tau`.
Hence the number of cycles changes by

- `-1` if `e_k` lay on a cycle (the cycle is absorbed into the path);
- `+1` if `e_k` lies on the path and is up (the stretch from `tau` to it
  closes into a cycle; a cycle of length 2, that is a new adjacency, exactly
  when `tau`'s gray neighbour is the top node of position `k+1`);
- `0` if `e_k` lies on the path and is down (the path is rerouted).

**Lemma 2.2 (statuses).** After a flip, a black edge that stays on the path
is up exactly when it was up, toggled once if both its atoms were inside the
reversed prefix and once more if the path now traverses it in the other
direction.

*Proofs.* Reversing a prefix reverses the order of its atoms and turns each
over, so every black edge inside it survives with its two ends exchanged
between top and bottom roles; the only black edge that changes is the one at
the cut, which is replaced as stated. Following the path from `tau` before
and after gives the three cases of Lemma 2.1, and comparing the roles of the
two ends gives Lemma 2.2. QED.

Replayed on 18,166 flips (cycle changes) and 44,360 path-edge statuses of
random signed stacks of 2 to 9 atoms: no exception.

**Proposition 2.3 (cost identity).** Consider any play that never cuts an
adjacency and ends with all atoms in one cyclic run. Call a flip a *bond* if
it creates an adjacency, a *closing* if it closes a longer cycle, an
*absorption* if it absorbs a cycle, and a *zero* otherwise. Then

```text
flips = (r - 1 - a_0) + c_0 + zeros + 2 * closings,
```

where `a_0` counts initial adjacencies and `c_0` initial cycles of length at
least 4.

*Proof.* The final run has `r - 1` adjacencies and no longer cycle. Bonds
are the only flips that add adjacencies, so there are `r - 1 - a_0` of them.
Every longer cycle, initial or closed during the play, is absorbed exactly
once, and nothing else removes one, so `absorptions = c_0 + closings`. QED.

So every flip beyond the `r - 1 - a_0` bonds is an absorption, a zero or a
closing, and only zeros and closings are avoidable: `c_0` absorptions are
forced, and a closing costs two flips in all. In particular

```text
cost >= (r - 1 - a_0) + c_0,
```

the cycle lower bound, and a player loses relative to it only in positions
where no bond is available and no cycle is left to absorb. In such a
position the graph is a single path through every atom, and a bond is
available exactly when the first black edge on that path is up.

## 3. Single-path states as gap sequences

When the graph is one path, list its black edges in path order as pairs
`(g, s)`: the gap `g` (the edge joins positions `g` and `g+1`) and the status
`s` in `{up, down}`.

**Proposition 3.1 (gap-sequence rules).** A flip at gap `k` acts as follows,
where *inside* means `g < k` and inside gaps are renumbered `k - g`:

- if the edge at gap `k` is first and up (a bond): it is removed, and every
  remaining inside edge turns over;
- if it is down (a zero), at position `j` in the sequence: the edges before
  it come next in reverse order, inside ones keeping their status and
  outside ones turning over; then comes a new edge at gap `k`, down; then the
  edges after it, inside ones turning over and outside ones unchanged;
- if it is up but not first, the flip is a closing.

*Proof.* Lemmas 2.1 and 2.2, read off position by position. QED.

Replayed on 3,817 flips of single-path stacks: the predicted sequence equals
the real one every time.

This is a complete description of the hard part of the all-block phase as a
one-dimensional game: consume the sequence by bonds, which need an up edge in
front, paying one extra flip per zero.

## 4. Exact small cases

`exact_table(r)` computes, by breadth-first search over all `2^r r!` signed
stacks, the least number of flips to one cyclic run (either orientation):

| atoms `r` | stacks | diameter | distance of `-1, -2, ..., -r` | stacks above the cycle bound by 0 / 1 / 2 / 3 / 4 / 5 |
| ---: | ---: | ---: | ---: | --- |
| 4 | 384 | 5 | 5 | 200 / 152 / 24 |
| 5 | 3,840 | 7 | 7 | 1,460 / 1,750 / 560 / 60 |
| 6 | 46,080 | 9 | 9 | 12,420 / 21,600 / 10,104 / 1,896 / 48 |
| 7 | 645,120 | 11 | 11 | 123,466 / 289,884 / 182,364 / 47,348 / 2,030 / 14 |

The diameter is `2r - 3` for `r = 4..7`, attained by chains of blocks facing
away from each other, which are single-path states. This says nothing about
the asymptotic rate: in the standard burnt pancake problem, `-I_n` needs
exactly `floor((3n+3)/2)` flips when `n = 3 (mod 4)`, `n >= 23` (Heydari and
Sudborough's upper bound with Cibulka's 2011 lower bound) and when
`n = 1 (mod 4)` (Jäger and Oijid, arXiv 2601.09447), which is close to
`2n - 3` only for small `n`. The best general upper bound for burnt stacks is
still Cohen and Blum's `2n - 2` (1995), sharpened to `2n - 6` for `n >= 16`
once `g(16) = 26` was computed.

## 5. The trade-off a Hunter-type record must meet

Hunter's route forms the free pairs first and then sorts the resulting signed
blocks. Write `L` for the idle flips per free pair spent while forming pairs
(the unit-game debt, before gains) and `c_b` for the flips per block of the
final all-block phase. For a stack of `n` free values this gives about

```text
f <= (1 + L + c_b) n / 2.
```

With `c_b = 2` (Theorem 2.1 of `notebook/record-proof.md`, and the best
general burnt bound) a record needs `L < 3/11`, which is the unit-game
frequency statement. Any proven `c_b` below 2 would relax it to
`L < 25/11 - c_b`. Two remarks keep this honest.

- Since an unburnt stack can be sorted by any burnt algorithm, a burnt bound
  `c_b < 18/11` would beat the record outright; the pair-forming route only
  helps when `L < c_b - 1`.
- Crude counting does give a rigorous rate for a simple player, far from
  `3/11` (Proposition 5.1).

**Proposition 5.1.** Consider the player that lands a free top on its
partner, joins a block top by C3 when it can, and otherwise lifts a free
value `x` and lands it on its partner `y`, choosing `x` so that the unit
exposed by the landing is a free value whenever such an `x` exists. Its
unit-game debt is at most `(3/4) F_0 + B_0 / 4`.

*Proof.* The only idle flips are lifts: a lift cut that bonded would be the
C3 cut, which the player tries first (Lemma 2.1). Let `N` be the number of
lifts and `C` the number of landings made at a free top, so `N + C = F_0`.
By Lemma 2 of `notebook/stuck-top-lookahead.md`, lifting `x` (above `y`)
exposes the unit directly above `y`, and lifting `y` instead exposes the unit
directly below `x`; call the pair *good* if one of these is a free value.
After a lift on a good pair the next move is a landing at a free top, so the
lifts made while a good pair exists number at most `C`. If no pair is good,
the map sending each free pair to the unit directly below its upper member
is injective and lands on blocks, so there are at least as many blocks as
free pairs, `b >= f`. Since this player only ever removes blocks by joining,
`b <= B_0 + F_0 - f`, so this happens only when `f <= (F_0 + B_0)/2`, and the
lifts made from then on number at most that many. Hence
`N <= C + (F_0 + B_0)/2 = F_0 - N + (F_0 + B_0)/2`, so
`N <= (3/4) F_0 + B_0/4`, and the debt is at most `N`. QED.

## 6. Where this leaves the record

The open statement is the same in every formulation: show, for one explicit
strategy, that the configurations which cost an extra flip (stuck tops; in
the graph, single-path states with a down edge in front; in the case tree,
the `8-8c` episodes) cannot recur often. Three lines of attack look viable,
none carried out here:

1. **Exact successor graphs with history.** Abstract states that keep enough
   of the gap sequence (Section 3) for transitions to be deterministic, and
   bound the mean cost of every reachable cycle. The repository's quotient
   failed because it forgot completion bonds; the gap sequence is a complete
   description of the single-path part.
2. **Randomised choices.** At a stuck top the player has many equally cheap
   resolutions (which free value to lift; which orientation to attach). If
   the choice is random, the adversary cannot align the parities of
   Section 2 with it, and an expected-cost bound suffices for an upper bound
   on `f(n)`.
3. **Complementary strategies.** Every hard stack found so far was hard for
   one player and easy for the others. A proof that two strategies never
   both lose on the same stack would give the record by taking the better
   play.

## 7. A further round of attempts (no new bound)

Three more attempts, each pursued by hand, and where each one stops.

**Randomised choices do not help by themselves.** At a stuck top the player
can lift any free value. By Lemma 2 of `notebook/stuck-top-lookahead.md` the
value exposed after lifting `x` and landing it on its partner `y` is `y`'s
neighbour on `x`'s side, so at most `2b` of the `2f` choices expose a block
of the original stack. But the landing creates a block of its own, `[x y]`,
and the adversary can place partners so that the walk returns to it at
once: with `a, y, c` consecutive in the stack, `a` and `c` partners, lifting
`y`'s partner lands on `y`, exposes `a`, lands `a` on `c` and exposes the new
block `[x y]`. If every free value sits in such a sandwich, every choice
returns to a block top within two or three pairs, whatever the random
choice. Whether that block top is stuck depends on its value neighbours,
which the adversary also places. A randomised argument would have to use
more than the choice of the lifted value.

**The exact cost of the block arrangement as a potential moves the problem,
it does not remove it.** Let `Phi` be the least number of flips that sorts
the blocks of the current position, ignoring free values (a burnt-pancake
distance). One flip changes `Phi` by at most 1, and at a block top any flip
of the block sequence can be realised by a cut placed anywhere in the gap
below the chosen block. So every flip made at a block top can be chosen to
lower `Phi` by 1, and then it costs nothing in total: stuck tops become
free. The cost moves into the landings: a landing reverses every block above
its target, which may raise `Phi`, and inserts a new block, which may raise
it again. Bounding the average rise per landing is as hard as bounding
burnt-pancake distances, the open problem of Section 4.

**Chains of blocks facing away from each other are profitable when they are
gathered.** If the top `m` units are blocks forming such a chain (the pattern
`-1, -2, ..., -m` of Theorem 2.1), the rest of the stack can serve as the
plate of a burnt-pancake instance, and Cohen and Blum's algorithm for `-I_m`
(about `23m/14 + c` flips, unconditional for that stack) merges the chain
without touching anything below. Against the potential's 2 per block this is
a gain of about `5m/14 - c - 2`. So the cascades of the variants that join
chains one link at a time (section 6 of the look-ahead note) are an artefact
of their play: the same chains, when they sit together at the top as in the
endgames found, could have been merged at a profit. Scattered chains, the
common case during the pair-forming phase, get no such help.

All three attempts end at the same place as Section 6: what is missing is an
argument about how often an adversarially placed structure can come back
under the player's own reversals.
