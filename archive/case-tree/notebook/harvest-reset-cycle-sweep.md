# Harvest-reset sweep: a finite 13/8 target inside the audited macro corpus

2026-08-18. Pure mathematics and design only. No
solver run or new pancake bound is reported here.

## Verdict first

The best concrete conclusion of this sweep is not the earlier six-harvest
`49/30` sketch and not black-box compilation of the cap-4 positional game.
There is a smaller target already visible in the audited 2009 macro vectors.

The published corpus contains 184 macros with vector

```text
(Delta B, Delta S, F) = (0, -4, 6).
```

Call this class `S4`. Arithmetically, one `S4` round preserves the number of
blocks, consumes four singleton runs, and spends six flips. If two sound `S4`
rounds can be linked with at most one physical repair flip, the composite has

```text
(Delta B, Delta S, F) = (0, -8, 13),
```

and therefore pays exactly at `13/8`:

```text
13 * 8 - 8 * 13 = 0.
```

It is strictly better than the current record:

```text
18 * 8 - 11 * 13 = 1.
```

This is a finite semantic question over 184 audited sequence templates and a
small interface language:

> Is there a universally closed stock-mode controller in which every recurrent
> two harvest rounds require at most one physical repair flip?

The controller need not make one macro self-succeed. A two-mode or longer mode
cycle is sufficient. This removes the most brittle requirement in the previous
stock-cycle sketches.

The result is still conditional. A macro vector is not a recurrent action, and
no `13/8` claim counts until the complete option controller is independently
expanded and concretely replayed.

## 1. The accounting coordinate that exposes the target

Write a never-break macro vector as

```text
v = (Delta B, Delta S, F),
```

where `B` is the number of nonsingleton maximal runs, `S` the number of
singleton maximal runs, and `F` the number of flips. For a block-neutral
composite, let

```text
K = -Delta S,
```

so `K` singleton runs are absorbed while the block count returns to its entry
value.

At the standing record, the composite surplus is

```text
J = 18 K - 11 F.
```

The block term cancels because `Delta B = 0`. Hence

```text
J > 0    iff    F/K < 18/11.
```

A nonmerging repair flip consumes eleven units of `J`. This makes the true
question a reset-density question rather than an exact-self-loop question.

### Reset-density lemma

Suppose a recurrent controller performs `m` block-neutral harvest rounds. Round
`i` consumes `K_i` singleton runs in `F_i` flips. Between and around those
rounds it uses `r` additional physical repair flips and any number of logical
zero-flip actions certified by a separate terminating rank. If the controller
returns to its entry mode, then the cycle consumes

```text
K = sum_i K_i
```

singletons in

```text
F = sum_i F_i + r
```

physical flips. Its record surplus is

```text
J_cycle = sum_i (18 K_i - 11 F_i) - 11 r.
```

If every recurrent controller cycle has `J_cycle > 0`, finite transients can be
absorbed into an `O(1)` credit and the asymptotic coefficient is strictly below
`18/11`. If a chosen target `(A,c)` gives

```text
A K - c F >= 0
```

on every recurrent cycle, the same finite-credit argument proves coefficient
`A/c`, provided entry coverage, semantic closure, and termination are verified.

This is ordinary energy-game telescoping. The only new step is choosing
singleton consumption and physical repair density as the coordinates in which
the record margin is visible.

## 2. The audited vector sweep

The structural census in `data/champion_analysis.md` lists the following common
vectors. Counts are counts of archived leaves, not recurrence frequencies.

```text
name   vector (Delta B, Delta S, F)   archived leaves
P1     ( 1, -5,  6)                  250
T      (-1, -2,  5)                  112
Q      (-1, -3,  7)                  570
U      (-1, -5, 10)                  273
S4     ( 0, -4,  6)                  184
S5     ( 0, -5,  8)                  187
```

Block-neutral rounds arise either directly or by balancing one block-creating
macro with one block-consuming macro.

| candidate round | total vector | `K` | `F` | base rate | record surplus `J` |
| --- | --- | ---: | ---: | ---: | ---: |
| `S4` | `(0,-4,6)` | 4 | 6 | `3/2` | 6 |
| `P1 + T` | `(0,-7,11)` | 7 | 11 | `11/7` | 5 |
| `S5` | `(0,-5,8)` | 5 | 8 | `8/5` | 2 |
| `P1 + U` | `(0,-10,16)` | 10 | 16 | `8/5` | 4 |
| `P1 + Q` | `(0,-8,13)` | 8 | 13 | `13/8` | 1 |

This table does not compose the macros semantically. It tells us exactly how
much mode-repair taxation each candidate can tolerate.

### One-repair thresholds

For `m` identical rounds and one repair flip, strict record improvement needs

```text
m J_round > 11.
```

The first winning batches are:

| round class | rounds | one-repair composite | coefficient | record surplus |
| --- | ---: | --- | ---: | ---: |
| `S4` | 2 | 8 singleton runs in 13 flips | `13/8` | 1 |
| `P1 + T` | 3 | 21 singleton runs in 34 flips | `34/21` | 4 |
| `S5` | 6 | 30 singleton runs in 49 flips | `49/30` | 1 |
| `P1 + U` | 3 | 30 singleton runs in 49 flips | `49/30` | 1 |
| `P1 + Q` | 12 | 96 singleton runs in 157 flips | `157/96` | 1 |

Thus `P1 + Q` is not useless if it drifts in mode, but it is fragile: one
repair must last twelve rounds. `S4` is the decisive class because one repair
need last only two rounds.

## 3. Why two `S4` rounds would prove 13/8

The following is the exact conditional theorem needed.

### Two-round stock-controller theorem

Assume there is a finite n-uniform controller with a finite set of stock modes
such that:

1. From every covered state with at least eight singleton runs and at least one
   block, the controller enters a recurrent phase after `O(1)` physical flips.
2. Every harvest action is a sound option with vector `(0,-4,6)`: all internal
   adversarial outcomes are retained, four singleton runs are removed, the
   total number of blocks is unchanged, and exactly six physical flips occur.
3. On every recurrent path, each pair of harvest actions contains at most one
   additional physical repair flip.
4. Logical dispatch, observation, anonymization, packing, and cleanup actions
   strictly decrease a finite zero-flip rank.
5. Every recurrent path remains inside the finite mode set and the option
   credits satisfy the primitive typed inequalities after expansion.

Then ordinary pancake sorting satisfies

```text
f(n) <= 13n/8 + O(1).
```

### Proof

Two harvests remove eight singleton runs in twelve flips. By assumption they
use at most one additional physical repair, so each recurrent pair costs at
most thirteen flips. After all but `O(1)` singleton runs have been harvested,
the remaining blocks and exceptional singleton runs can be consolidated by the
classical at-most-two-flips-per-merge procedure.

Let the initial permutation have `s` singleton runs and `b` blocks. Since every
block contains at least two pancakes,

```text
s + 2b <= n.
```

The recurrent phase plus cleanup costs at most

```text
(13/8) s + 2b + O(1).
```

Because `13/8 >= 1`,

```text
(13/8) s + 2b
    <= (13/8) s + (13/8) 2b
    <= (13/8) n.
```

The finite entry, exit, and terminal corrections contribute only `O(1)`. QED.

The theorem intentionally does not require the same physical block to survive
forever. A mode may transfer the distinguished stock role to a newly formed
block. What must persist is the verified finite interface, not ancestry prose.

## 4. The smallest compatibility graph to test

The raw 184 `S4` leaves should be compiled into attachment-aware option
interfaces. For each option `O`, retain:

- its fully refined entry state;
- every strong-matching semantic branch of its six primitive flips;
- its canonical exit states;
- branch-specific endpoint and attachment maps;
- the exact vector `(0,-4,6)` on every retained branch;
- an internal credit reconstructed by the macro-substitution lemma.

Construct a finite adversarial mode graph with two kinds of strategy action.

### Harvest edge

A harvest edge runs one verified `S4` option. It has label

```text
(K,F) = (4,6).
```

The adversary selects an exit mode from its complete outcome set.

### Repair edge

The primary repair candidate is the whole-stack flip. It is deterministic on a
fully represented stack, never cuts a run, preserves `S` and `B`, reverses
stack order and every run orientation, and has label

```text
(K,F) = (0,1).
```

Other one-flip repair actions may be admitted only through ordinary reveal
semantics with every outcome retained.

### Winning finite object

A sufficient certificate is a policy closure in which every recurrent cycle
has

```text
number of repair edges <= number of harvest edges / 2.
```

The smallest witness has the form

```text
mode a --S4 option--> mode b
       --0 or 1 repair-->
mode c --S4 option--> mode a,
```

with at most one repair across the two transitions. Longer mode cycles are just
as valid if the same density inequality holds.

This is a mean-payoff game over a finite option library. It is dramatically
smaller than asking the full reveal solver to rediscover six-flip historical
maneuvers from primitive actions at every state.

## 5. Reversal-paired search

The most concrete first pass is a reversal-pair test.

For each compiled `S4` option `O_i`, compute two compatibility relations:

```text
zero-repair(i,j): every exit of O_i entails the entry of O_j
one-repair(i,j):  after a whole-stack flip, every exit of O_i entails
                  the entry of O_j
```

Entailment must use the full attachment-aware strong-matching relation:
injective endpoint placement, target-edge preservation, positional order,
orientation, exact direct attachments, positive-gap classes, and spectator
transport.

A pair `(i,j)` closes `13/8` if the adversarial closure can alternate the two
options and, across the two mode transitions, at most one transition requires
a repair. A raw string reversal, shape match, or optimistic leaf-to-leaf match
does not count.

If no pair closes, compute the minimum repair mean of the complete finite mode
game. The target is

```text
repair mean <= 1/2 per S4 harvest.
```

A negative result is useful: it would precisely measure how much interface
information or which new action is missing.

## 6. Why this supersedes the six-P1 sketch

The earlier `49/30` route used six P1-quality harvests to accumulate enough
record surplus to pay one shared reset. Its arithmetic was correct, but the
semantic object was diffuse: P1 creates an extra block and relies on a later
consolidation to restore stock balance.

`S4` already has net block change zero. Its vector says the entire create,
transport, and consolidate episode has been completed inside six flips. Two
such rounds finance one repair exactly at `13/8`. The finite search target is
therefore:

```text
184 audited templates
x attachment-aware exits
x a tiny stock-mode quotient,
```

not an unbounded parking-chain theorem and not a blind cap increase.

The `P1 + T` route remains the best fallback. Three balanced rounds plus one
repair yield `34/21`, which is faster than `13/8`, but it requires semantic
composition of two different macro classes before the mode graph is even
formed. `S4` has fewer moving pieces.

## 7. Hostile-referee attack

The construction has not survived verification yet. The following are the
likely kill points.

### 7.1 Vector balance is not a stock interface

`Delta B = 0` does not identify a persistent block. An `S4` macro may consume
several input blocks and create the same number of unrelated output blocks. A
new stock role may be chosen, but the exit must expose all facts required by
the next entry. Counting blocks alone proves nothing.

### 7.2 Leaf selection can hide an oracle

The strategy cannot choose one of 184 leaves using facts absent from its outer
state. The audited dispatch split must be run as an adversarial refinement, or
the source state must already entail the leaf precondition. Exposing leaves as
184 independent strategy actions is unsound.

### 7.3 Archived determinism may disappear under richer context

Extra named spectators can create coincidence, unexpected merge, gap-empty,
and spanning-closure branches during a scripted flip. Each branch must continue
soundly or exit to the outer game with its true vector. The historical string
trajectory is only one branch of the semantic option.

### 7.4 A whole-stack flip is not automatically a mode repair

It deterministically reverses the physical stack, but it may turn a required
near-end into a far-end, invert attachment roles, or move the stock away from
the top anchor. `one-repair(i,j)` must be semantic entailment, not visual mirror
similarity.

### 7.5 Direct attachment is essential

The coverage audit already showed that `A B` and `A _ B` cannot be conflated.
A stock promise usually depends on which run is exposed after the next cut.
Possibly-empty underscores are too coarse for the compatibility graph.

### 7.6 Credits cannot manufacture recurrence

A bounded credit can bridge temporary debt inside a verified finite mode graph.
It cannot make an unavailable macro available, select a hidden leaf, or pay a
positive-density excess of repair flips. If the minimum adversarial repair mean
is greater than `1/2`, this `13/8` route is dead at the compiled interface.

### 7.7 The line/cycle boundary remains

The unique star leaf is induction and is irrelevant to the 184 ordinary `S4`
macros unless dispatch reaches it. Any full controller using the published line
proof still needs a typed induction rule or a separate cyclic closure. The
stock-mode test alone is not root coverage.

### 7.8 Small-n model checking is necessary but not sufficient

Concrete replay through small `n` can catch missing outcomes and bad ancestry,
but n-uniform validity comes from the symbolic strong-matching proof. A clean
small-n run cannot repair an unsound gap quotient.

## 8. Exact implementation artifact, when the running lanes are free

The next lightweight program should not search flips. It should parse and
classify existing verified trajectories.

1. Parse all archived macros and select exactly the `(0,-4,6)` class.
2. Track run ancestry and endpoint orientation through every primitive flip and
   contraction.
3. Translate initial and final states into the fine attachment-aware reveal
   language.
4. Generate zero-repair and whole-reversal compatibility candidates by a fast
   optimistic matcher.
5. Independently replay each candidate with the option verifier, carrying all
   spectators and all off-script outcomes.
6. Build the adversarial mode game and solve the minimum repair mean.
7. For any policy at or below `1/2`, emit the expanded primitive certificate,
   then run the independent symbolic verifier and concrete model checker.

The optimistic compatibility graph is discovery only. The expanded primitive
certificate is the proof object.

## 9. Honest conclusion

This sweep does not establish a new upper bound. It does identify a materially
smaller and more fault-tolerant theorem target than the prior plans:

```text
two audited S4 harvest rounds
+ at most one verified repair flip
= eight singleton runs in thirteen flips
= 13/8.
```

The route can fail cleanly through a repair mean above `1/2`, unavailable leaf
facts, or loss of attachment under strong matching. Those are finite,
inspectable failure modes.

Subjective judgments, not statistical estimates:

- at least one optimistic reversal-compatible pair among the 184 templates:
  45%;
- a pair surviving full option semantics: 15%;
- some finite controller using `S4`, `P1+T`, or `S5` beating `18/11`: 30%;
- exact `13/8` from the historical macro corpus without a genuinely new
  primitive maneuver: 12%.

The right immediate target is the `S4` compatibility game. It either produces
a short machine-checkable `13/8` controller or tells us exactly which one-flip
repair or interface fact is missing.