# The P2 anchor tax and the two-stock parity target

Branch `agent/ready-p2-density`, 2026-08-19. Pure mathematics and design. No
new pancake bound is claimed in this note.

## Verdict first

The remaining record obstruction inside the audited 2009 architecture can be
stated more sharply than `2P1+P2`.

Use the candidate weights

```text
(A,B,c) = (13,17,8),
```

where `A` prices a singleton run, `B` a nonsingleton run and `c` one prefix
reversal. Then the three recurrent vectors that matter have scores

```text
P1 = (Delta B, Delta S, F) = ( 1,-5,6):  5A - B - 6c = 0,
Q  =                         (-1,-3,7):  3A + B - 7c = 0,
P2 =                         (-2,-1,6):  A + 2B - 6c = -1.
```

Thus the whole record gap has collapsed to one integer unit on each ordinary
six-flip P2 consolidation. P1 and the dominant seven-flip near-tight family Q
already pay exactly at `13/8` under these weights. The common strict-surplus
vectors also remain nonnegative:

```text
(-1,-5,10): 5A+B-10c = 2,
( 0,-4, 6): 4A-6c    = 4,
( 0,-5, 8): 5A-8c    = 1,
(-1,-2, 5): 2A+B-5c = 3.
```

This does not prove that all 31 archived vectors pay; the complete exact sweep
remains a verifier obligation. It does identify the unique binding physical
question:

> Can the final nonmerging anchor flip of P2 be removed, shared, or represented
> by a sound finite stock mode often enough to pay one unit per P2?

Two concrete P2 leaves already show the mechanism. In the object calculus their
three required contractions occur before the historical anchored interface is
restored. The apparent five-flip replacement is therefore better understood as
one of two possibilities:

1. a genuinely shorter P2 option with a usable exit; or
2. a raw P2 contraction followed by one pure anchor/parking flip.

The distinction is essential. Counting the contractions and dropping the last
flip is unsound unless the raw exit is itself covered by the next controller
state.

## 1. Exact arithmetic reduction

Write an archived leaf as

```text
x = -Delta S,
y = -Delta B,
F = flips,
```

and let its published integer slack be

```text
L = 18x + 24y - 11F.
```

Its slack at `(13,17,8)` is

```text
C = 13x + 17y - 8F.
```

Eliminating `F` gives the exact transform

```text
11C = 8L - x - 5y.                    (1)
```

Equation (1) is a useful complete-corpus referee. It proves immediately:

- P1 has `L=0,(x,y)=(5,-1)`, hence `C=0`;
- P2 has `L=0,(x,y)=(1,2)`, hence `C=-1`;
- Q has `L=1,(x,y)=(3,1)`, hence `C=0`.

Any archived vector with `8L >= x+5y` pays. Consequently a full arithmetic
sweep can isolate every exception without replaying paths. Path replay is still
required for any replacement.

A five-flip P2 with the same count vector has

```text
A + 2B - 5c = 7,
```

so one such event carries seven units of surplus. Relative to the ordinary P2
it improves the ledger by eight units. Therefore one verified five-flip P2 per
eight ordinary P2 deficits is already enough for nonnegative mean score at
`13/8`, before using any other surplus leaves.

This is weaker and more realistic than requiring every P2 to cost five.

## 2. Raw P2 versus anchored P2

A raw P2 state records only that the three physical contractions have occurred:

```text
one singleton absorbed,
two blocks eliminated,
three merging flips completed.
```

An anchored P2 state additionally records the interface needed by the next
compound dispatch, for example:

- a named singleton or block end at stack top;
- the unused target edge that drives the next chase;
- the direct/positive-gap attachment of that target;
- the orientation of the surviving stock blocks;
- a canonical top frame expected by the case-1 controller.

A pure anchor flip can change none of `S` or `B` and still be indispensable.
The archive scores the anchored option, not merely the raw contractions.

### Anchor-tax lemma

Let `R` be a raw P2 exit and `A(R)` an anchored exit obtained from `R` by one
nonmerging prefix reversal. If a finite controller covers every `R` directly,
with the same physical state and all hidden-gap branches retained, then the
anchor reversal can be deleted and P2 costs one fewer flip. If only `A(R)` is
covered, the reversal is a real recurrent tax and cannot be removed by a scalar
credit.

Proof: in the first case substitute the raw exit state for the anchored leaf and
compose the following option. The primitive inequalities telescope with one
less flip. In the second case, omitting the reversal leaves the matching set of
the next state unproved. A credit prices an available transition; it cannot
make an unavailable transition legal. QED.

This separates the two tasks that earlier searches conflated:

1. find a shorter contraction sequence;
2. prove closure of its raw exit.

The second is now the principal theorem obligation.

## 3. The two-stock parity route

The binding batch creates exactly the resources needed to pay the tax.

Two P1 rounds have total vector

```text
2P1 = (2,-10,12).
```

They create two net blocks. Call physical descendants of those two net block
increments the two **stocks**. A P2 round then has vector `(-2,-1,6)` and can
consume the two stocks while absorbing one further singleton.

The historical batch is

```text
2P1 + P2 = (0,-11,18).
```

There are two equivalent winning targets:

```text
(a) two ordinary P1s + one five-flip anchored P2 = 17 flips;
(b) two ordinary P1s + one steering flip + one four-flip raw P2 = 17 flips.
```

Both eliminate eleven singleton runs with no net block change. Repeated with a
finite mode controller, either gives

```text
f(n) <= 17n/11 + O(1),
```

which is strictly below `18/11`.

The four-flip raw P2 target is not arbitrary. P2 needs three merges. Four flips
mean exactly one nonmerging positioning flip across the whole consolidation.
The two created stocks carry two orientation bits. The observed fast leaves
suggest that the extra historical flip is the cost of correcting one parity
relation between the facing stock endpoints.

### Desired two-stock parity lemma

There is a finite strong-matching controller with the following contract.

1. Every P1 option designates one output stock descendant and an oriented free
   endpoint.
2. Across two consecutive P1 options, at most one additional physical steering
   flip is needed to put the two stocks in a **compatible parity** mode.
3. From every compatible mode, a four-flip P2 option performs the required one
   singleton-block and two block-block merges.
4. Every branch exits to the original finite controller mode, possibly with a
   newly designated stock pair, and all zero-flip cleanup strictly decreases a
   rank.

Then the batch costs at most seventeen flips and proves `17/11`.

The lemma is stronger than needed. A finite mean-payoff controller in which one
five-flip P2 occurs per eight P2 rounds is enough for `13/8`; the parity lemma
would give the cleaner and faster `17/11` result.

## 4. Certificate language for the lemma

A stock is not a scalar feature. It is an actual tracked maximal run with
physical ancestry.

Use a bounded role annotation

```text
Stock(run occurrence, active endpoint, parity, generation)
```

with the following semantics.

- `run occurrence` is one complete represented maximal run.
- `active endpoint` is a named oriented endpoint occurrence.
- `parity` records whether reversal history exposes the endpoint required by the
  prospective P2 target edge.
- `generation` is one of two finite roles, first-P1 stock or second-P1 stock. It
  is not an unbounded ancestry counter.

The surrounding state also records:

```text
direct attachment / positive gap,
unused declared target edges,
raw-gap-top / named-top anchor mode,
finite controller phase.
```

The verifier enforces:

1. A stock label follows the actual descendant whenever its run merges with a
   represented partner.
2. A split destroys the label unless a branch-specific rule identifies the
   unique descendant carrying the active endpoint.
3. Merging the two stocks consumes both roles and creates at most one bounded
   successor role declared by the option.
4. Anonymizing the active endpoint invalidates the stock role.
5. Every cut is at a certified boundary or is charged as an explicit split.
6. Extra spectators are transported physically; no option projects them away.
7. Every empty-gap, attached, coincidence, accidental-merge and spanning branch
   is retained.

For two stock roles and finitely many attachment modes, this remains n-uniform.
The role cannot counterfeit energy: its only value is to select a verified
physical option.

## 5. Sound batch theorem

### Theorem

Assume a finite option controller satisfies the two-stock parity lemma. Then
ordinary pancake sorting obeys

```text
f(n) <= 17n/11 + O(1).
```

### Proof

Each completed batch eliminates eleven singleton maximal runs, preserves the
number of nonsingleton runs, and uses at most seventeen prefix reversals. Repeat
while at least eleven singleton runs remain. The finite entry mode, incomplete
last batch and zero-flip cleanup contribute `O(1)` flips or bounded energy.

If the initial state has `s` singleton runs and `b` nonsingleton runs, the batch
phase costs at most

```text
(17/11)s + O(1).
```

Finish the remaining bounded singleton residue and the `b` initial block mass by
the classical at-most-two-flips-per-merge completion. Because every initial
block contains at least two pancakes,

```text
s + 2b <= n.
```

Thus

```text
(17/11)s + 2b
 <= (17/11)s + (17/11)2b
 <= (17/11)n.
```

All finite transients enter the additive constant. QED.

The theorem uses physical batch vectors, not a claim that the archived leaf
frequencies are representative.

## 6. Hostile-referee attack

### 6.1 Raw progress is not closure

Three contractions in four or five flips prove nothing if the exit is gap-topped
and the next controller requires a named top. The missing anchor can recur at
positive density and restore the old coefficient.

### 6.2 Two known fast leaves are not a parity theorem

The observed examples differ from slow siblings by one facing-end orientation,
but the full 302-leaf P2 corpus contains many additional attachments and
spectators. A relation inferred from one canonical pair is a search heuristic,
not a proof.

### 6.3 Steering may cost twice

A prefix reversal toggles every stock in its prefix. Correcting one stock can
uncorrect the other. The lemma needs a simultaneous one-flip steering theorem,
not two independent orientation fixes.

### 6.4 P2 may consume the wrong blocks

`Delta B=-2` does not identify which input blocks disappear. The designated P1
stocks must be mapped through the actual branch and shown to occupy the P2
roles. Otherwise the parity resource is fictional.

### 6.5 Empty gaps can change the script

An underscore may be empty. Direct attachment can create an early merge, change
a later cut address or collapse a spectator. Every such branch must be an
explicit favorable exit or have a verified continuation.

### 6.6 A slow recurrent self-loop kills bounded credit

If a concrete strong-matching P2 mode can repeat with six flips while returning
all stock and anchor roles unchanged, then the one-unit deficit recurs linearly.
No finite credit, parity label or potential reweighting can prove `13/8` on that
unchanged action. The controller must contain a different physical transition.

### 6.7 The remaining archived vectors must be swept

Equation (1) strongly suggests that P2 is the only deficient common vector, but
a theorem requires the complete 31-vector and 2,296-leaf arithmetic census at
`(13,17,8)`, followed by path replay for every substituted option.

## 7. Exact finite audit that decides the route

The next audit should produce one independently replayable row per P2 leaf.
For every one of the 302 P2 entries record:

```text
raw completion depth,
anchored completion depth,
raw-to-anchor final cut,
designated input stock roles,
stock parity mode,
minimum compatible-parity completion depth,
all branch-specific exits.
```

The search is finite and shallow. The proof object is not the optimistic search
output; it is the expanded option DAG under strong matching.

The decisive questions are:

1. Is every historical P2 a five-flip anchored option?
2. If not, is every P2 a four-flip raw option followed by one pure anchor flip?
3. Does a slow orientation change the stock parity so it cannot self-repeat?
4. Can two P1-created stock roles always be steered simultaneously with at most
   one physical flip?
5. Is the minimum adversarial mean P2 deficit nonpositive at `(13,17,8)`?

A positive answer to questions 2 and 4 proves `17/11` after three-layer replay.
A positive answer only to question 5 still proves `13/8`.

## 8. Current status

What is established in this note:

- the exact candidate weights `(13,17,8)`;
- the slack transform `(1)`;
- the reduction of the recurrent record gap to one unit per ordinary P2;
- the distinction between raw and anchored P2;
- the finite two-stock certificate language;
- the conditional `17/11` theorem.

What is not established:

- universal five-flip P2 closure;
- the simultaneous one-flip steering lemma;
- stock-role survival through every attachment branch;
- the complete arithmetic sweep and independent option replay.

No below-record claim follows until those obligations close. The route is now
small enough to fail or succeed for precise physical reasons: the P2 anchor tax
and the parity of two actual stock descendants.
