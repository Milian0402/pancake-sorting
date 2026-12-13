# Issue #20: the optimal coefficient map and the strongest proof versions

## Status

The universal pancake bound is **not proved**. This note does something more
specific: it identifies the absolute coefficient floor, derives the complete
one-parameter coefficient ladder around the issue-#20 potential, proves the
unique debt price of the optimal cell, and strengthens the exact `15/14` route
with the largest length reserve compatible with the same envelope.

The strongest resulting candidate is

```text
Phi_max = P_15 + 15 X - 176 Q,
```

where `X` is distributed block-length excess and the retained `Q` is a
fixed-origin anchored maximum packing of certified interior 14-label tickets on
the Amano family. It excludes tickets containing labels `1` and `n`, so it is
not target-rotation invariant. It still needs arbitrary-state dispatch. No
record claim follows from this note alone.

## 1. The absolute speed limit

The Heydari-Sudborough family supplies the known asymptotic lower-bound
coefficient `15/14`. Amano's construction sorts that family in
`15n/14 + O(1)` flips. Therefore a universal linear coefficient below `15/14`
is impossible, while `15/14` is the unique fastest target currently compatible
with the lower bound.

This immediately separates two questions:

1. **speed:** the best possible coefficient is `15/14`;
2. **proof architecture:** which potential and continuation state make that
   coefficient provable for every stack?

The rest of this note maps the second question.

## 2. A single potential family containing the natural coefficient ladder

For a real or integer parameter `a>1`, define

```text
P_a = a S + 2a B + 2 - H - 3 BB - (a+2) T + 5 E + (2a+1) U.     (1)
```

Charge `a-1` units per prefix reversal.

The issue-#20 candidate is exactly the endpoint `a=15`:

```text
P_15 = 15S + 30B + 2 - H - 3BB - 17T + 5E + 31U.
```

Put `M=S+2B`. Since every nonsingleton run has at least two pancakes,

```text
M <= n.                                                          (2)
```

The correction term in `(1)` is at most `2a+3`. If `U=1`, this value is
attained and every other correction feature vanishes. If `U=0`, the correction
is at most two; in particular, `E=1` forces `T=2`, making the endpoint
contribution negative. Hence

```text
P_a <= a n + 2a + 3.                                             (3)
```

A terminal cyclic run has `S=0`, `B=1`, `T=2`, and all other correction
features zero, so

```text
P_a(terminal) = -2                                               (4)
```

for every `a`.

If universal paying coverage and termination held, `(3)` and `(4)` would give

```text
F <= a/(a-1) n + O(1).                                           (5)
```

Because the coefficient cannot be below `15/14`, `(5)` forces

```text
a <= 15.                                                         (6)
```

Thus `a=15` is not merely one convenient choice. It is the fastest endpoint of
this entire natural family.

## 3. The canonical coefficient and repair-density ladder

The five most relevant endpoints are

| `a` | coefficient | slack on one optimal 14-progress cell | normalized repair capacity |
|---:|---:|---:|---:|
| 15 | `15/14` | 0 | 0 |
| 14 | `14/13` | 1 | `1/13` flip per cell |
| 13 | `13/12` | 2 | `1/6` flip per cell |
| 12 | `12/11` | 3 | `3/11` flip per cell |
| 11 | `11/10` | 4 | `2/5` flip per cell |

The identity behind the table is

```text
14a - 15(a-1) = 15-a.                                           (7)
```

Equivalently,

```text
a/(a-1) - 15/14 = (15-a) / (14(a-1)).                           (8)
```

Suppose an execution consists asymptotically of optimal 15-flip,
14-progress cells, plus `rho` extra unpriced flips per cell. Its coefficient is

```text
15/14 + rho/14.                                                  (9)
```

The `a`-version permits exactly

```text
rho <= (15-a)/(a-1).                                             (10)
```

This makes the fallback hierarchy precise:

- `14/13` is the first canonical fallback and permits one repair flip per
  thirteen optimal cells;
- `13/12` permits one per six;
- `12/11` permits three per eleven;
- `11/10` permits two per five.

This is a theorem about allowable recurrent repair density, not a probability
or a finite-search extrapolation.

## 4. Native equality cells at every rung

For a correction-neutral zero-slack segment under `P_a`, let `G` be its drop in
`M` and `d` its flip count. Then

```text
a G = (a-1) d.                                                   (11)
```

Since consecutive integers are coprime,

```text
d = a t,
G = (a-1)t.                                                      (12)
```

The primitive native equality cell therefore has

```text
flips = a,
progress = a-1.                                                  (13)
```

If it returns with the same block count and uses no pure split, it has exactly
one run-neutral flip and `a-1` productive joins. Thus the guarded charging
obligation changes continuously with the coefficient:

```text
15/14: fourteen joins per restart,
14/13: thirteen joins per restart,
13/12: twelve joins per restart,
12/11: eleven joins per restart,
11/10: ten joins per restart.
```

A slower version can therefore be pursued either by spending slack around the
existing Amano cell or by discovering a shorter native equality cell.

## 5. The Amano cell fixes the ticket price

A generic Amano build has

```text
Delta S  = -14,
Delta B  = +2,
Delta BB = +2,
```

and all other correction features unchanged. Under `P_a`, its drop and surplus
are

```text
P_a-drop = 10a + 6,
build surplus = 19 - 3a.                                        (14)
```

A generic two-flip discharge has

```text
Delta B  = -2,
Delta BB = -2,
```

and therefore

```text
P_a-drop = 4a - 6,
discharge surplus = 2a - 4.                                     (15)
```

The combined 15-flip cell has surplus

```text
15-a,                                                            (16)
```

matching `(7)`.

Now let a ticket counter increase by one on a build and decrease by one on a
discharge, and subtract ticket weight `w` from the potential. Both halves pay
exactly when

```text
3a - 19 <= w <= 2a - 4.                                         (17)
```

The interval width is

```text
(2a-4) - (3a-19) = 15-a.                                        (18)
```

Consequences:

- at `a=15`, `w=26` is **forced**;
- at `a=14`, `23 <= w <= 24`;
- at `a=13`, `20 <= w <= 22`.

The max-min balanced choice is

```text
w_bal = (5a-23)/2,                                               (19)
```

leaving `(15-a)/2` surplus on each half. Rational weights are harmless; multiply
the complete potential by two when an integer certificate is desired.

## 6. The maximal distributed-excess reserve

The original potential uses only the lower bound of two pancakes per block. The
unused length information can be added without changing the leading envelope.

Let the nonsingleton maximal runs have lengths `ell_1,...,ell_B`. Define

```text
X = sum_i (ell_i-2) - max_i (ell_i-2),                            (20)
```

with `X=0` when `B<=1`. Thus `X` is the total excess length outside a longest
block.

Since

```text
sum_i (ell_i-2) = n - (S+2B) = n-M,
```

we have

```text
0 <= X <= n-M,                                                    (21)
```

and `X=0` at a terminal one-run state.

For `0<=lambda<=a`, define

```text
P_(a,lambda) = P_a + lambda X.                                  (22)
```

Then

```text
P_(a,lambda)
 <= aM + lambda(n-M) + 2a+3
 <= an + 2a+3,                                                    (23)
```

and the terminal value remains `-2`. Therefore every `lambda` in this range
preserves the same coefficient `a/(a-1)`.

The endpoint `lambda=a` is maximal: a larger coefficient would exceed the
available `an` envelope on suitable length distributions.

## 7. Length reserve and Amano tickets are exactly compatible

On the recurrent part of Amano's family, a generic build increases `X` by ten
and a discharge decreases `X` by ten. The first generic build increases `X` by
nine and belongs to the bounded entry package.

For

```text
Phi_(a,lambda,w) = P_a + lambda X - w Q,                          (24)
```

where `Q` changes by `+1` on a build and `-1` on a discharge, the recurrent
conditions become

```text
3a - 19 + 10lambda <= w <= 2a - 4 + 10lambda.                    (25)
```

The interval width is still `15-a`. Distributed length awareness costs no
recurrent slack; it merely shifts the required ticket price.

The balanced weight is

```text
w_bal = 10lambda + (5a-23)/2.                                   (26)
```

At the exact fastest endpoint `a=15`, the weight is unique:

```text
w = 26 + 10lambda.                                               (27)
```

Choosing the maximal reserve `lambda=15` gives the strongest exact member:

```text
Phi_max = P_15 + 15X - 176Q.                                    (28)
```

The first generic build has fifteen units of extra surplus; every later build
and every discharge pays exactly. Physical custody is proved by the generic
FIFO word identity only when another batch follows. The last `k=m-2` cell is
closed separately by exact full-state factorizations for both values of
`m mod 4`, followed by parity-specific suffix identities. Thus the retained
Amano family has no unproved final-layer step.

## 8. Replace FIFO history by maximum ticket packing

A fixed queue is stronger than the energy argument requires. Let a certified
ticket consist of

- a target interval of fourteen labels;
- an allowed stored geometry, such as one exact 14-run or exact 6- and 8-runs;
- guard data proving that no counted run contains labels outside the interval.

For a state `pi` with the fixed target origin used by the Amano construction,
let `Q*(pi)` be the maximum total weight of a pairwise label-disjoint collection
of certified tickets that excludes the boundary anchors `1` and `n`. This is a
state function for that fixed labeling, but it is not target-rotation invariant.
Define

```text
Phi*(pi) = P_a(pi) + lambda X(pi) - Q*(pi).                       (29)
```

### Maximum-packing exchange lemma

Suppose a transition of `d` flips has ordinary drop `D` under
`P_a+lambda X`.

- A build pays if it preserves an optimal packing and adds fresh tickets of
  total weight at least `(a-1)d-D`.
- A discharge pays if it consumes tickets from some optimal packing and the
  surviving packing loses weight at most `D-(a-1)d`.

Proof: compare the selected optimal packing before the transition with the
explicit surviving or augmented packing afterward. The maximum afterward is at
least the weight of that explicit packing, so the augmented potential drop is
large enough.

This removes any need for FIFO order in the energy calculation. Physical
custody is still needed to replay the flips, but the dispatcher may choose any
certified item participating in an optimal exchange. Multiple ticket types with
different weights can coexist in the same maximum-weight packing.

The retained verifier reconstructs the exact Amano ticket peak using this
fixed-origin anchored maximum packing, while rejecting the two fixed boundary
cells. The independent FIFO verifier also asserts both parity-final full-state
factorizations and their sorting suffixes. Extending either result beyond the
retained family requires a separate audit of the anchor choice and every
build/discharge transition.

## 9. The all-block phase is a signed pancake problem

When `S=0`, contract every maximal target interval to one signed atom. Prefix
reversal at run boundaries is exactly a burnt-prefix reversal on those atoms.
Sorting the signed atoms to the identity is sufficient to reach one cyclic run.
The classical general burnt-pancake algorithm therefore gives a macro of at
most

```text
2B-2 flips.                                                       (30)
```

For an all-block state with `B>=2`,

```text
P_a = (2a-3)B + 6 - 2a - H.                                     (31)
```

Adding `lambda X`, the difference between the cost of `(30)` and the available
endpoint budget is exactly

```text
B + H - 6 - lambda X                                             (32)
```

in potential units. This identity is independent of `a`.

Hence the full burnt-pancake macro pays whenever

```text
lambda X >= B + H - 6.                                           (33)
```

At `a=lambda=15`, every length-rich all-block stack is discharged immediately
by `(30)` under the **ordinary** potential `P_15+15X`. This does not by itself
prove payment under `Phi_max`: a state with `Q>0` also has to discharge or
preserve its ticket packing. The only residual states for this ticket-free
endpoint calculation are extremely domino-rich.

## 10. A rigorous domino-density dichotomy

Let `D` be the number of length-two blocks. Every non-domino block outside a
longest block contributes at least one to `X`, so

```text
X >= B-D-1.                                                       (34)
```

If `(33)` fails at `lambda=15`, then using `H<=B-1` gives

```text
D > (13B-8)/15.                                                  (35)
```

Thus more than approximately `86.7%` of the blocks are dominoes.

If the cyclic target order contains no seven consecutive domino blocks, every
run of dominoes has length at most six. Non-domino blocks separate these runs,
so

```text
D <= 6(B-D) <= 6B/7.                                             (36)
```

For `B>=56`, `(35)` and `(36)` contradict each other. Therefore:

### All-block dichotomy

For every all-block state with at least 56 maximal runs, either

1. the classical `2B-2` signed-pancake macro pays under `P_15+15X`; or
2. the cyclic target order contains seven consecutive domino blocks.

This is an arbitrary-size theorem for the ordinary potential. It is a
`Phi_max` theorem only when `Q=0`, or when the macro is augmented with a
separately proved packing exchange that accounts for every lost ticket. Thus it
forces a dense-domino structure in the ticket-free residual, but the next
section shows that the original bounded extraction proposal is false.

## 11. Refuted isolated extraction versions

The same counting argument works with `k` consecutive dominoes. If no such
chain exists, then

```text
D <= (k-1)(B-D).
```

Combining this with `(35)` gave the following conditional finite thresholds:

| proposed spectator-stable extraction | sufficient large-`B` threshold | required flip target |
|---|---:|---:|
| 5 consecutive dominoes | `B>=8` | 7 flips |
| 6 consecutive dominoes | `B>=16` | 9 flips |
| 7 consecutive dominoes | `B>=56` | 11 flips |

The threshold formula is

```text
B >= ceil(8k/(15-2k)),                                           (37)
```

for `k=5,6,7`.

A hypothetical spectator-stable macro that consolidates `k` consecutive dominoes in
`2k-3` flips is compatible with the worst internal hard-link loss. Its minimum
raw issue-#20 surplus before boundary effects is

```text
26(k-1) - 14(2k-3) = 16-2k,                                    (38)
```

namely six, four and two units for `k=5,6,7`.

However, exact signed-prefix BFS with one opaque spectator gives worst
distances `9`, `11`, and `13`, respectively. Therefore all three required
targets are false. The threshold calculation remains useful only as a record of
why those targets were considered; it is not a remaining proof route.

Any replacement must use an external anchor, merge spectator material, cut
through non-owned material, or act on a larger breakpoint component. The
breakpoint-simple theorem and simple top-prefix theorem pursue the last route.

## 12. Best possible versions, ranked

### Version A: maximal exact candidate

```text
a=15,
lambda=15,
w=176,
coefficient=15/14.
```

Strengths:

- absolute optimal coefficient;
- maximal use of block-length slack;
- state-derived ticket energy;
- ticket-free all-block residual forced to high domino density.

Cost:

- zero recurrent repair allowance;
- every ticket exchange and extraction branch must pay exactly.

### Version B: simpler exact candidate

```text
a=15,
lambda=0,
w=26.
```

Strengths:

- smallest feature set and ticket value;
- exact Amano accounting already established.

Cost:

- no length reserve;
- substantially larger all-block hard core.

### Version C: canonical near-optimal fallback

```text
a=14,
coefficient=14/13.
```

The balanced ticket weight is

```text
w = 10lambda + 47/2,
```

and each build and discharge retains half a unit of scaled slack. Across
optimal cells this version can absorb one repair flip per thirteen cells. It is
the mathematically closest slower coefficient and should be the first fallback
if exact dispatch requires sparse resets.

### Version D: robust fallback

```text
a=13,
coefficient=13/12,
w_bal=10lambda+21.
```

Each half-cell has one unit of slack, and one repair flip per six optimal cells
is affordable.

### Versions E and F

`12/11` and `11/10` permit progressively denser repairs. The repository has a
rigorous obstruction to one simpler `12/11` potential and substantial finite
evidence for a different `11/10` candidate. Those results do not automatically
settle the `P_a+lambda X-Q` family; each version needs its own falsification
pass.

## 13. Exact remaining theorem for the fastest route

The strongest current route is now:

> Every reduced nonterminal stack either admits a `Phi_max`-paying
> rank-decreasing macro, performs an optimal ticket-packing exchange, or reaches
> an all-block state whose remaining ticket debt is discharged and whose
> non-simple breakpoint contraction admits a paying rank decrease.

This separates into four smallest obligations:

1. **mixed dispatch:** create a fresh 14-label ticket without destroying the
   selected optimal packing;
2. **ticket exchange:** consume a certified ticket while retaining an optimal
   or near-optimal surviving packing;
3. **non-simple all-block macro:** split or orient a long breakpoint cycle when
   no simple top target interval of six or more runs is available;
4. **termination:** give a rank independent of potential accounting.

The simple contraction class and simple top intervals are closed under the
original potential. The remaining all-block work must combine the non-simple
cycle macro with explicit `Q` preservation or discharge before it becomes a
`Phi_max` result.

## 14. Reproduction

```sh
python3 src/verify_issue20_version_map.py \
  --max-n 8 \
  --max-amano-blocks 20 \
  --max-all-blocks 100 \
  --json-out data/issue20_version_map.json

python3 -m pytest -q tests/test_issue20_version_map.py
```

The checker independently verifies the envelope, terminal value, coefficient
lattice, Amano `X` deltas, ticket-weight interval, anchored maximum packing,
ticket-free all-block shortfall identity, historical extraction thresholds,
and the exact ticket-guard counterexample.
