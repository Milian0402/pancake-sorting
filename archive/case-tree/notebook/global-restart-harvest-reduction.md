# The global restart ledger: reducing a record attack to singleton harvesting

2026-08-18. Pure mathematics and design. No solver
run and no new pancake bound are claimed here.

## Verdict first

There is a substantially smaller theorem target than “compile the entire
cap-4 positional controller.” It survives the first hostile pass.

For any never-break sorting sequence, let

- `s` be the number of singleton maximal cyclic runs in the starting state;
- `b` be the number of nonsingleton maximal cyclic runs;
- `M` be the number of merging flips;
- `R` be the number of nonmerging flips; and
- `F = M + R` be the total number of flips.

Because a never-break merge reduces the number of runs by exactly one,

```text
M = s + b - 1.
```

Measure progress against the classical two-flips-per-merge completion by

```text
H = 2M - F = M - R.                 (classical savings)
```

Then

```text
F = 2(s + b - 1) - H.               (restart ledger)
```

Since every nonsingleton run contains at least two pancakes,
`n >= s + 2b`. Consequently, a strategy satisfying

```text
H >= delta * s - O(1)
```

for every starting state proves

```text
F <= (2 - delta) n + O(1).
```

The current record `18/11` is therefore equivalent, in this never-break
framework, to extracting savings density

```text
delta = 4/11
```

from the initial singleton population. To beat the record it is enough to
prove any uniform mechanism with `delta > 4/11`. Initial blocks require no
special improvement: the classical two-flip completion charges at most one
flip per pancake already present inside them.

The audited P1 primitive is just above this threshold:

```text
P1:  consumes 5 singletons, creates 1 net block,
     M = 4, F = 6, H = 2,
     H / singletons = 2/5 > 4/11.
```

If P1 could be harvested repeatedly, with only one extra positioning flip per
six P1 executions, the resulting coefficient would be

```text
49/30 = 1.633333... < 18/11 = 1.636363...
```

by the exact margin `1/330`. Six is the first batch length for which one extra
flip can be afforded. This is now a precise alternative record route:

> construct a universally covering six-harvest controller which obtains six
> P1-equivalent gains while paying at most one additional restart across their
> boundaries.

This is not proved. The contribution of this note is the exact reduction, the
minimum batch arithmetic, and the list of ways a purported proof can fail.

## 1. Exact restart and savings identities

A stable state consists of maximal cyclic runs. A never-break flip either

1. creates one target adjacency and merges exactly two runs; or
2. creates no target adjacency and leaves the run count unchanged.

No flip increases the run count. A complete sequence from `s+b` runs to one
run therefore has exactly

```text
M = s + b - 1
```

merging flips. Writing the remaining flips as `R` gives

```text
F = s + b - 1 + R.
```

The standard strategy which spends at most one restart before every merge has
cost at most `2M`. Define the number of flips saved relative to that baseline:

```text
H = 2M - F.
```

Substitution gives both useful forms

```text
H = M - R,
F = 2(s + b - 1) - H.
```

`H` is additive under concatenation of never-break controllers. A merge-only
flip contributes `+1`; a restart contributes `-1`. It is therefore a physical
ledger, not an abstract state feature. The bounded-feature vacuity lemma from
`charging-soundness-attack.md` does not remove it: increasing `H` requires an
actual reduction in the number of physical restarts.

### Coefficient corollary

Assume a strategy guarantees `H >= delta*s - C`, where `C` is independent of
`n`. Then

```text
F <= (2-delta)s + 2b + O(1).
```

For `0 <= delta <= 1`,

```text
(2-delta)s + 2b
    <= (2-delta)(s + 2b)
    <= (2-delta)n.
```

Hence

```text
f(n) <= (2-delta)n + O(1).
```

The targets become:

| desired coefficient | required singleton savings density `delta` |
|---|---:|
| `18/11` parity | `4/11` |
| any record | `> 4/11` |
| `13/8` | `3/8` |
| `8/5` | `2/5` |
| `3/2` | `1/2` |

The direction is intentionally one-sided. A failure to obtain these savings
inside one controller class is not a lower bound on pancake sorting.

## 2. The record primitives in this ledger

The audited zero-slack primitives are:

```text
P1: (Delta b, Delta s, F) = ( 1, -5, 6)
P2: (Delta b, Delta s, F) = (-2, -1, 6).
```

For a never-break macro, the number of merges is the decrease in total runs:

```text
M = -(Delta s + Delta b).
```

Therefore

```text
P1: M = 4, R = 2, H = 2;
P2: M = 3, R = 3, H = 0.
```

The binding published recurrence is exactly

```text
2 P1 + P2:
    singleton consumption K = 11,
    net block change       = 0,
    merges M               = 11,
    flips F                = 18,
    savings H              = 4.
```

Thus the record constant is not merely reproduced algebraically:

```text
F / K = 18/11,
H / K = 4/11.
```

The P1 phases earn the four saved flips. P2 consumes the block stock and one
more singleton without earning another saving. Any successful design must do
one of three concrete things:

1. obtain P1-quality savings on a larger fraction of singleton eliminations;
2. make P2 or its replacement earn at least one saving recurrently; or
3. share positioning work across macro boundaries so fewer restarts are paid.

This restates the P1/P2 critical-cycle diagnosis without choosing a potential
weight vector.

### Record-surplus integer

For a controller segment eliminating `K` singleton runs, define

```text
J = 11H - 4K.
```

`J` is additive. It measures exact surplus over the `18/11` savings density.

```text
P1: J = 11*2 - 4*5 = +2;
P2: J = 11*0 - 4*1 = -4;
2P1 + P2: J = 0.
```

A fixed repeatable batch with `J > 0` beats the record after a classical
finish. This is the correct integer objective for a targeted macro search.
It is more informative than asking whether one isolated leaf pays at a chosen
`(A,B,c)`: it states exactly how much cross-boundary restart sharing is needed.

## 3. Why six P1 harvests are the minimum useful batch

Suppose `h` P1-equivalent harvests are executed and one additional positioning
flip is paid for the whole batch. The P1 portions consume `5h` singleton runs
and earn `2h` savings. The extra restart subtracts one saving:

```text
K_h = 5h,
H_h = 2h - 1,
J_h = 11(2h - 1) - 4(5h) = 2h - 11.
```

The induced coefficient on the singleton population is

```text
alpha_h = 2 - H_h/K_h
        = 8/5 + 1/(5h).
```

The exact thresholds are:

| harvests per extra restart `h` | coefficient `alpha_h` | record surplus `J_h` |
|---:|---:|---:|
| 5 | `41/25 = 1.64` | `-1` |
| 6 | `49/30 = 1.633333...` | `+1` |
| 7 | `57/35 = 1.628571...` | `+3` |
| 8 | `13/8 = 1.625` | `+5` relative to the record objective |
| infinity | `8/5` | positive density |

For `h=6`,

```text
18/11 - 49/30 = 1/330.
```

This is a useful severity check. Six P1s plus one shared restart win by the
smallest possible integer margin in this family. A second unpriced cleanup or
anchor flip kills the result. A verifier must therefore expose every boundary
flip; no “harmless re-anchoring” may be hidden in the macro summary.

The same result can be read against the two-flip baseline. Six P1s contain

```text
M = 24 merges,
F = 36 flips,
H = 12 savings.
```

One shared positioning flip gives `F=37`, `H=11`, and eliminates 30
singletons. A classical completion of the six resulting blocks costs at most
12 more flips, giving 49 flips for 30 singleton-origin pancakes, up to boundary
constants.

## 4. A finite theorem which would immediately beat the record

The P1 syntax is not essential. The following controller theorem is enough.

### Six-harvest lemma, desired form

There exists a finite, n-uniform, clean-accounting controller `O` such that,
from every strongly matched stable state with at least 30 singleton runs:

1. every branch is never-break;
2. every branch terminates at another stable state;
3. every branch eliminates at least 30 singleton runs;
4. every branch has classical savings `H >= 11`;
5. the live symbolic state, internal debt, and zero-flip rank are bounded
   independently of `n`.

Then

```text
f(n) <= 49n/30 + O(1).
```

### Proof of the consequence

Repeat `O` while at least 30 singleton runs remain. Singleton count never
increases under never-break merging, so the loop terminates with fewer than 30
singletons. If the initial singleton count is `s`, the number of completed
batches is at least `floor(s/30) - O(1)`, hence

```text
H >= 11s/30 - O(1).
```

Apply the coefficient corollary with `delta=11/30`:

```text
2 - 11/30 = 49/30.
```

Finish the bounded singleton residue and all blocks with the classical
at-most-two-flips-per-merge procedure. Its cost is already included by the
restart ledger and changes only the additive constant. QED.

A branch may consume blocks as well; that only lowers the remaining classical
work. “Eliminates 30 singleton runs” means the concrete singleton count drops
by at least 30, not merely that 30 named tokens disappear through forgetting.
Layer 3 must recompute it on concrete plays.

### More general batch criterion

A repeatable controller which eliminates at least `K` singleton runs and earns
at least `H` savings on every branch proves

```text
f(n) <= (2 - H/K)n + O(1).
```

It beats the record exactly when

```text
11H - 4K > 0.
```

This permits a search for a better-shaped batch than six P1s. Examples:

- eliminate 11 singletons with `H >= 5`;
- eliminate 19 with `H >= 7`;
- eliminate 22 with `H >= 9`;
- eliminate 30 with `H >= 11`.

The first is the most dramatic: a single physical flip saved from the binding
`2P1+P2` composite changes `H=4` to `H=5` and would support `17/11` on that
recurrent batch. It is also the route most directly attacked by the failed
triple-cell experiments.

## 5. What previous work says about this route

### Positive evidence

1. **P1 is real and common.** The audit independently replays 250 tight P1
   leaves. Its vector and six physical flips are not hypothetical.
2. **Physical parking savings exist.** The swing-13 trace performs six merges
   in seven flips from a mixed state, so long merge chains are physically
   possible without block breaking.
3. **The wall is informational.** The restart notebook finds cap-4-class
   positional play sustaining 4/3 through its measured horizon. Nothing there
   imposes a physical 18/11 barrier.
4. **The needed gain is boundary-sized.** The six-harvest target asks for one
   shared positioning flip over 36 P1 flips, not a new per-merge miracle.
5. **The macro library has the right depth.** P1 options are six flips long;
   six-harvest search can compose verified options rather than rediscover every
   internal path from primitive depth 37.

### Negative evidence that does not kill it

1. The 192 leaf-immunity theorem kills isolated local replacement. The harvest
   target is deliberately cross-boundary and therefore outside that theorem.
2. The C-term and scalar banking schemes were vacuous or unsound. `H` is actual
   flip saving and is checked on concrete executions, not a claimed stored
   potential.
3. The sampled deficient triple cells held to depth 14. A six-harvest
   controller is longer, branches between macros, and may choose a different
   anchor. The sample lowers confidence but is not a theorem against it.
4. The archive-derived succession graph contains P1/P2 self-loops. It forgets
   the positional information whose reuse is the entire proposed saving.
5. Black-box compilation of the cap-4 exact controller is false. This route
   asks for a purpose-built finite controller satisfying a single quantitative
   batch contract instead.

## 6. Hostile referee pass

The reduction is exact. The existence of the harvest controller is not. The
following shortcuts are invalid.

### Attack 1: “P1 exists, so repeat it”

False. P1 is one set of audited leaf outcomes, not an action available from
every state. The published controller can land in P2 and near-tight non-P1
families. A proof must provide one outer action whose complete adversarial
closure satisfies the batch ledger. Selecting six favorable P1 leaves after
seeing hidden cells is oracle use.

### Attack 2: free choice of a distant anchor

A sorting algorithm knows the concrete permutation and may choose a useful
anchor, but the symbolic proof must implement that knowledge by an exhaustive
refinement. Physically moving the anchor to the top costs a flip unless it is
already exposed. The six-harvest arithmetic permits only one such additional
restart per batch. Logical location is free; physical re-anchoring is not.

### Attack 3: forgetting singleton tokens counts as consumption

False. The batch variable `K` is a concrete drop in the number of singleton
maximal runs. `forget` and endpoint anonymization alter knowledge only. The
independent semantic verifier must carry a branch vector, and the concrete
model checker must recompute the actual run counts.

### Attack 4: hidden block splits

The restart identity assumes never-break play. A blind positional cut through
an anonymous run can increase the run count and invalidates `M=s+b-1`. The
controller may use only certified boundaries, or it must add exact split debt
and re-prove a more general ledger. The present theorem deliberately forbids
splits.

### Attack 5: averaging favorable branches

Invalid. `K` and `H` are adversarial branch quantities. Every exit must satisfy
the batch contract. For variable singleton consumption, the safe scalar test
is a branchwise lower bound on

```text
11H - 4K
```

plus a separate minimum `K` ensuring linear progress. Expected values or the
frequency of archived leaves prove nothing.

### Attack 6: the macro starts or ends unstable

An internal P1 sequence may end with its top anchor buried or with a newly
revealed gap unresolved. If the next P1 requires a cleanup flip, that flip is
part of `F`. Six batches win by one `J` unit only; one extra cleanup destroys
the `49/30` claim. Entry and exit states must use the same strong-matching
interface, and all zero-flip cleanup must have a strict finite rank.

### Attack 7: a one-time positive `J` proves a record

False. A bounded amount of surplus is absorbed into `O(1)`. The controller must
repeat while singleton count is linear, or a recurrence argument must show
positive average `J` on every critical cycle. The six-harvest lemma enforces
repeatability directly.

### Attack 8: all-singleton evidence transfers automatically

False. Existing optimal traces use exact positions and may choose cuts not
represented by an n-uniform case. They motivate the batch target but do not
prove its finite controller. The compilation obligations in
`cap4-uniform-compilation-attempt.md` still apply.

The hostile pass kills the statement “the existing P1 macros already imply
`8/5`.” It does not kill the six-harvest theorem as a search and proof target.

## 7. Concrete construction program

This route should be developed independently of the running coefficient lanes.
It needs no broad cap descent initially.

### A. Compile P1 options only

From the 250 audited P1 leaves, compile sound option DAGs with:

- fine attachment-aware entry conditions;
- every off-script reveal outcome as an explicit exit;
- exact branch vectors `(Delta s, Delta b, F)`;
- no induction branch;
- internal credits reconstructed by the macro-substitution lemma.

P2 and surplus options remain available as exits, but P1 compilation is the
minimum substrate.

### B. Add the harvest ledger to the outer game

For each branch retain

```text
K = concrete singleton decrease,
M = total run decrease,
F = physical flips,
H = 2M - F,
J = 11H - 4K.
```

Search for finite controllers which return to a stable interface with
`K >= 30`, `H >= 11`. Do not scalarize away `K`: the controller needs both
positive record surplus and linear singleton progress.

### C. Permit one explicit anchor action

The controller may spend one nonmerge positioning flip before its first P1
option. Thereafter it must chain six P1-equivalent gains with no additional
unpaid boundary flip. An accidental merge on the anchor branch is favorable
only after the semantic verifier includes it and updates `K,M,H` exactly.

### D. Attack the shortest alternatives simultaneously

The most valuable targets, in order, are:

1. `K=11, H=5`: save one flip on a `2P1+P2`-class composite;
2. `K=30, H=11`: six P1 gains plus one shared restart;
3. any `(K,H)` with `11H-4K>0` and bounded `K`;
4. parity-only controllers that force average positive `J` on the true
   critical SCC even if no fixed batch has uniform exits.

### E. Verification gates

No controller counts until:

1. the generator emits every internal option branch;
2. an independent option verifier expands all physical flips;
3. the clean energy and zero-action rank certificates replay;
4. concrete model checking recomputes run counts and `H,J`;
5. repetition of the batch from its own exits is checked, not assumed.

## 8. Current judgment

This reduction changes my view of the pure-mathematics route. A record does not
require recovering the full apparent 4/3 power of the finite positional game.
It requires one of two much smaller structural facts:

- one saved physical flip in every binding 11-singleton critical batch; or
- six P1-quality harvests sharing all but one external positioning flip.

The first is more valuable and more directly opposed by the triple-cell data.
The second is less elegant but has a clear one-unit certificate objective and
uses a primitive already verified 250 times.

Subjective odds, not statistical estimates:

- the exact restart reduction is correct: 95%;
- the current audited P1 options can be chained six-at-a-time with only one
  extra restart on every branch: 15%;
- a different finite batch with `11H-4K>0` exists in an attachment-aware macro
  language: 30%;
- this global-harvest route is more likely to beat the record than black-box
  compilation of the finite cap-4 controller: moderately yes.

The next mathematical question is no longer “can position information compile
in general?” It is:

> Can the adversary force `J <= 0` on every repeatable bounded controller, or
> can one construct a bounded batch with `J > 0`?

That question is narrow enough for the macro library, exact enough for hostile
review, and directly equivalent to a record attack.