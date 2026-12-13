# Restart examples and ordered segments

The positive results below concern specific configurations. The exhaustive exclusion for a single restart was not independently recovered.

## Conventions

A stack is a permutation of `0,...,n-1`, written top first. `F_k` reverses
its first k entries; `F_0` and `F_1` are identities and cost zero. Every other
displayed reversal costs one flip. Write `rev(X)` for the reversal of a word.

For even n, the prescribed partners are `(0,1),(2,3),...,(n-2,n-1)`.
A **committed bond** is an explicitly selected target-adjacent pair of values
that occurs at a physical junction. Every committed bond must survive every
subsequent flip of a commitment-preserving word. Committed blocks are the
nontrivial connected components of these bonds, and must be closed under the
partner matching. Uncommitted physical adjacencies are not silently counted
as blocks. This distinction is necessary for reproducing the accounts below.

Let F be the number of unformed partner pairs, B the number of committed
blocks, and L the number of maximal intervals of free values that do not
touch the physical top. Free values belong to no committed block. A pair is
formed when its partner bond is committed. We use two different potentials:

```text
Q(F,B,L) = 24447F + 15106B + 1826L,   cost per flip = 7470;
Phi(F,B) = (13F + 8B)/4,             cost per flip = 1.
```

For either account, **gain** means potential before minus potential after
minus all physical flip costs. These potentials must not be substituted for
one another.

## 1. A reachable 32-value marked state

Start with this ordinary all-free input, with no committed bonds:

```text
24 8 31 17 30 20 15 4 14 28 13 19 27 1 23 0
3 25 22 2 12 10 6 11 7 29 16 18 26 5 9 21
```

Apply the four prefix cuts

```text
17, 19, 16, 17.
```

Each is exactly the usual one-flip free-top partner join: if the current top
is x and its mate occurs at zero-based index j, reversing the first j
entries places x immediately before its mate. The four top values are
24,3,22,1, with mate indices 17,19,16,17. Commit the newly formed pair
after each join. The resulting state is

```text
[23 22] [25 24]
8 31 17 30 20 15 4 14 28 13 19 27
[1 0] [3 2]
12 10 6 11 7 29 16 18 26 5 9 21
```

Thus this precise marked state is reachable from an ordinary input using
four valid pair joins. This is not a claim that every possible sorting
strategy must choose those moves.

Exactly four pair bonds are committed. There are twelve free pairs, four
blocks, and two free intervals below the top:

```text
(F,B,L) = (12,4,2),   Q = 357440.
```

The initial all-free state has `(F,B,L)=(16,0,0)`. The opening's exact gain is

```text
16*24447 - 357440 - 4*7470 = 3832.
```

The opening therefore provides real surplus. It must not be discarded when
analyzing global affordability.

## 2. A five-flip repair under the plain account

From the displayed marked residual, apply

```text
32, 23, 2, 20, 13.
```

The exact exit is

```text
[1 0] [3 2] 12 10 6 11 7 29 16 18 [26 27] 19 13
28 [14 15] [4 5] 9 [21 20] 30 17 31 8 [24 25] [22 23]
```

Commit the new partner bonds as they form. All four old bonds and every
newly committed bond survive each subsequent flip. The final counts are

```text
(F,B,L) = (8,8,4).
```

Four pairs have been formed, adding four blocks. Under Phi, the potential
drop is

```text
(13*4 - 8*4)/4 = 5.
```

It pays the five flips exactly. Under the different Q account, the same word
has gain `357440-323728-5*7470=-3638`. There is no conflict between these
two calculations: they use different potentials, and Q also charges the
two additional free intervals.

## 3. An eight-flip repair with positive Q gain

Extend the preceding word by three further cuts:

```text
32, 23, 2, 20, 13, 28, 6, 30.
```

The complete exact exit is

```text
[25 24] [1 0] [3 2] 12 10 6 11 7 29 16 18 [26 27]
19 13 28 [14 15] [4 5] [9 8] 31 17 30 [20 21 22 23]
```

The seventh flip forms `(8,9)`. The final flip forms the target bridge
`(21,22)`, joining the new `(20,21)` pair to the old `(22,23)` pair.
Commit that bridge. Every earlier committed bond survives throughout.

The independently recomputed counts at every step are:

| Step | Prefix cut | F | B | L |
| --- | ---: | ---: | ---: | ---: |
| Source | none | 12 | 4 | 2 |
| 1 | 32 | 12 | 4 | 1 |
| 2 | 23 | 11 | 5 | 2 |
| 3 | 2 | 10 | 6 | 3 |
| 4 | 20 | 9 | 7 | 3 |
| 5 | 13 | 8 | 8 | 4 |
| 6 | 28 | 8 | 8 | 3 |
| 7 | 6 | 7 | 9 | 3 |
| 8 | 30 | 7 | 8 | 3 |

Consequently, F decreases by five, B increases by four, and L increases by
one. The exact Q gain is

```text
5*24447 - 4*15106 - 1826 - 8*7470 = 225 > 0.
```

Equivalently, the endpoint potential is `Q(7,8,3)=297455`, so
`357440-297455-8*7470=225`. Under Phi the same word has gain

```text
(13*5 - 8*4)/4 - 8 = 1/4.
```

These are complete local repair accounts, including all setup flips. They
are not complete sorting words: seven pairs remain unformed at the exit.

### What the negative source claim does and does not establish here

The source reports that the residual has no elementary paid move in its
declared Q-based library, and that all 24 permitted single-restart choices
and their elementary continuations were exhausted. It reports 81 state/cost
nodes, best gain -1390, minimum remaining F=6 and longest path eleven flips.
It therefore reports a refutation of the universal Coverage(166) premise.

That exhaustive graph and its action-library checker have **not** been
recovered for this publication. The replay program verifies the ordinary
input, opening, marked state, positive repairs and exact gains; it does not
verify the negative enumeration or its node count. Do not advertise this
file as a newly independently certified proof of the absence of every
successful single-restart path.

Likewise, the source reports the arbitrary-epsilon formula

```text
best single-restart gain = -2/9 + 6*epsilon,
P_epsilon = (147F+91B+11L)/45 + epsilon*F.
```

Conditional on that reported exhaustive formula, repayment requires
epsilon>=1/27, making the initial coefficient at least
`49/30+1/54=223/135`. The arithmetic is exact:

```text
223/135 - 18/11 = 23/1485 > 0.
```

The algebra is independently checked; the formula's universal quantification
over the single-restart graph still depends on the unrecovered certificate.
Even a verified refutation of that local library would not be a lower bound
on unrestricted pancake sorting or disprove global repayment using surplus
earned earlier.

## 4. A general four-pair reduction in at most five flips

Let `(a,a')`, `(b,b')`, `(c,c')`, `(d,d')` be four distinct free pairs.
Let L,U,V,W,T be arbitrary spectator words, possibly empty, containing none
of these eight distinguished values. Any old committed block must lie wholly
inside one spectator word. No old block may cross a displayed distinguished
singleton. The source word is

```text
L a b c b' U d V d' c' W a' T.
```

The five instructions are:

1. Reverse through `a'`.
2. Reverse before `a` in the current word.
3. Reverse before `b'` in the current word.
4. Reverse before `c'` in the current word.
5. Reverse before `d` in the current word.

Each address is reevaluated after preceding reversals. These are physical
prefix cuts, not cuts in a projected stack. Direct whole-word calculation
gives the following complete trace:

```text
L a b c b' U d V d' c' W a' T

a' rev(W) c' d' rev(V) d rev(U) b' c b a rev(L) T

b c b' U d V d' c' W a' a rev(L) T

c b b' U d V d' c' W a' a rev(L) T

d' rev(V) d rev(U) b' b c c' W a' a rev(L) T

V d' d rev(U) b' b c c' W a' a rev(L) T.
```

The output is therefore exactly

```text
V [d' d] rev(U) [b' b] [c c'] W [a' a] rev(L) T.
```

No cut splits a spectator word. Every old committed bond within a spectator
word survives, whether the word is moved or reversed. T is never touched.
The second operation forms `(a,a')`; the third forms `(b,b')`; the fourth
forms `(c,c')`; and the fifth forms `(d,d')`. Each previously formed pair
stays intact through the remaining operations, as the trace shows.

When V is empty, the final before-d cut is `F_1`, so it is omitted and the
construction uses four physical flips. Otherwise the construction uses five.
The bound is therefore **at most five**, including empty-word cases.

If we commit exactly these four new pair bonds, F drops by four and B rises
by four. The potential Phi drops by `(13*4-8*4)/4=5`, paying the complete
word. It is permitted to retain only these explicit commitments even if
additional physical target adjacencies happen to appear. The argument makes
no assertion about the interval feature L, so it does not automatically
prove that the operation pays under Q or under another interval potential.

The proof works for all spectator lengths because every displayed line is
an identity in arbitrary words. The accompanying verifier independently
executes the five operations on signed whole-word symbols, checking every
intermediate line. It then checks 7,776 deterministic physical substitutions:
all five spectator lengths in `{0,1,4}` and all 32 independent spectator
orientation choices. These finite checks exercise empty words, singleton
words, longer protected words, dynamic cut addresses, and untouched suffixes.
They validate the implementation; the whole-word identity is the all-size
proof.

This operation has a specific source geometry. Nothing here proves that an
arbitrary residual has this pattern, cheaply reaches it, or supplies such
paid reductions at positive density. The word is a reusable proved local
tool, not a universal sub-18/11 algorithm.

## 5. The unrestricted seed score is equivalent to sorting distance

Let d(pi) denote unrestricted prefix-flip sorting distance. Let M(rho) be
the longest contiguous increasing or decreasing subword of rho; its values
need not be consecutive integers. Define

```text
A(pi) = max_w [2 M(w(pi)) - |w|],
```

where w ranges over finite ordinary prefix-flip words and |w| counts
nonidentity flips. Delete identity flips without changing the endpoint or
score. The maximum exists: the empty word gives a nonnegative score and
words longer than 2n give a negative score, so only finitely many remaining
words can improve the empty word.

The repository's monotone-seed theorem gives, for every state rho,

```text
d(rho) <= 2(n-M(rho)) + 3.
```

For clarity, the mechanism is complete: move a maximal monotone seed to an
increasing suffix in at most three flips. If the remaining stack is
`x R U V`, where UV is the increasing suffix and U consists of its values
below x, two prefix reversals give

```text
x R U V -> rev(U) rev(R) x V -> R U x V.
```

This inserts x into the sorted suffix while restoring every other value's
relative order. Repeat n-M times. Increasing seeds need at most two setup
flips, while decreasing seeds may need three. The +3 bound covers both.
The detailed construction and its already-integrated implementation are in
`notebook/monotone-seed-sort.md`; no new universal seed-creation lemma is
assumed here.

**Theorem.** For every permutation,

```text
2n-d(pi) <= A(pi) <= 2n-d(pi)+3.
```

**Proof.** A shortest sorting word has length d(pi) and leaves the fully
sorted permutation, whose maximal monotone block has size n. Its score is
2n-d(pi), proving the lower inequality.

For any word w, append the complete monotone-seed finisher to its actual
output. This is a legal sorting word, so

```text
d(pi) <= |w| + 2(n-M(w(pi))) + 3.
```

Rearranging gives

```text
2M(w(pi))-|w| <= 2n-d(pi)+3.
```

Maximizing over w proves the upper inequality. Both arguments are uniform
in n and use every physical flip in w and the finish. QED.

A uniform constructive score bound

```text
2M(w(pi))-|w| >= (4/11+epsilon)n-C
```

would indeed produce `d(pi)<=(18/11-epsilon)n+C+3`. Conversely, a sorting
algorithm with coefficient 18/11-epsilon already supplies such a word by
sorting completely. The reformulation provides a valid search objective but
does not by itself reduce the universal theorem to an easier solved problem.

## Reproduction boundary

`checks/faster_replay.py` is an independent, standard-library-only verifier for the
positive results in Sections 1-4. It checks the explicit permutations,
all intermediate committed-bond preservation, recomputed F/B/L values,
exact rational/integer gains, symbolic word trace and 7,776 substitutions.

The expected principal results are:

```text
opening gain under Q:          3832
five-flip gain under Phi:         0
eight-flip gain under Q:        225
eight-flip gain under Phi:      1/4
retuned coefficient excess: 23/1485
symbolic steps checked:          5
physical substitutions:       7776
actual macro lengths:        {4,5}
```

No exhaustive negative restart search, arbitrary-target nine-flip cover,
large census, or complete 41-flip sorting certificate is reproduced by this
verifier. Those additional claims remain unverified.
