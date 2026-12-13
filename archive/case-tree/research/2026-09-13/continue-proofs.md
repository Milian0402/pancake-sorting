# Exact word identities and physical-cost audit

These results are extracted from the completed September pancake continuation. They establish two prefix-word identities, an inversion invariant, exact cost accounting, and a restricted-model counterexample. They do **not** establish a universal coefficient below `18/11`, and they do not independently verify the source's complete adaptive controller.

The independent verifier is `checks/continue_replay.py`, using only the Python standard library. It imports no source controller, search archive, or certificate. Run:

```sh
python3 checks/continue_replay.py --json-output continue-replay-results.json
```

The JSON includes every symbolic word trace and all eight top-entry arrangements excluded through five moves. Checks raise errors with nonzero exit status; there is no time limit, beam width, random sampling, or hidden search budget. All searches are bounded by the explicitly stated five-move mathematical question.

## 1. Conventions

A stack is written from top to bottom. `F_k` reverses its first `k` physical entries, with `2<=k<=n`. A reversal of a single entry is the identity and is omitted. In lists of cuts, execute left to right. `~X` denotes the complete reversal of word X. Uppercase words may have arbitrary contents; the lower-case letters in the two identities denote individual entries, not variable-length blocks.

The symbolic checker stores each displayed word part, its orientation, and its exact affine length. A cut is accepted only if its affine expression equals a current word-boundary prefix sum. It then reverses the order and orientation of those entire parts. This proves an identity under arbitrary substitutions of the stated word lengths: no entry values or target-adjacency claims are used. Physical substitution tests separately check that implementation.

## 2. First unconditional ten-to-nine identity

Let `m>=2` and write any stack as

```text
a b c J d e f g h R,     |J|=m,
```

where R is an arbitrary, possibly empty suffix. The two cut lists

```text
old: m+3, m, m+2, 2, m+5, m+6, m+3, m+5, 2, m+8
new: m+3, m, m+4, m+5, m+6, 4, 5, 4, m+8
```

both yield exactly

```text
h g e J b c f d a R.
```

Every cut is at most `m+8`, the length preceding R, and at least two. Every cut preserves J as a whole word, and R is never touched. The trace below verifies each prefix boundary and orientation, so equality holds for all m and every J,R. In particular, this is equality of the complete permutations, allowing a suffix of a previously planned sorting tape to be reused unchanged. It makes no assertion that arbitrarily many such windows occur in a sorter.

### Old trace

```text
 0: a b c J d e f g h R
 1: ~J c b a d e f g h R
 2: J c b a d e f g h R
 3: b c ~J a d e f g h R
 4: c b ~J a d e f g h R
 5: e d a J b c f g h R
 6: f c b ~J a d e g h R
 7: J b c f a d e g h R
 8: d a f c b ~J e g h R
 9: a d f c b ~J e g h R
10: h g e J b c f d a R
```

### New trace

```text
 0: a b c J d e f g h R
 1: ~J c b a d e f g h R
 2: J c b a d e f g h R
 3: d a b c ~J e f g h R
 4: e J c b a d f g h R
 5: f d a b c ~J e g h R
 6: b a d f c ~J e g h R
 7: c f d a b ~J e g h R
 8: a d f c b ~J e g h R
 9: h g e J b c f d a R
```

## 3. Second unconditional ten-to-nine identity

Let `k>=5`, `N>=k+3`, and define `Q(k,N)=(k,3,2,N,N-3)`. The ten-cut word `Q(k,N) Q(k-1,N)` has exactly the same action as

```text
k-3, k+2, 2, N, N-3, N-2, N-4, N-1, N-2.
```

Write the stack

```text
a A B b c d C R,
|A|=k-4, |B|=2, |C|=N-k-2.
```

The prefix through C has length N; A and C are nonempty by the guards. All cuts are between two and N. Both words yield

```text
A C b B d a c R.
```

The exact traces below show that A, B, C, and R remain whole words at all cuts. Thus their contents may be arbitrary, including any orientation at entry. This is again a complete-action equality, not merely equality of a declared target partition.

### Old trace

```text
 0: a A B b c d C R
 1: b ~B ~A a c d C R
 2: B b ~A a c d C R
 3: ~B b ~A a c d C R
 4: ~C d c a A b B R
 5: ~A a c d C b B R
 6: d c a A C b B R
 7: a c d A C b B R
 8: c a d A C b B R
 9: ~B b ~C ~A d a c R
10: A C b B d a c R
```

### New trace

```text
 0: a A B b c d C R
 1: ~A a B b c d C R
 2: d c b ~B a A C R
 3: c d b ~B a A C R
 4: ~C ~A a B b d c R
 5: ~B a A C b d c R
 6: b ~C ~A a B d c R
 7: a A C b B d c R
 8: d ~B b ~C ~A a c R
 9: A C b B d a c R
```

## 4. Ordinary run lengths are invariant under inversion

For a permutation p of `0,...,n-1`, an **ordinary target adjacency** is an adjacent unordered pair `{v,v+1}`. No additional wraparound edge is counted: `{0,n-1}` is excluded for `n>=3`; for `n=2`, `{0,1}` is the sole ordinary edge. Ordinary runs are maximal consecutive stretches of such edges, including singleton stretches.

Consider a run occupying positions `i,...,i+ell-1`. Its values form a consecutive interval, in either increasing or decreasing order. A direction change is impossible because it would repeat a value. In the inverse permutation, the positions of these consecutive values are precisely `i,...,i+ell-1`, in the same or reverse order. They therefore form an ordinary run of length ell.

This correspondence preserves maximality. If the inverse run extended by an adjacent target value, that value's position would adjoin one end of the original interval in the compatible direction, extending the original run as well. Conversely, any original extension would extend the inverse. Thus maximal runs correspond bijectively, with equal lengths, including singleton runs. The entire length multiset and ordinary-adjacency count are invariant under inversion.

The statement uses ordinary linear target edges. It does not license treating cyclic seam contractions as ordinary progress.

## 5. Exact physical overhead identity

Let `a0` be the initial number of ordinary target adjacencies, and let a complete physical sorting tape have length T. A prefix reversal leaves every internal unordered adjacency unchanged except the single cut junction; a full-stack reversal leaves them all unchanged. Hence each flip changes the adjacency count by `-1`, `0`, or `1`.

Let `Nminus`, `Nzero`, and `Nplus` count those changes. The final sorted stack has `n-1` ordinary adjacencies for `n>=1`, so

```text
Nplus - Nminus = n-1-a0,
T = Nplus+Nzero+Nminus
  = n-1-a0 + Nzero + 2 Nminus.
```

Thus the exact overhead is

```text
H = Nzero+2 Nminus,
T = n-1-a0+H.
```

A destructive flip costs one operation and forces a later compensating productive flip, explaining its factor two. A zero-net flip that destroys one edge while creating another still counts once in Nzero. At action boundaries, the same identity is `H=sum_i(c_i-Delta a_i)`, provided the actions connect the initial and final ordinary spectra. Inverse-representation actions preserve that comparison by the previous theorem. This action-boundary equation does not assert that every intermediate physical flip is monotone.

Empty input is separate: T=H=0. The verifier uses `max(0,n-1)` to include it without an exceptional negative count.

This is an accounting identity, not an overhead bound. A universal strict-record proof still needs, for fixed epsilon>0,

```text
H <= (7/11-epsilon)n + a0 + O(1).
```

If an adaptive envelope satisfies `U(pi_i)>=c_i+U(pi_(i+1))`, define its nonnegative slack `delta_i` by the difference. Telescoping gives

```text
T = U(pi0)-U(final)-sum(delta_i).
```

Only when `U(final)=0` does this simplify to `T=U(pi0)-sum(delta_i)`. This note does not prove that a particular controller has that paying-action property, or that accumulated slack has positive linear density.

## 6. Exact mixed-representation loop and correct compilation

For `n>=7`, write `N=n-1`, take A to be any permutation of `5,...,n-2`, and set

```text
w = (1,0,3,4,N) A (2).
```

Physical cuts `(2,4)` produce

```text
v = (4,3,1,0,N) A (2).
```

Now invert v, apply prefix cuts `(5,2)`, and invert back. Prefix reversal on an inverse acts as relabeling values in the direct representation. These two moves induce

```text
0->4, 1->3, 2->2, 3->0, 4->1,
```

and fix all values at least five. Applying this map to v gives w exactly. The proof therefore covers every one of the `(n-6)!` tails, not merely the finite checked values.

The two prefix ordinary two-value runs have the same lengths before and after the physical action. Their boundary to `N A (2)` is not an ordinary adjacency in either state, and the tail is unchanged. Thus the physical action makes no ordinary progress; inversion invariance gives the same conclusion for the inverse-side action. The complete planning loop has cost four and zero endpoint progress. A policy with a strictly decreasing envelope cannot select the whole loop. This demonstrates a failure of contraction labels as progress measures, not a failure of that policy.

**The four moves are a loop of planning states, not a literal physical sorting loop `(2,4,2,5)`.** To compile mixed planning correctly, regard a prefix reversal as an involution r. Physical-side moves right-multiply p and inverse-side moves left-multiply p. If the current state is `sigma=L p R` and a physical word Q sorts sigma, then

```text
L p R Q = identity,
p R Q L = identity.
```

Consequently the final physical tape is the right-side moves in chronological order, then Q, then the inverse-side moves in reverse chronological order. For this particular loop, Q must sort its endpoint w, and the compiled tape is

```text
(2,4), Q, (2,5).
```

Every planned generator costs one physical flip in that complete tape. The verifier appends an independent elementary sorter Q and checks both physical sorting and the overhead ledger for every tested loop tail. It does not silently treat inverse operations as zero-cost physical moves.

## 7. Protected top-entry witness: exact minimum six

Use the marked target intervals `l x r`, `a b`, and `c d`. The physical source is

```text
a r U b x c V l d R,
```

where U,V,R are nonempty protected cores which must remain intact throughout every move. The seven marked values are individual atoms and may separate from one another. Only the four required edges of the displayed target intervals are the completion goal.

A concrete instance on `0,...,17` is

```text
[8,3, [7,6,5,4], 9,2,13, [10,11,12], 1,14, [0,17,16,15]].
```

The brackets designate the three protected cores. The roles are `a=8,r=3,b=9,x=2,c=13,l=1,d=14`. The required edges are `{1,2}`, `{2,3}`, `{8,9}`, and `{13,14}`. None is initially adjacent.

### Complete exclusion through five moves

Each physical prefix reversal can increase the number of these four required edges by at most one. Starting with zero and reaching four within five moves permits no negative-net move and at most one zero-net move. A zero-net exchange that breaks one required edge while forming another is allowed by the verifier; such possibilities are not silently omitted.

Represent the seven singletons as unsigned tokens and the three protected cores as signed tokens. Reversing any prefix of tokens reverses their order and toggles each protected core's sign. These are exactly all nonidentity physical prefixes that do not split a protected core. The token model includes reversing only a top protected core and reversing the whole stack.

The search enumerates every such next cut, rejecting only negative net progress, the lower bound `missing_edges>moves_left`, and repeated identical `(state,moves_left)` pairs. Every rejected continuation is mathematically impossible within five. Exhausting the canonical instance visits **39 distinct state/budget pairs** and reaches no goal. This is a complete five-move exclusion, not a timeout.

### Matching six-move word

The current-token prefix counts

```text
3,2,4,8,3,8
```

translate on the concrete instance to physical cuts

```text
6,5,7,13,5,13.
```

They yield

```text
[9,8, 4,5,6,7, 3,2,1, 12,11,10, 13,14, 0,17,16,15].
```

All four required edges are present and all three original cores remain intact. This proves exact minimum six in the stated protected-core model.

The verifier also checks all `3! * 2^3 = 48` orders/orientations of the three pieces `ar`, `bxc`, and `ld`, with a protected nonempty gap after each piece. Forty have a word of at most five; eight have none. It supplies a six-move upper witness for the canonical case only. The seven other exclusions are reported as `>5`, rather than claiming a fresh six-move upper proof for them.

This is **not** a lower bound on unrestricted pancake sorting. An unrestricted sorter may split those cores or target different intermediate results. The finite signed-token abstraction proves the protected word statement for arbitrary positive core lengths/content under its declared target-edge goal, because no legal cut enters a core and only its orientation and endpoint incidences matter.

## 8. Reproduced checks and limits

The fresh verifier run passes:

- Both complete affine-length symbolic identities, with every intermediate word retained in JSON.
- 120 first-identity and 1,024 second-identity physical signed-gap substitutions, including empty suffixes and both orientations of every variable word.
- Three rejected parameter choices outside the identity guards.
- All 153 loop tails for `n=7..11`, including complete inverse compilation and physical ledger checks.
- Ordinary spectra for all 5,914 permutations of sizes zero through seven.
- 11,824 elementary or deliberately padded physical sorting tapes, with 7,148 destructive, 42,763 neutral, and 55,804 productive flips across that batch.
- The canonical 39-node five-move exclusion and exact six-move physical witness.
- All 48 protected top-entry arrangements, 1,110 visited state/budget pairs in total; forty have a positive <=5 witness and eight are completely excluded through five.

The symbolic traces and mathematical arguments above establish the specified all-size identities. The exhaustive small-permutation tests validate the implementation. The signed-token search is a complete finite proof of its restricted five-move statement. None of these counts verifies an all-input sub-18/11 saving rate, the source's full 57,700-action adaptive audit, or its unrecovered larger case libraries.
