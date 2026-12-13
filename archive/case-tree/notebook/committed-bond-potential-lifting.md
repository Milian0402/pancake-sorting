# Committed-bond lifting for symbolic pancake certificates

## Status

The concrete completion audit in PR #47 is correct under the usual potential on
**maximal** target-adjacency runs. In particular, its `exact-double-0` target
cycle makes the committed seven-flip escape lose `2910` units.

That audit does not refute a controller whose state remembers which target
bonds it has committed to preserve. This note introduces that augmented state
and proves a completion-independent lifting theorem for the symbolic object
calculus.

At weights

```text
(singleton, block, flip) = (1799, 2395, 1100),
```

the same `exact-double-0` physical replay has committed-bond gain `92` on every
completion of its target forest. The displayed maximal-run counterexample and
the positive committed-bond calculation are both correct. They use different
potentials.

This restores the two-return batch as a conditional proof fragment under the
new state semantics. It does not by itself prove a complete
`1799n/1100 + O(1)` controller.

The stronger fixed one-return proposal has now been refuted independently in PR #50. Its blocked mode `core-g0-oldE-g0` has exact best continuation slack `-11`, whereas repaying one return requires `+11`. The marked two-return construction is therefore not being retained merely because it was the first approach. It survives a strictly stronger adversarial audit that the one-return shortcut fails.

## 1. Augmented states

Fix the target cycle `C_n`. A physical stack is a permutation

```text
pi = p_1 p_2 ... p_n.
```

A **committed bond set** `M` is a subset of the target-cycle edges that are
currently realized between consecutive positions of `pi`. Thus every edge of
`M` is both:

1. an edge of `C_n`; and
2. an unordered pair `{p_i,p_{i+1}}` for some `i`.

The graph `(pancakes,M)` is a disjoint union of paths. Its path components are
called **committed runs**. A component of size one is a committed singleton; a
component of size at least two is a committed block.

The controller is allowed to ignore a physically realized target adjacency.
Such an edge is not in `M`, and the adjacent committed runs remain distinct.
This is algorithmic memory, not a claim about the maximal-run decomposition.
The controller can retain the boundary as a tag and may later cut there.

Define

```text
Phi_M(pi) = 1799 S_M + 2395 B_M,
```

where `S_M` and `B_M` count committed singleton and block components.

### Initial upper bound

If a committed component has size one, its weight is `1799`. If it has size at
least two, its weight is `2395 <= 2*1799`. Therefore every component contributes
at most `1799` per pancake, and

```text
Phi_M(pi) <= 1799 n                                      (1)
```

for every marked state, not only for a special initialization.

The controller may start with `M` empty, or may immediately commit any subset
of physically present target bonds. Committing a bond never increases
`Phi_M`:

```text
singleton + singleton -> block:  2*1799 - 2395 = 1203,
singleton + block     -> block:  1799,
block + block         -> block:  2395.                   (2)
```

All three drops are positive.

## 2. Prefix reversals preserve committed bonds at component boundaries

Consider a prefix reversal of length `k`. Every physical adjacency strictly
inside the reversed prefix remains an adjacency, with reversed order. Every
adjacency strictly inside the suffix remains unchanged. The only old physical
adjacency that may disappear is the boundary between positions `k` and `k+1`.

Hence:

> **Boundary lemma.** If the cut lies between two committed runs, every edge of
> `M` remains physically realized after the reversal.

A symbolic token is one committed run. A symbolic gap is an arbitrary,
possibly empty sequence of committed runs. An object cut ends after whole
objects, so it ends after whole committed runs. Reversing the object prefix
therefore implements a legal physical prefix reversal without deleting a
committed bond.

After the reversal, if two adjacent tracked token endpoints are joined by a
declared target edge, the controller may add that edge to `M`. Equation (2)
shows that this commitment lowers the potential by exactly the token-collapse
amount used by the symbolic verifier.

No other target adjacency is added. In particular, target-cycle completion
edges omitted by the symbolic forest remain physically real but uncommitted.
Their creation or destruction has no effect on `Phi_M`.

## 3. Completion-independent symbolic lifting

A materialization of a symbolic case consists of:

- one committed run for every token;
- any sequence of committed runs in every gap;
- a physical stack obtained by concatenating these objects; and
- a target cycle containing every token-internal path and every declared edge.

Run a symbolic word as follows.

1. Translate each object cut to the number of physical pancakes in the selected
   object prefix.
2. Reverse that physical prefix when its length is at least two.
3. Transport all object tags and committed bonds.
4. Commit exactly the declared edges whose token endpoints have landed next to
   one another, and collapse those token objects.
5. Leave every other physically present target adjacency uncommitted.

If the translated prefix has length zero or one, the physical permutation does
not change. Reversing empty gap markers, or a single committed singleton
surrounded by empty gap markers, is only a tag update. The physical flip is
omitted. Since the abstract certificate charged an ordinary flip, omitting it
can only improve the physical flip count.

> **Committed-bond lifting theorem.** For every materialization and every target
> cycle completion containing the declared forest, the procedure above:
>
> 1. is a legal prefix-reversal execution;
> 2. preserves every previously committed bond;
> 3. projects to the symbolic successor after every step; and
> 4. has `Phi_M` change exactly equal to the symbolic tracked-token change,
>    plus the gap-end contribution already checked by the end-aware verifier.
>
> Consequently every nonnegative symbolic certificate slack is a valid
> physical committed-bond slack, uniformly over all target completions and all
> gap contents.

### Proof

Induct on the word length. The boundary lemma transports every committed bond.
Reversal of a gap reverses the order and orientation of its committed runs but
not their sizes, so its internal contribution to `Phi_M` is unchanged. Each
symbolic collapse adds a declared edge that is both a true target edge and a
new physical adjacency, hence it is a legal commitment. Its potential change
is one of the three values in (2), exactly as counted by the token collapse.
No undeclared target edge enters `M`, so no omitted completion edge enters the
potential calculation. The resulting committed components are precisely the
successor token components and the transported gap components. This proves the
induction step. The length-zero and length-one cases have the same physical
projection and use no flip, so they are weakly better than the charged symbolic
step. QED.

The theorem is stronger than a worst-completion enumeration. Under this state
space, target completion is not a controller variable at all. Two physical
stacks with the same tagged objects and declared edges have the same selected
action and the same tagged successor, even when their uncommitted target edges
differ.

## 4. Exact `exact-double-0` reconciliation

The coarse mode is

```text
(0,1) _ (2) _ (3) _ (4) (5,6) _ (7) _
(8,9) _ (10,11) _ (12,13) _
```

with declared edges

```text
(0,6), (1,4), (2,9), (3,11), (4,7), (5,13).
```

Its seven object cuts are

```text
12,9,11,6,14,8,11,
```

which become the nontrivial physical cuts

```text
10,7,10,6,14,6,13
```

when every gap is empty.

The completion audit uses the target cycle

```text
12,13,5,6,0,1,4,7,8,9,2,3,11,10.
```

On maximal target runs, the initial stack `0,1,...,13` has potential `16169`.
The final stack has potential `11379`, so the seven flips give

```text
16169 - 11379 - 7*1100 = -2910.                       (3)
```

On committed runs, the initial token potential is `19171`. The extra target
bonds `(2,3)` and `(7,8)` are deliberately uncommitted. The final committed
potential is again `11379`, hence

```text
19171 - 11379 - 7*1100 = 92.                          (4)
```

The discrepancy is

```text
92 - (-2910) = 3002
             = (2*1799-2395) + 1799.                 (5)
```

These are exactly the two merges that maximal-run potential gives away at the
start but the committed-bond state has not yet banked. Equation (5) explains
the counterexample completely.

The standalone verifier enumerates all eight Hamiltonian completions of this
mode's three declared target-path components. Three fail under maximal-run
potential, with minimum gain `-2910`. Every completion has committed-bond gain
exactly `92`.

## 5. Two-return corollary

The committed certificate covers 279 fixed modes and all 191 children of the
remaining seven observed modes. Its independently checked minimum symbolic
escape slack is `92`. By the lifting theorem, the same lower bound holds under
`Phi_M` for every physical completion of every certificate branch.

Two archived P2 returns cost `22` at the target weights. Charging the full
`1/8` observation rank gives

```text
92 - 22 - 1/8 = 559/8,
92*64 - 1408 - 8 = 4472.                              (6)
```

Therefore:

> **Two-return committed-bond corollary.** Conditional on a tagged execution
> entering one of the certified two-return modes with every old committed bond
> contained inside a token or gap object, the controller can leave that mode in
> at most eight further symbolic steps with net margin at least `559/8`.
> Target-cycle completion edges cannot invalidate the action or the score.

This is the precise statement that the maximal-run completion audit could not
support.

## 6. Composition protocol

A global proof must make commitment state explicit. The safe protocol is:

1. Every committed bond is stored by the dispatcher.
2. A selected macro may cut only at committed-run boundaries.
3. Planned declared landings may be committed immediately.
4. Accidental physical target adjacencies remain uncommitted while a stateful
   batch may cut them later.
5. At a batch exit, any currently realized target bonds may be committed for
   free because (2) decreases the potential.
6. A committed bond may never be silently forgotten. If a future macro cuts it,
   the resulting component split must be represented and charged explicitly.

The repository already has physical boundary audits for the archived macros.
The next verifier should rerun those audits with a persistent committed-bond
set, rather than recomputing maximal runs after every step.

## 7. Global theorem gate

Suppose a complete tagged controller satisfies all of the following:

- every physical flip is an object-boundary flip for its current committed
  decomposition;
- every symbolic observation covers the true target relation;
- every selected macro has nonnegative committed-bond score after bounded mode
  credits;
- zero-flip transitions decrease a well-founded rank; and
- termination yields a physically sorted stack.

Then (1), nonnegativity of `Phi_M`, and telescoping imply

```text
f(n) <= 1799/1100 n + O(1).                           (7)
```

The present patch does not establish all five premises. It establishes the new
lifting theorem and removes target-cycle completion as an obstruction to the
certified two-return fragment.

The remaining work is now sharper:

1. audit the outer controller with persistent committed bonds;
2. compile first-return exits and the other P2 interfaces into tagged states;
3. prove that no macro silently cuts an old commitment;
4. run the exact cycle-ratio analyzer on the tagged graph; and
5. verify outer substitution and termination independently.

This route is structurally different from enlarging the maximal-run quotient.
It changes the proof state so that hidden completion edges are optional future
credit rather than adversarial past credit.

## 8. Reproduction

```sh
python3 src/verify_committed_bond_lifting.py \
  --maximum-n 6 \
  --json-out /tmp/committed_bond_lifting.json

python3 -m pytest -q tests/test_committed_bond_lifting.py
```

The expected decisive values are

```text
small marked states checked:       4626
legal marked-boundary flips:       20296
optional committed merges:         30660
exact-double-0 completions:        8
maximal-run blockers:              3
minimum maximal-run gain:          -2910
committed-bond gain on every one:  92
net two-return margin at scale 64: 4472
```
