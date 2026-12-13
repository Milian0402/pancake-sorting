# Paying-depth audit and two six-flip relay lemmas

Status: exact finite mathematics plus two arbitrary-length word identities.
**No new asymptotic upper bound is claimed.**

## 1. The question left by the corrected frontier

The corrected Hunter-potential scan found that every frontier-tight state
through `n=10` has an optimal paying macro of length at most three. A prefix
word of length `l` is *paying* when

```text
nu(start) - nu(end) >= l,
```

where

```text
nu = (3/2)S + 2B.
```

The frontier result did not answer the stronger question:

> Does every nonterminal state, not only the exact potential frontier, have a
> paying macro of uniformly small depth?

`src/audit_hunter_paying_depth.c` answers the complete finite version of that
question through `n=10`.

## 2. Exact all-state answer through n=10

The scanner enumerates every permutation, excludes the one-run terminals, and
uses iterative deepening to find the shortest paying prefix word. It does not
require the word to follow an optimal sorting path.

| n | nonterminals | depth 1 | depth 2 | depth 3 | depth 4 | depth 5 | depth 6 | maximum |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 4 | 16 | 16 | 0 | 0 | 0 | 0 | 0 | 1 |
| 6 | 708 | 606 | 60 | 42 | 0 | 0 | 0 | 3 |
| 8 | 40,304 | 35,512 | 2,312 | 2,456 | 24 | 0 | 0 | 4 |
| 10 | 3,628,780 | 3,275,990 | 145,290 | 201,870 | 4,350 | 1,260 | 20 | 6 |

Thus the depth-three frontier phenomenon is not an all-state theorem. It fails
at `n=8`. Even depth four fails at `n=10`, where 1,280 states need at least five
flips and 20 need six.

The maximum-depth sets compress under the matching-preserving relabeling group:

| n | maximum-depth states | exact orbits | maximum depth |
| ---: | ---: | ---: | ---: |
| 4 | 16 | 4 | 1 |
| 6 | 42 | 7 | 3 |
| 8 | 24 | 3 | 4 |
| 10 | 20 | 2 | 6 |

The two canonical `n=10` representatives are

```text
0 1 6 3 8 9 5 2 7 4    cuts 3,6,3,7,9,7
0 1 7 3 5 4 6 2 8 9    cuts 2,3,8,5,4,7
```

No paying word of length at most five exists for either representative. The
listed six-flip words pay. The Python quotient verifier independently searches
all shorter words and replays the retained witnesses.

## 3. Search soundness

The C scanner uses Hunter's paired cyclic counts independently of the Python
reference. For each nonterminal it searches exact word lengths `1,2,...,n`.
The only pruning removes two consecutive reversals of the same length. Such a
pair is the identity, so deleting it preserves the endpoint and strictly
improves the accounting. It cannot occur in a shortest paying word.

The retained products are:

- `data/hunter_paying_depth_exact.tsv`, the complete depth histogram;
- `data/hunter_paying_depth_max.tsv`, every maximum-depth state and witness;
- `data/hunter_paying_depth_max_orbits.tsv`, the exact symmetry quotient.

Reproduce them with

```bash
cc -O3 -std=c11 -Wall -Wextra -Wpedantic \
  src/audit_hunter_paying_depth.c -o audit_hunter_paying_depth
./audit_hunter_paying_depth 10 \
  --dump-max /tmp/hunter_paying_depth_max.tsv \
  > /tmp/hunter_paying_depth_exact.tsv
diff -u data/hunter_paying_depth_exact.tsv \
  /tmp/hunter_paying_depth_exact.tsv
diff -u data/hunter_paying_depth_max.tsv \
  /tmp/hunter_paying_depth_max.tsv
PYTHONPATH=src python3 src/summarize_hunter_paying_depth.py \
  /tmp/hunter_paying_depth_max.tsv \
  /tmp/hunter_paying_depth_max_orbits.tsv
diff -u data/hunter_paying_depth_max_orbits.tsv \
  /tmp/hunter_paying_depth_max_orbits.tsv
```

## 4. The second deepest orbit lifts to an arbitrary-length absorption word

The six-flip witness

```text
2,3,8,5,4,7
```

is not a ten-pancake accident. It is an arbitrary-length word identity.

Let `A` and `C` be existing Hunter blocks, let `Z` be any sequence of whole
runs, and let `X=(x,y)` and `Q=(q,q')` be free partner pairs. Suppose the
endpoint relations are compatible with the final runs

```text
A q' q
and
y x C.
```

Then, from

```text
A x q Z y q' C R,
```

write `a=|A|` and `z=|Z|`. The six prefix lengths

```text
a,
a+1,
a+z+4,
z+3,
z+2,
a+z+3
```

produce

```text
A q' q Z y x C R.
```

No reversal cuts `A`, `Z`, or `C`.

### Word proof

With a bar denoting reversal, the successive stacks are

```text
A x q Z y q' C R
bar(A) x q Z y q' C R
x A q Z y q' C R
q' y bar(Z) q bar(A) x C R
q Z y q' bar(A) x C R
y bar(Z) q q' bar(A) x C R
A q' q Z y x C R.
```

The four free singleton classes disappear. `Q` extends `A`, and `X` extends
`C`, so the number of blocks is unchanged. Therefore

```text
Delta S = -4,
Delta B = 0,
Delta nu = -6.
```

The potential drop pays the six flips exactly.

The canonical deepest representative

```text
0 1 | 7 | 3 | 5 4 | 6 | 2 | 8 9
```

is this lemma with `A=01`, `Z=54`, `C=89`, `x=7`, `q=3`, `y=6`, and
`q'=2`.

## 5. The first deepest orbit lifts to a nested three-pair relay

The other six-flip witness also generalizes. Let `A` and `B` be existing
blocks and let

```text
X=(x,x'), Q=(q,q'), Y=(y,y')
```

be three free partner pairs. Assume that the final junctions make

```text
bar(A) bar(B)
```

one run and make

```text
x' x y y'
```

one run. From

```text
A x q B y q' x' y' R,
```

write `a=|A|` and `b=|B|`. The six prefix lengths

```text
a+1,
a+b+2,
b+1,
a+b+3,
a+b+5,
a+b+3
```

produce

```text
bar(A) bar(B) q q' x' x y y' R.
```

Again, no reversal cuts either old block.

### Word proof

```text
A x q B y q' x' y' R
x bar(A) q B y q' x' y' R
bar(B) q A x y q' x' y' R
q B A x y q' x' y' R
y x bar(A) bar(B) q q' x' y' R
x' q' q B A x y y' R
bar(A) bar(B) q q' x' x y y' R.
```

Six singletons disappear. The old blocks `A,B` merge, `Q` becomes a block, and
`X,Y` become one combined block. Hence

```text
Delta S = -6,
Delta B = +1,
Delta nu = -7.
```

The word costs six and leaves one unit of surplus.

The canonical representative

```text
0 1 | 6 | 3 | 8 9 | 5 | 2 | 7 | 4
```

is obtained with `A=01`, `B=89`, `x=6`, `q=3`, `y=5`, `q'=2`, `x'=7`,
and `y'=4`.

`src/check_hunter_relay_macros.py` replays both identities over thousands of
independent chunk lengths and rejects any cut that enters a chunk.

## 6. What is now resolved

Two concrete questions are closed.

1. The exact all-state paying-depth distribution is known through `n=10`.
   Universal depth three is false, and the first complete obstruction occurs at
   `n=8`.
2. Every deepest `n=10` state belongs to one of two symmetry orbits, and both
   six-flip witnesses lift to legal arbitrary-length word identities with exact
   Hunter-potential accounting.

This changes the proof target. The next theorem should not try to extend the
frontier's depth-three observation verbatim. It should prove that every hard
state either admits a shorter paying macro or exposes one of these relay cells,
possibly after a controlled setup. The remaining missing statement is a
coverage theorem for arbitrary `n`, not a physical realization of the two
known deepest finite obstructions.
