# Exact 9-9i recurrence and a guarded replacement

## Result

The published six-flip `9-9i` action has exact fine returns of arbitrary
depth. This rules out every argument that assigns a fixed bound to the number
of repeats. The explicit depth-`k` source has `10k+7` pancakes and is emitted
by `src/audit_nested_9_9i_recurrence.py`.

The same construction also exposes the right replacement primitive. A
three-flip boundary action removes two singleton contributions and has
worst-case gain

```text
2*1799 - 3*1100 = 298.
```

It is available at every stage of the explicit recurrence family. This kills
that whole family immediately instead of paying its repeated deficit. It does
not yet prove that every possible `9-9i` hidden target exposes the guard.

## The arbitrary-depth family

Let `n_k=10k+7`. For `2 <= j <= k`, put `t_j=10j-6` and define

```text
N(j,k) =
  (t_j+3,t_j+2,t_j+8,t_j+1,t_j+5,t_j+4)
  N(j+1,k)
  (t_j,t_j+7,t_j+6),

N(k+1,k) = empty.
```

Then define

```text
S_k =
  (1,2,10,11,3,n_k-1,0,7,6,12,5,9,8)
  N(2,k)
  (4,n_k-3,n_k-2)
  (10k+3,10k-7,...,13).
```

The displayed intervals are disjoint and their union is
`{0,...,n_k-1}`, so `S_k` is a permutation. With canonical outer roles

```text
A=0, B=1, C=2, D=3, E=4, H=n_k-2, I=n_k-1,
```

it matches the exact `9-9i` source. Direct symbolic substitution in the six
archived reversals peels one `N` layer. At stage `j`, the new tracked roles are
the old roles plus ten along the target cycle, while the previously merged
core stays inside a later elastic interval. Induction on `j` therefore gives
exactly `k` fine returns. For every `k>=2`, all `k+1` archived actions before
the final exit have gain `-11` at `(1799,2395,1100)`.

The audit and independent verifier replay this identity concretely through a
chosen depth. The recursive formulas, rather than the chosen check depth, are
the all-`k` proof.

## Three-boundary replacement lemma

Consider any concrete run word

```text
P  G  D  Q  M  T  W,
```

with these conditions:

1. `P` and `Q` are nonsingleton maximal runs;
2. `G` and `M` are nonempty words of whole maximal runs;
3. `D` is a singleton and the bottom endpoint of `P` is its target partner;
4. the bottom endpoint of the last run in `G` is a target partner of the top
   endpoint of `T`;
5. the last run in `G` and `T` are not both singletons.

Reverse the prefixes ending at these three original boundaries:

```text
after P, before D, before T.
```

The first new junction is between the old top of `P` and the old top of `G`.
It may merge, but no later cut splits it because the second reversal contains
all of `P G`.

The second new junction is the guaranteed block-singleton merge `P-D`. The
third is the guaranteed `G-T` merge. Condition 5 makes the latter at least a
singleton-block merge. Every internal adjacency in `G`, `Q`, and `M` is only
reversed and all other spectators are untouched. Hence the run-potential drop
is at least two singleton weights. The score is at least `298`; an accidental
first merge only lowers the final potential further.

This proof permits arbitrary block lengths and arbitrary spectator words. Its
cuts are observable run boundaries, not hard-coded pancake positions.

## What remains

The useful CEGAR split is now specific: reveal whether the hidden target path
contains the `G-T` attachment with at least one block. On a yes branch, run the
guarded replacement. On a no branch, retain the negative observation and
analyze the published successor. The next proof obligation is that repeated
negative branches cannot form another nonpaying recurrent class, or that a
second guarded action closes the resulting critical class.

The first return history has since been enumerated into twelve positional
modes. Four have fixed policies that repair the incoming deficit. A
conservative two-relation product has 155 order modes; 73 admit an independently
replayed five-flip relay with gain `493`, while 82 have no fixed path through
six flips. The unresolved product includes histories that may be physically
incompatible. The correct next step is to compute the exact image of two
successive six-flip returns and intersect it with those 82 modes.
