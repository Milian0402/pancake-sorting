# Issue #20 version map

The absolute fastest possible coefficient is `15/14`. The strongest current
potential architecture remains

```text
Phi_max = P_15 + 15X - 176Q,
```

where

```text
P_15 = 15S + 30B + 2 - H - 3BB - 17T + 5E + 31U,
X    = total block-length excess outside a longest block,
Q    = fixed-origin anchored maximum packing of physically certified
       14-label tickets on the retained Amano family.
```

This is an envelope-preserving candidate, not yet a universal potential proof.
Every ticket transition must still prove the required packing exchange and
physical custody. The retained `Q` excludes tickets containing the fixed anchor
labels `1` and `n`; it is intentionally not target-rotation invariant.

The canonical coefficient ladder is:

| coefficient | recurrent repair allowance |
|---:|---:|
| `15/14` | none |
| `14/13` | one flip per 13 optimal cells |
| `13/12` | one per 6 |
| `12/11` | three per 11 |
| `11/10` | two per 5 |

## Equality-family kernel

The recurrent Amano construction is now physically closed for every even
`m>=4`. The generic FIFO word identity applies to an interior cell only while a
next queued batch exists. The final `k=m-2` cell is handled separately by exact
factorizations for `m mod 4=2` and `m mod 4=0`; in each case the stated suffix
sorts the resulting word and empties the queue. The retained checker replays
every even `m<=64` plus `m=1000`, with a focused regression through `m=100` and
at `m=998,1000`.

This closes custody and escrow accounting on the lower-bound equality family.
It does not provide the missing dispatcher from an arbitrary stack.

## Newly closed arbitrary-size class

Contract an all-block stack to its signed permutation of maximal target
intervals. If every breakpoint-graph cycle has length at most two, the
contraction is simple. Labarre and Cibulka's exact distance formula gives

```text
psrd <= ceil(3B/2).
```

For `B>=6`, even the worst hard-link count satisfies

```text
14 ceil(3B/2) <= 27B-22-H.
```

The exact signed base check covers `B<=5`. Therefore **every simple all-block
contraction pays under the original `P_15` for arbitrary run lengths and
arbitrary size**. This result does not spend ticket debt and is therefore
independent of `Q`.

## Extraction shortcut killed

The earlier `2k-3` interior extraction target was too strong. A target interval
inside a larger stack is linear, not cyclic. With one opaque spectator, exact
signed-prefix search gives:

| selected target interval | exact worst | proposed target |
|---:|---:|---:|
| 5 atoms | 9 | 7 |
| 6 atoms | 11 | 9 |
| 7 atoms | 13 | 11 |

Thus isolated spectator-independent `5 -> 1`, `6 -> 1`, and `7 -> 1` macros at
those costs do not exist. A successful dense-domino argument must use an
external anchor, merge spectator material, cut through a non-owned spectator,
or operate on a larger breakpoint component.

## Exact remaining theorem

The fastest route is now reduced to:

1. mixed-state entry into a physically guarded maximum-packed ticket;
2. ticket-preserving packing exchange and eventual discharge;
3. an all-block macro for **non-simple** signed contractions, equivalently
   contractions containing a breakpoint cycle of length at least three; and
4. a well-founded termination rank independent of potential accounting.

See `notebook/issue20-optimal-version-map.md` for the coefficient algebra and
`notebook/issue20-breakpoint-simple-case.md` for the new all-block theorem and
exact extraction refutation.
