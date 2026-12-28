# The burnt pancake diameter

A signed stack contains one of $i,-i$ for every $1\le i\le n$. Read it from the top. The absolute value gives the pancake’s size and the sign gives its orientation. A flip reverses any nonempty prefix and changes the sign of each entry in it. Write $B_n$ for the largest distance between two such stacks, counting one move per flip.

**Theorem.** For every $n$, $2B_n\ge 3n-3$. As $n$ tends to infinity,

$$
B_n=\frac{3n}{2}
  +O\left(n\left(\frac{\log\log\log n}{\log\log n}\right)^{1/3}\right).
$$

The lower bound follows one hard stack, $(-1,-2,\ldots,-n)$. For the upper bound we work from **both** stacks toward a common arrangement. Two walks with roughly $n$ visits apiece would cost $2n$. Preserving about $n/2$ adjacencies across the two walks saves that many visits. The hard part is arranging the walks so the cost of preparing the flips and connecting their endpoints is sublinear.

Two appendices prove [how to choose the visits](SCHEDULE.md) and [how to execute them in batches](BATCHING.md). This chapter gives the lower bound, states what each argument supplies, and proves how they fit together.

## 1. A stack that forces the coefficient

It is enough to sort to $(1,\ldots,n)$. For a target $Q=(q_1,\ldots,q_n)$ the substitution $i\mapsto q_i$, $-i\mapsto -q_i$ is a bijection commuting with every flip. Its inverse takes $Q$ to the positive identity and an arbitrary source to another valid source. Thus the least uniform sorting budget equals the all-pairs diameter.

For adjacent entries $a,b$ assign an edge value $+1$ if $b=a+1$, $-1$ if $b=a-1$, and zero otherwise. Write $e_1,\ldots,e_{n-1}$ for these values. Put $s(u,v)=u$ when $u=v$ and zero otherwise. Define

$$
\Phi=2\sum_i e_i+\sum_i s(e_i,e_{i+1})+e_1,
$$

where the second sum runs over consecutive edges and a missing edge is zero. In a run of equal nonzero edges, each continuation earns one extra unit with its own sign. The top correction $e_1$ pays for a change in which end of a prefix is on top.

**One flip raises $\Phi$ by at most four.** An internal edge $(a,b)$ becomes $(-b,-a)$ with unchanged value. So a whole-stack flip just reverses the edge list and can change the last term by at most two.

For a proper prefix of length at least two, let $p,q$ be its first and last internal edge values, $x$ the edge across the cut and $d$ the first edge value inside the suffix. The two internal scores are unchanged by turning over the prefix. Subtract these scores and the invariant sum $p+q$. The part left over, both before and after, has the form

$$
2x+s(q,x)+s(x,d)-q .
$$

This lies between $d-2$ and $d+2$. Indeed, two consecutive nonzero edges cannot have opposite signs, since that would repeat an entry. When $x=1$, both neighbors are zero or one and the expression equals $d+2$. When $x=-1$ it equals $d-2$. For $x=0$ it is just $-q$. The suffix and hence $d$ stay fixed, proving the claim for these flips.

For a length-one flip with a nonempty suffix, the changing part is $3x+s(x,d)$. A jump from $x=-1$ to $x=1$ would require the second entry to equal both $a-1$ and $-a+1$, hence zero. Every other increase is at most four.

On $(-1,-2,\ldots,-n)$ and $(1,2,\ldots,n)$ the potential is respectively $-3(n-1)$ and $3(n-1)$ for $n\ge1$. A sorting path of $m$ flips therefore has $4m\ge6(n-1)$. The empty case is immediate. This simplified version of [Cibulka’s potential](https://arxiv.org/abs/0901.3119) suffices to rule out every leading coefficient smaller than $3/2$.

[Formal details of the potential](lean/Limit.lean) · [Relabeling arbitrary targets](lean/rate/PairDiameter.lean)

## 2. What one visit buys

Give each item two named ends. Reading $+i$ from left to right displays $+i$ then $-i$, while $-i$ displays them in the opposite order. A bond is the unordered pair of touching ends. For example, the adjacency $(2,-5)$ gives the same bond as $(5,-2)$. A flip can sever only the bond at its cut. Everywhere else it either leaves an adjacency alone or reverses its order and changes both signs, preserving the touching ends.

Contract every bond common to the input $P$ and target $Q$. These bonds form disjoint paths, since they are a subset of the input path. Each path occurs in both stacks in the same orientation or turned over as a whole. It becomes a single signed item. Flipping through it means flipping through its whole expanded length, so any walk on the $N$ contracted items lifts at the same cost. The two new orders have no common bond. One can always sort $N$ signed items in at most $3N$ flips by placing them from the bottom up. Bring the required item to the top, correct its sign there if needed, then turn over the unsettled prefix to put it in position. Skip redundant moves. The same argument rearranges any collection of intact signed pieces.

Call the input bonds red and the target bonds blue. A **visit** cuts a specified bond. The end just above the cut, called the output, becomes the new top. At the next visit this end meets the end just below the new cut, called its input. For example,

$$
(1,2,3,4)\ \longrightarrow\ (-1,2,3,4)\ \longrightarrow\ (-3,-2,1,4)
$$

uses lengths one and three. The second flip joins $1$ to $4$. The two visits removed two old bonds and created one specified contact. The bond made on the first flip depends on the original top and plays no part in this count.

A **row** of $r$ visits prescribes $r-1$ such contacts. Its first input and last output are free. Give these ends roles $-$ and $+$ respectively. The direction of a row matters, since a visit must find its output above the cut. A row works if some signed ordering of the current pieces permits the required visits. Here a piece is an interval whose internal bonds are still required. Other adjacencies can be ignored when testing the row. A schedule assigns rows to successive time classes. The initial [row test](lean/rate/Unjoined.lean) must work under **every refinement** that respects strict class order. When testing a row, retain the fixed bonds, contacts of strictly earlier rows and cuts of strictly later rows. Temporarily omit all bonds scheduled to open at the current time. The remaining connections tell us which marked cuts must be displayed together on one piece and in what relative orientation. They must permit the chosen direction. Section 5 turns these individual tests into displays on disjoint pieces. So far there is no budget for rearrangements between rows.

## 3. The schedule estimate

Write $L(x)=\lfloor\log_2 x\rfloor$ for $x\ge1$, and put $L(0)=0$. Choose an integer $h\ge4$ with

$$
L(L(N))\ge C_0 h^3(1+L(h))
$$

for a sufficiently large absolute constant $C_0$. For now suppose $n\le4N$. We use the following output of the [schedule construction](SCHEDULE.md). All constants multiplying $N/h$ below are independent of $h$.

* Choose a set $E$ of blue bonds and a set $F$ of red bonds using distinct ends. Keep $F$ intact on the input and install $E$ there by visits. On the target keep $E$ intact and install $F$. Some cuts are split initially. The other cuts outside the kept sets are visited once. Each row has at most $h$ visits.
* Let $\lambda,\mu$ count the starting pieces on the two sides. For each end with roles on both sides, record the pair of class numbers, its **cell**, and the two role signs. In each cell sum the signs separately for the two walks. Let $\Delta$ be the sum of the absolute values of all these sums. The number of [classes on either walk](lean/rate/Classes.lean) and the number of cells are each at most $2^{O(h^3(1+L(h)))}$.
* With $s=|E|+|F|$, the choice can achieve the following bound for any fixed absolute cost weight $a\ge1$, with the error constant allowed to depend on $a$.

$$
\frac N2-s+a(\lambda+\mu+\Delta)\ \le\ O_a(N/h).
$$

Here $E,F$ are the **surviving** sets, called $E',F'$ in the schedule construction. If $T$ is the withdrawal charge, we lose $O(T)$ of the original contacts and have $\lambda+\mu=O(N/h+T)$ when $n\le4N$. Removing the missing roles from the original discrepancy $\Delta_0$ gives [the estimate](lean/Ends.lean) $\Delta\le\Delta_0+4(\lambda+\mu)$. The schedule's expectation bounds therefore imply the displayed estimate. To see why this form matters, a large number of contacts and a small imbalance might occur on different trials. A bound for the **average of the combined expression** gives one trial meeting the combined bound. We choose $a$ after bounding the cost of the remaining steps. Lean fixes a sufficient weight, charges withdrawn contacts and missing roles separately, and uses a single good trial in [the clock argument](lean/rate/Application.lean).

The main saving is now visible. The red walk visits at most $N-|F|$ cuts and the blue walk at most $N-|E|$. Their total is at most $2N-s$. There may still be linearly many rows. Paying even one extra flip per row could remove the saving.

## 4. Use the same joins on both walks

Put $H=N-s$. The $s$ prescribed bonds occupy $2s$ ends, leaving $2H$ ends free. An end without a role on a given walk can be accounted for at a starting piece boundary on that side. This costs at most $2\lambda+2\mu$ ends. Pair the other ends within their cells, requiring opposite signs in **both** coordinates. A pair therefore directs an output to an input on each walk. The directions on the two walks may differ.

If a cell has signed sums $u,v$, its excess of $++$ over $--$ is $(u+v)/2$, and its excess of $+-$ over $-+$ is $(u-v)/2$. Pairing by counts alone leaves at most $|u|+|v|$ unmatched ends.

We need one precaution to preserve the geometry. On each side contract the bonds kept permanently there. Form a graph on the resulting items containing the cuts to be visited, the contacts to be installed and every join accepted so far. Each of the two ends of an item has at most one old edge and one new one, so the degree is at most four. Count parallel edges separately. Set

$$
R=2h,\qquad \ell=2h\bigl(1+L(8hR)\bigr)R,\qquad g=\ell+2R.
$$

Only pair ends whose items are farther than $g$ apart in **each** graph. A ball of radius $g$ contains at most $5^g$ vertices, by allowing a stay or a choice of at most four edges per step. Thus at most $4\cdot 5^g$ ends are forbidden to one end across the two graphs. Within each complementary pair of sign types greedily match until no legal pair remains. If both lists are still nonempty, each has at most that many entries. If only one remains, the excess is already counted. There are two complementary pairs of sign types per cell. Each pair can leave at most $8\cdot 5^g$ unpaired ends beyond its numerical imbalance. For $M$ cells and accepted joins $D$ this gives

$$
2H-2|D|\le 2\lambda+2\mu+\Delta+16\cdot5^g M .
$$

Here $g=O(h^2(1+L(h)))$, so the last term is at most $N/h$ on increasing $C_0$. A closed trail of length at most $g$ cannot contain a join. Otherwise, remove the last join on the trail to have been accepted. The rest would have been a short path between its endpoints at that time.

[Matching and the distance test](lean/Pairing.lean) · [The two physical graphs](lean/rate/Frame.lean)

## 5. Turn rows into blocks that can actually run

The joins turn the rows on either walk into directed paths and cycles inside classes. Each row has at most one predecessor and one successor. On the input the number of rows equals the number of visits minus $|E|$, since every row makes one fewer contact than its visits. Hence it is at most $H$. On the target the same calculation exchanges $E,F$. Each path has one fewer join than rows and each cycle has equally many. Subtracting $|D|$ consequently gives at most $H-|D|$ paths on either side.

A cycle with at most $h$ visits would give a closed trail of length at most $2h$ containing a join. Simply alternate cuts and contacts along the cycle, counting joins as contacts. Thus opening one join per cycle costs at most $N/h$ joins. Now take consecutive whole rows along each list, closing a block as soon as it exceeds $h$ visits. Each block has at most $2h=R$ visits. Each list has at most one last short block. Across all lists, at most $N/h$ blocks have more than $h$ visits. The number of blocks on either walk is at most

$$
H-|D|+2N/h .
$$

We must still check that joining rows has not forced a new, impossible orientation. The support of a block is the trail of its cuts, contacts and internal joins, of length less than $2R$. Within an old class, color the blocks so that supports of the same color are more than $\ell$ apart. Greedy coloring uses at most $O(R5^\ell)$ colors, since the supports are edge-disjoint and the graph has bounded degree. Run the old classes in order and refine each by this coloring.

At the time of a color, outside the blocks of that color keep the contacts and joins of earlier blocks and the cuts of later blocks. At most two such outside edges meet an item. Indeed, each end belongs to at most one block and contributes at most one current edge. Thus an outside path starting at a support has at most two directions and no further branching.

**Break long outside paths cheaply.** Mark each block independently with probability $1/(2h)$. Discard the marked blocks. Also discard a block if some simple outside continuation of length $\ell$ from its support avoids all marked blocks. There are at most $4R$ tests per block. Each tested path uses edges from at least $\ell/R$ distinct blocks. Consequently the discard probability is at most

$$
\frac{1}{2h}+4R\left(1-\frac1{2h}\right)^{\ell/R}
 \le \frac{1}{2h}+4R \cdot 2^{-(1+L(8hR))}\le\frac1h .
$$

Weight by the number of visits in each block and sum. There is a choice discarding at most $N/h$ visits on each walk. Split the discarded cuts initially. Account for any lost common contact at the end.

Different surviving blocks of one color can no longer use the same piece. A shortest linking path of length at most $\ell$ would violate color separation. A longer one would begin with a surviving continuation of length $\ell$, contradicting the discard test. Within one block a new outside link, together with the support segment between its endpoints, gives a closed trail shorter than $g$. This includes the case of a repeated vertex with a zero-length outside link. Such a trail cannot use a join. If the two positions belong to [distinct original rows](lean/rate/Isolate.lean), their support segment crosses an internal join, a contradiction. For two positions of the [same row](lean/rate/MiddlePath.lean), the outside link uses no join. It uses only fixed bonds, earlier contacts and later cuts in the refined order. Extend the refinement to the discarded blocks by restoring their assigned times. This places every surviving link within the original row test of Section 2. Deleting links preserves a working display, since the separated pieces may still be displayed as before.

We may now concatenate those row displays in block order. Place the next display after the previous ones. Every earlier visit turns a prefix ending before this display, so it remains intact. Its first visit joins the preceding row’s final output to its own first input, as required.

[Blocking by total visits](lean/rate/TotalBlocks.lean) · [Outside paths and coloring](lean/rate/ShortHorizon.lean) · [Physical ordering](lean/rate/OrderedBlocks.lean)

## 6. Pay for the two walks and connect them

We now use [the batching argument](BATCHING.md). A band is the list of marked cuts on one piece in a working display. Record the class, visit indices, signs and band breaks. There are at most $\sum_{i=1}^{2h}4^i i!$ descriptions per refined class. With the clock and color bounds, the [full group count](lean/rate/Grouping.lean) is at most $2^{256h^3(1+L(h))}$. Thus the same double logarithm threshold suffices after choosing $C_0$ large enough.

For $u$ surviving blocks the batching argument gives a starting order and an execution with one flip per visit and at most $27u+16\lfloor N/h\rfloor$ packet charges. Each charge allows at most two extra flips and four missing **directed** bond records. These are separate costs. In the [bond accounting](lean/Splices.lean), an unordered bond is recorded in both orientations.

Put $b=\lambda+\mu+\Delta+N/h$. By the matching inequality, $H-|D|=O(b)$, so both walks together use $O(b)$ blocks. Here is the full cost.

1. Splitting the discarded cuts adds at most $2N/h$ starting pieces across both sides. Put the pieces into the chosen starting orders in $O(b)$ flips by the bottom-up procedure.
2. Execute both walks. They use at most $2N-s$ visits and $O(b)$ extra flips.
3. The final orders were meant to share $s+|D|=N-O(b)$ bonds. Opening cycles and cutting block boundaries lose at most a constant times the block count. Discarding a block of $r$ visits loses at most $r-1$ internal contacts and joins. The preparation damage costs another $O(b)$ bond records. Even counting the losses on both walks, at least $N-O(b)$ bonds remain common.
4. Contract these common bonds. Only $O(b)$ pieces remain, so $O(b)$ flips connect the two final orders. Follow the input walk, make this connection, then undo the target walk. Every flip is its own inverse.

Thus, for an absolute $a$ large enough, the total is at most

$$
2N-s+a(\lambda+\mu+\Delta)+O(N/h)
 \le \frac{3N}{2}+O(N/h).
$$

The last step uses the weighted estimate from Section 3. The formal proof [combines the two walks](lean/rate/Joining.lean) and [counts surviving bonds](lean/Ledger.lean). It can keep expanded labels in the bookkeeping, using $n/h$ in the overhead. When $n\le4N$ this changes only an absolute factor.

## 7. Recover the rate and the limit

If $N<n/4$, the crude $3N$ bound already suffices. Otherwise $L(L(N))$ is at most two units below $L(L(n))$ for large $n$. Absorb that shift and the overhead into one absolute constant $C\ge1$. For every integer $h\ge4$ we now have

$$
Ch^3(1+L(h))\le X=L(L(n))
\quad\Longrightarrow\quad
h(2B_n-3n)\le Cn .
$$

For large $n$ take the largest admissible $h$. Then $h\le X\le n$. The lower bound from Section 1 and the preceding inequality give $h |2B_n-3n|\le(C+3)n$. Since $h+1$ fails the test, $h+1\le 2h$ and $1+L(h+1)\le 2L(X)$ for large $X$, we have

$$
X<C(h+1)^3(1+L(h+1))\le 16Ch^3L(X).
$$

Multiplying by the cubed error gives the integer estimate checked in [Scale.lean](lean/rate/Scale.lean),

$$
|2B_n-3n|^3 X\le16C(C+3)^3 n^3 L(X).
$$

Taking cube roots proves the stated rate. Since $L(X)/X$ tends to zero, $B_n/n$ tends to $3/2$. The all-negative example shows why the leading constant cannot decrease. The argument determines the leading constant. It gives no claim of optimality for the error term or of exact extremality of the all-negative example at every size.

[Final theorem in Lean](lean/rate/SharpDiameter.lean) · [Mean distance](MEAN.md) · [Verification instructions](README.md#verify)
