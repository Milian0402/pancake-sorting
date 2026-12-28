# Executing a schedule at bounded extra cost

The input to this argument is one side of the [signed construction](BURNT.md), after separation and deletion. The cost of reaching a chosen initial order and the cost of joining the two sides are accounted for there. Here we pay for **every rearrangement after that initial choice**, including restarts between groups.

The difficulty is that one block may have $2h$ bands. Preparing each block separately would introduce a factor of $h$ in the cost. Instead we look for many copies of one pattern that can share a preparation. We keep track of how many possible orders remain after each such batch. As long as enough orders survive, another batch can be found.

## The batching lemma

Use $n$ here for the number of items on this walk, denoted by $N$ in the main argument. Write $\ell(x)=\lfloor\log_2 x\rfloor$ for positive integers. A piece is a nonempty signed word, usable in either orientation. Its internal adjacencies are called bonds. We distinguish the two ends of each item. A visit names an internal cut and specifies which end of the cut must be on the left. The flip at that cut brings this end to the top. Consecutive visits of a block thus install a prescribed contact between the preceding output and the other end of the next cut.

Use the following hypotheses.

* There are $n$ distinctly labelled items and $u$ nonempty retained blocks, each with at most $2h$ visits, where $h\ge4$. Each visit uses a distinct initial bond. In the initial bonds and in the prescribed contacts, separately, each item end occurs at most once.
* Process the blocks in at most $L$ nonempty groups, $L\ge1$. At a group start the real pieces contain exactly the uncut initial bonds and the prescribed contacts of earlier groups. Other physical adjacencies are boundaries.
* Give each block a list of **bands**, signed intervals carrying nonempty lists of marked cuts. Together they contain each of the block's visits exactly once. Each block has a witnessing order and orientation of its bands in which all its visits work. Within a group these witnesses have the same pattern of visit numbers, signs and band breaks. At every such group start the bands of the group occur on distinct real pieces, one piece per band across the entire group.

The last condition concerns projections onto the current group's marked cuts. A visit erases its mark and reverses and turns over the preceding marks. Adding unmarked words to either end of a band leaves that projection intact. Thus one may use the entire containing piece, and may do so again when pieces are temporarily joined. See [extension of bands](lean/rate/Extension.lean), [placement at group starts](lean/rate/ProvedBoards.lean) and [the resulting protocol](lean/rate/StaticGroups.lean).

Suppose

$$
\ell(\ell(n))\ge 10000 h^3(\ell(h)+1)+10\ell(L).
$$

Then **some signed order of the initial pieces** admits an execution with one flip per visit and at most $2q$ additional flips, where

$$
q\le27u+16\lfloor n/h\rfloor.
$$

Here $q$ counts packet charges. In directed bond notation, if $X,Y$ are the initial and final stacks, $C$ the cuts and $M$ the prescribed contacts, the multiset identity is

$$
\operatorname{bonds}(Y)+C+D=\operatorname{bonds}(X)+M+E,
\qquad |D|\le4q.
$$

Each undirected bond is listed in both orientations. A preparation flip can lose at most two directed bonds. The extra bonds $E$ include incidental contacts across block boundaries. Adding identities and cancelling intermediate stacks proves the formula for a concatenation. This is the [walk invariant](lean/Splices.lean) in [LocalGroups.execute](lean/rate/Packets.lean).

In the application put $X_h=h^3(\ell(h)+1)$. There are at most $2^{209X_h}$ refined classes. For each of at most $2h$ entries record the visit number, a sign and a band-start bit. With a spare terminator the code fits in $(8h+1)^{2h}\le2^{32X_h}$ possibilities. Group by refined class and code, respecting class order. Thus $L=2^{256X_h}$ suffices, and $\ell(\ell(n))\ge20000X_h$ implies the displayed hypothesis. These are the bounds in [Grouping](lean/rate/Grouping.lean). The interface [Stages.execute](lean/rate/Staging.lean) rounds the charge up to $27(u+\lfloor n/h\rfloor)$.

## Rearranging many copies

A group has $k$ blocks and $r$ bands per block, $1\le r\le2h$. A **packet** is an interval of the projected list of marked pieces, reversible as a unit. Two facts let us execute many copies at once.

1. For any number of copies of a working pattern, there is a prescribed order of the copies in each of the $r$ columns, one column per band. Suppose that on projection to the chosen copies the columns occur consecutively in any order, with a uniform orientation per column. A reversed column must show its prescribed order backwards. Then the projection can be divided into at most $a=2(r+1)3^{2r}$ packets whose signed rearrangement permits all the copies to run consecutively with no intervening preparations.
2. Any signed rearrangement of $q$ packets costs at most $2q$ preparation flips. For one block simply use its $r$ bands as separate packets.

### Why one preparation can serve arbitrarily many copies

Mark the $r+1$ unmarked gaps before, between and after the $r$ bands in a working display. No visit cuts inside a gap. On projection to these gaps, running one copy acts by a fixed signed permutation $\pi$. Its value depends only on the pattern of visits, signs and band breaks. The gaps may contain any material for future copies.

We need a list of signed slots in each gap. Each slot names a band index and can hold a list of copies of that band. Require two properties.

* After the gaps move by $\pi$, the concatenated slot list is unchanged. Reversing a gap reverses its list and changes every sign.
* At every boundary $i$ between two successive gaps, the last slot of the left gap or the first slot of the right gap names band $i$ with positive sign.

Here is the [tile construction of Qin, Sun and Wang](https://arxiv.org/abs/2612.29200v1). Start with one tile per gap and distinguish both ends of every tile. List the ends in reading order. At each position, map the end originally there to the end occupying that position after the gaps move, reversing tiles as necessary. This gives a permutation $\sigma$ of the ends. Color each end by its orbit under $\sigma$. The concatenated color list is therefore unchanged by the move.

Form a multigraph on colors. Each boundary gives an edge between the colors at its two facing ends. In a forest, root each tree and assign each edge its child color. This gives distinct colors to the boundaries. Each tile now supplies two slots. Assign a band index to its chosen color and choose its sign so the slot facing the boundary is positive. Use opposite sign conventions at a tile's left and right ends, so turning a tile reverses and negates its two slots. Unused colors can be assigned arbitrarily. This proves both properties in the forest case.

If the graph contains a cycle, orient a simple cycle, allowing loops and parallel edges. Each participating orbit has two distinguished ends, one on the incoming edge and one on the outgoing edge. Mark the arc of that orbit starting immediately after the incoming end and ending at the outgoing end, inclusive, in the order of $\sigma$. Leave other orbits unmarked. Insert a new tile immediately outside each marked end, in its own gap. Thus each old tile gives at most three tiles.

To check what this achieves, keep the old colors temporarily and give all new ends one fresh color. The mark at a position differs from the arriving mark only at the two facing ends of each cycle boundary. There the marks exchange places. Thus a new tile shifts from one side of that boundary to the other, leaving the concatenated color list unchanged. At each participating orbit the incoming end remains unmarked, so every old boundary color still occurs. At least one new color now faces a boundary. Recomputing the orbits can only split these colors, since the current coloring is invariant. The number of distinct colors facing boundaries has strictly increased. There are only $2r$ such positions, so after at most $2r$ widenings we have the required assignment. This proves the bound of $2(r+1)3^{2r}$ slots. See [marking](lean/Boundary.lean), [cancellation](lean/Seams.lean), [preservation of colors](lean/Selection.lean) and [general_pattern](lean/AnyTiles.lean).

Fill the slots **backwards** from the last copy, starting with empty lists. Given the layout for the remaining copies, pull it back through $\pi$. At each boundary, add the current band to the facing end of the positive slot assigned to it. Executing that copy erases its marks and carries the gaps through $\pi$, leaving the required later layout on projection. Each slot holds only copies of one band index. Read a negative slot backwards and turn its bands over to put them in the reference orientation. Concatenating the slots for each index gives the prescribed column order. Cutting these columns at the slot boundaries gives at most $a$ nonempty packets, even if a whole column is turned over. This is [Pattern.columns_packets](lean/Tiles.lean) and [Batch.execute](lean/Batching.lean).

### Why two flips per packet suffice

Name packets by target order with positive signs in the target. Write $\overline X$ for a turned word. A pair $i,i+1$ or $-(i+1),-i$ can be contracted, and every subsequent flip of packet names lifts by flipping the whole contracted pair. Induct on the packet count.

* If the last target packet appears positively, flip through it and then flip the whole stack. This places it correctly at the bottom, so leave it there.
* Otherwise, if some packet is positive, take the largest positive index $i$. The stack contains $i$ and $-(i+1)$ in some order $x,y$. Flip through $y$, then flip the prefix ending just before the turned copy of $x$. This puts $y,\overline x$ together, giving the required pair in one of its two orientations.
* If all signs are negative and the absolute order is wrong, some $-(i+1)$ precedes $-i$. Flip through $-(i+1)$, then flip the prefix ending just before $-i$. This joins the two packets in reversed orientation.
* If all signs are negative in target order, flip the whole stack and then everything except its last packet. This moves the first packet to the bottom with its sign corrected and preserves the order and signs of all others. Repeat once per packet.

Skip empty flips. The first three cases reduce the number of packets by one at cost at most two, and the last case costs at most $2q$ directly. See [two_per_block](lean/Universal.lean) and [the two join operations](lean/Join.lean).

Lift a prefix flip of packet names to the physical stack by ending just before the next marked piece, or at the bottom. Intervening unmarked pieces travel with the prefix. [Receipt.prepare](lean/Receipt.lean) proves this lift. [Gate.perform](lean/rate/Subrounds.lean) follows it with the visits. Each visit opens the specified bond. Except at a block start, the newly installed bond is exactly the prescribed one.

### Counting the possible histories

We need a bound on how many histories can lead to one result. In a step processing $s$ copies for $q$ charges, fix one execution per choice of starting state and ordered list of copies. Given the resulting state, each last visit can be undone. The exposed top end identifies its cut uniquely, and the other end fixes the prefix to turn back. The number of visits is known from the common pattern and $s$. This recovers the ordered copies and hence the preceding processed set. The previous piece inventory now determines the selected pieces, since each has at least one of the selected cuts. Mark both extreme items of each such piece. For each preparation flip, record how many marked positions lie in the prefix just turned. The next marked position, or the bottom, makes this reversible, even when the marked pieces had unmarked padding. There are at most $2sr$ marks and $2q$ records. Encode each count by one more than its value and pad with zeros up to $2q$ digits. In base $2sr+2$, the record needs at most

$$
b(s,q)=(2sr+2)2q
$$

bits. Thus the multiplicity is at most $2^{b(s,q)}$. See [Visit.undo, Setup.undo and Table.decoder](lean/Receipt.lean). Here the state includes the processed set and the signed order of the resulting pieces. The inventory fixes those pieces up to turning and permuting them.

## Restarting on a small number of pieces

Set $T=h^2$, $P=hT$ and

$$
g=8(T+1)h^2 L+8h.
$$

The [fixed graph](lean/rate/Fixed.lean) has the items as vertices and includes all initial bonds and planned contacts. It has degree at most four. Designate some physical boundaries as good, requiring that no closed walk of length at most $g+1$ traverses a nonempty list of distinct good boundaries using otherwise fixed edges. Cycles entirely in the fixed graph are allowed. The remaining boundaries are exceptional. Adding good boundaries brings the degree to at most six.

**Restoring good boundaries.** Some good boundaries may already be frozen into larger pieces. Scan a uniform signed order of the $j$ pieces, adding a new boundary only if its ends are at distance greater than $g$ in the graph so far. If a forbidden walk appeared, removing its last added boundary would give a path of length at most $g$ that was already present when that boundary was added. With $l$ pieces available the conditional probability of refusal is at most $F/l$, where $F=6^{g+2}$. Indeed, a refused next piece starts in a ball of radius $g$, and different pieces have disjoint item sets.

For any $t\ge1$ specified refusals the product of the denominators is at least $t!$. Taking a union bound, the fraction with at least $t$ refusals is at most

$$
\binom jt F^t/t!\le (Fn)^t/(t!)^2\le (16Fn/t^2)^t.
$$

The last estimate uses $t!\ge(t/4)^t$. Consequently any family of at least $2^{-tH}2^j j!$ orders contains one with fewer than $t$ refusals whenever

$$
16Fn \cdot 2^{H+1}\le t^2. \qquad (1)
$$

This applies even when the family is biased, since we counted failures among **all** orders. See [Scan](lean/rate/Scan.lean), [Protected](lean/rate/Protected.lean) and [Exposure.rare](lean/rate/Refusal.lean).

**Freezing a large group.** Call a group large if $n\le kh^2L$. Suppose there are at most $e$ exceptional boundaries. We show that all but $10k$ good boundaries can be frozen for this group. At most $1+e+10k$ larger pieces will then need rearranging.

Independently assign each block a uniform subround in $1,\ldots,T$. Independently flag with probability $1/h$ each good boundary incident with a piece carrying a band of the group. There are at most $2rk$ such boundaries. For every subround form the provisional graph after the blocks with smaller numbers, adding all unflagged good boundaries. Also form the graph after the last subround. The real pieces alone form paths. In fact each block operates on its own distinct pieces and its witnessing run produces those paths by cutting and installing contacts. Good boundaries use free ends, so the provisional components are paths or cycles.

Choose a marked item incident to a visit of each band. At each subround consider just its own marks. Request the following deletions from the good boundaries, effective for the entire group.

* Delete the flagged boundaries. Their expected number is at most $2rk/h\le4k$.
* Open every provisional cycle at a good boundary. Each uses a good boundary and has length greater than $g$, so at most $(T+1)n/g\le k$ deletions suffice.
* Separate consecutive marks on each path or around each cycle, whenever there are at least two marks. The intervening arc has a good boundary because the real pieces are distinct. If both marks belong to the same block, its cuts and contacts give a fixed walk between them of length at most $4h$. Thus the arc has length greater than $g-4h$. The arcs in each graph are edge-disjoint, giving at most $Tn/(g-4h)\le k$ such requests.

For marks of **different** blocks, fix one of the $2rk$ departure directions and condition on the starting block's number. Explore the provisional path. The first entry into another block's pieces must cross an original good boundary incident with one of those pieces, since all contacts of that block are internal to its own pieces. For an upper bound, ignore flags except at first entries into new blocks. Deleting other flagged boundaries can only stop the walk earlier. The block numbers exposed so far determine the next entry boundary. Stop if that boundary is flagged or if the path ends or returns. Otherwise reveal the new block’s number and count a success as soon as it matches the starting number, even if the walk has yet to reach a mark there. The conditional probability of a match is $1/T$. Thus the probability of reaching a different block’s mark is at most

$$
\sum_{s\ge1}(1-1/h)^s/T\le h/T.
$$

Indeed, the first $s$ new entries need distinct unflagged boundaries, and a matching number is necessary for the new block to supply the next mark. The expected number of these requests is at most $2rkh/T\le4k$. [FirstEntry](lean/rate/FirstEntry.lean) and [the local bond rule](lean/rate/LocalBonds.lean) formalize this deferred exposure.

Hence some outcome requests at most $10k$ deletions in total. Make all requests on the original provisional graphs before deleting anything. Further deletions only split paths or open cycles. In each subround the remaining frozen boundaries now give larger pieces with at most one active band apiece. They retain the same working type. Each completed block removes one more cut than the number of contacts it installs, so the number of larger pieces increases by one. The new inventory is exactly the next graph with the same deletions. The physical construction is in [Boards](lean/rate/Boards.lean), [Freezing](lean/rate/Freezing.lean) and [FrozenPieces](lean/rate/FrozenPieces.lean).

## Finding enough batches

Restart with every signed order of the larger pieces available. We will choose the particular starting order only after finding a successful path. With $j$ larger pieces, keep a family of reachable states of size at least

$$
2^{-d}N_j,\qquad N_j=2^j j!.
$$

Initially $d=0$. Within a subround, $m$ blocks remain to be processed and $j\ge rm$. Different processed sets can occur in the same family. All states have the same processed set at the end of the subround, so the bound then counts distinct orders of one inventory.

**An ordered grid estimate.** Specify one linear order of $a$ labels for each of $r$ axes. A pattern is a choice of $a$ points whose coordinates are strictly ordered as prescribed on every axis. Require also that the coordinate ranges used by the different axes be pairwise disjoint as intervals of numbers. Put

$$
s=2a^2,\qquad C=s^{r-1}(2r s^{a+1})^{r-1}a.
$$

In a grid of side $B^2$, any set of more than $(C+r^2)B^{2r-1}$ points contains such a separated pattern.

Here is the [block argument](lean/rate/Ordered.lean) following Klazar and Marcus. Without the separation requirement, let $f_i(x)$ be the largest size avoiding a prescribed pattern in dimension $i$, maximized over orders. We have $f_1(x)\le a$. Partition each axis of a grid of side $sx$ into $x$ intervals of length $s$. Occupied boxes avoid the pattern at the coarse scale. A box using fewer than $a$ values on every axis contributes at most $(a-1)^i$ points. For each other box specify a thick axis, its interval and $a$ values used there. For any one specification the projected boxes avoid the pattern on the remaining axes, since otherwise the specified values would supply the missing order. Therefore

$$
f_i(sx)\le(a-1)^i f_i(x)+i x s^a s^i f_{i-1}(x).
$$

For $i\ge2$, $(a-1)^i/s^{i-1}\le1/2$. Induction on dimension and on powers of $s$ gives $f_i(x)\le a(2r s^{a+1})^{i-1}x^{i-1}$ for those powers and $i\le r$. Rounding up gives $f_r(x)\le Cx^{r-1}$. Now divide each axis of side $B^2$ into $B$ consecutive intervals of length $B$. At most $r^2B^{2r-1}$ tuples repeat an interval on two axes. In each remaining box any pattern is separated, so summing the ordinary bound over at most $B^r$ boxes proves the estimate.

**A full step.** When $mP>k$ we process $a$ copies at once. Define

$$
c=1+\ell(8^r(C+r^2)),\quad
y=1+\left\lfloor\frac{d+3k+1}{\lfloor m/2\rfloor}\right\rfloor,\quad
B=2^{c+y},\quad \kappa=B^2,
$$

$$
W=2(2\kappa)^r=2^w,\qquad
w=1+r(1+2(c+y)),\qquad \tau=\lfloor m/W\rfloor.
$$

We check $2a\le m$ and $W\le m$ below. Divide the $j$ ranks into bins of width $\lfloor j/\kappa\rfloor+1$, using at most $\kappa$ bins. Record each block's $r$ bin numbers. Call a tuple heavy if at least $2^r\tau$ blocks use it. Light tuples cover at most $\kappa^r2^r\tau\le m/2$ blocks.

If the number of heavy tuples exceeds $S=2^r(C+r^2)B^{2r-1}$, assign each heavy tuple a sign vector occurring at least $\tau$ times there. One sign vector supplies enough tuples for the grid estimate. Use the orders prescribed by the packet lemma, reversing the appropriate columns. Separation places whole columns in disjoint rank ranges. Taking one block from each selected tuple gives at least $\tau^a$ distinct ordered batches. [Patterns](lean/rate/Patterns.lean) turns these choices into physical packet orders.

For a fixed processed set, expose the ranks of $\lfloor m/2\rfloor$ specified blocks in a uniform signed order. At most $r\lfloor m/2\rfloor\le j/2$ ranks are exposed, so at least $j/2$ remain available at each draw, and the bin width is at most $2j/\kappa$. The ranks here identify pieces, independently of their orientations. Thus for a fixed set of at most $S$ tuples the conditional chance of a hit per block is at most

$$
S(4/\kappa)^r\le2^{-y}.
$$

If the heavy support is too small, at least $\lfloor m/2\rfloor$ blocks hit such a set. There are at most $2^k$ processed sets, $2^m$ choices of specified blocks and $2^{\kappa^r}$ tuple sets. The total number of failing states is at most

$$
N_j \cdot 2^{k+m+\kappa^r-y\lfloor m/2\rfloor}\le N_j \cdot 2^{-d-1},
$$

using $\kappa^r\le m\le k$. This is at most half the retained family. See [scarcity](lean/rate/Bins.lean) and [many](lean/rate/Subrounds.lean).

Every remaining state supplies at least $\tau^a$ choices. These choices pay for the growth in the number of possible states as the piece count increases. Divide the number of state–batch pairs by the multiplicity bound $2^{b(a,a)}$ and use $N_{j+a}/N_j\le(2n)^a$. Put $G=1+\ell(8h^5L)$. Since $8n\le m2^G$ and $\tau\ge m/(2W)$, we may update the loss to

$$
d'=d+1+b(a,a)+a(G+w). \qquad (2)
$$

**The tail.** When $mP\le k$, process the remaining blocks individually using all $m!$ possible orders. The multiplicity bound applies at each step. The total density loss factor is at most

$$
\frac{(2n)^m 2^{m b(1,r)}}{m!}\le2^{k(G+3+b(1,r))}.
$$

Indeed $2m\le k$, $2n\le(k-m)2^{G+2}$, and $(k-m)^m/m!\le\binom{k}{m}\le2^k$. This factorial is essential to avoid a term of order $m\log n$ in the loss. [Sweep.expand and tail_charge](lean/rate/Subrounds.lean) give the two estimates.

## Uniform control of the loss

Use the following quantities, fixed before starting the group.

$$
\begin{aligned}
p&=1+32r,\\
R&=1+b(a,a)+G+1+r(1+2c)+G+3+b(1,r),\\
A&=(2P)^p,\qquad H=R(2A)^T.
\end{aligned}
$$

In a full step write $Z=d+kR$. Since $m\ge2$ and $m\le k$, the definition of $y$ gives $my\le3(d+3k+1)+m\le16(d+k)\le16Z$. The terms of (2) independent of $y$ add at most $aR$ to $Z$. The remaining term is $2ray$. Consequently

$$
d'+kR\le Z(1+pa/m),\qquad
(d'+kR)(m-a)^p\le Zm^p.
$$

The second inequality follows from $(1-a/m)^{-p}\ge1+pa/m$. If $k\ge2aP$, every full step leaves $m-a\ge k/(2P)$. Telescoping within a subround multiplies $Z$ by at most $A$. Its tail adds at most $kR$, so the whole subround multiplies $Z$ by at most $2A$. There are at most $T$ subrounds. Starting from $Z=kR$ gives $d\le kH$ throughout. This is the invariant of [Restarts](lean/rate/Restarts.lean).

For clarity, the following verifies the size checks before any step uses them. Put $l=\ell(L)$ and

$$
J=1+r\bigl(1+2(c+16P(H+1))\bigr).
$$

The definitions give

$$
\begin{aligned}
a&\le2^{12h},\qquad b(a,a), b(1,r)\le2^{30h},\qquad c\le2^{100h},\\
R&\le2^{220h+2l},\qquad (2A)^T\le2^{300X_h},\\
J&\le2^{300X_h+400h+2l}.
\end{aligned}
$$

For example $G\le5h+l+5$, $p\le65h$ and $\log_2(2P)\le4(\ell(h)+1)$. For $c$ use $\log_2 C=(r-1)((a+2)\log_2 s+\log_2(2r))+\log_2 a$. These bounds follow by substitution, with the integer estimates in [Room](lean/rate/Room.lean).

In detail, put $U=2^{300X_h+400h+2l}$. Both $J$ and $4+3(g+2)+2h+l+1+H+1$ are at most $U$ by the bounds above. The threshold gives $\log_2 n\ge2^{10000X_h+10l}\ge4U$. As $n\le kh^2L$, we have $\log_2 k\ge\log_2 n-2h-l-1$. Hence

$$
k\ge2aP,\qquad k\ge P2^J,\qquad
k^2\ge16Fn \cdot 2^{H+1}.
$$

The last inequality uses $\log_2 F\le3(g+2)$. Before the next full step the loss bound for the steps already taken gives $y\le16P(H+1)$ by $mP>k$ and $my\le16(d+k)$. Thus $w\le J$ and $W\le m$. This proves the size checks inductively. Condition (1) now applies to the final family with $t=k$. It also applies to the initial, unrestricted order with $t=\lfloor n/h\rfloor$ and loss zero, since this $t$ satisfies $n\le th^2 L$.

## Paying for the execution

Within a large group, full batches use at most $k$ charges in total. Each tail uses at most $rk/P$, and $Trk/P\le2k$. Thus [Session.complete](lean/rate/Restarts.lean) gives at most $3k$ charges and a family rich enough to leave fewer than $k$ exceptional boundaries. Restore the frozen boundaries to the good set. Trace back one successful order to its starting order. This works because each step retained only reachable successors, as formalized by the [physical sequence of subrounds](lean/rate/PhysicalSeries.lean). To reach that start from the actual stack, [reorder_blocks](lean/Sorting.lean) uses at most three flips per larger piece. Allow two charges per piece. The group charge and the outgoing exceptional allowance $e'=k$ satisfy

$$
q_{\mathrm{group}}+2e'\le2(1+e+10k)+3k+2k\le2e+27k.
$$

A small group uses at most $rk\le2hk$ charges by processing singly. Retain the surviving good boundaries. At most two old boundaries per charge are lost, and each processed block increases the boundary count by one. Thus $e'=e+6hk$ suffices, giving $q_{\mathrm{group}}+2e'\le2e+14hk$. See [SmallSeams](lean/rate/SmallSeams.lean) and [SmallGroup](lean/rate/SmallGroup.lean).

Write $v$ for the number of blocks in small groups. There are at most $L$ groups and each small group has $kh^2 L<n$, so $hv\le\lfloor n/h\rfloor$. Start with $e=\lfloor n/h\rfloor$ and sum the two inequalities. The exceptional allowances telescope, leaving

$$
q\le27u+14hv+2\lfloor n/h\rfloor\le27u+16\lfloor n/h\rfloor.
$$

At the final checkpoint no visits, cuts or contacts remain due. [Protocol.run and LocalGroups.execute](lean/rate/Packets.lean) concatenate the witnessed paths and give the claimed walk.
