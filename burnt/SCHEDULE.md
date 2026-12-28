# Scheduling the two signed stacks

This appendix constructs the rows used in [the diameter proof](BURNT.md). The hard choice is **when to commit to a traversal direction**. An input row can be forced by an earlier contact, even by a contact in the same dependency cycle. The choice has to work with local information, since the averaging argument at the end needs to control correlations between rows.

Start on the target stack, pairing compatible visits. The unpaired cuts then prescribe paths of visits on the input. We thin these paths to keep the direction choices local, resolve the resulting cycles, and finally choose times for the rows. The last step balances the free ends so that the two walks can install almost all their remaining joins in common.

## The schedule to be constructed

Let $P,Q$ be signed stacks on the same $n$ labels. A signed item $a$ shows the ends $a,-a$ from left to right. Thus the adjacency $a,b$ uses the unordered pair of ends $\lbrace -a,b \rbrace$. Turning a piece over reverses its order and negates its entries, preserving all these unordered pairs. For example, $[3,-2]$ and $[2,-3]$ both use $\lbrace -3,-2 \rbrace$. All statements about left and right below refer to a specified display of the pieces.

Contract common adjacencies, leaving $N$ items. Call the remaining cuts of $P$ red and those of $Q$ blue. The construction is needed in the range $n\le 4N$, with $h\ge4$ an integer and $\log_2\log_2 N$ sufficiently large compared with $h^3(1+\log_2 h)$. In estimates we use real arithmetic. The [Lean scale](lean/rate/Scale.lean) rounds each logarithm down.

* $P$ will open red cuts and make a set $E$ of blue contacts. $Q$ will open blue cuts and make a set $F$ of red contacts. We keep $F$ closed on $P$ and $E$ closed on $Q$. These two sets have disjoint ends.
* A **row** visits distinct closed cuts. The two ends touching at a cut are its slots. Each visit designates one slot as output and the other as input. The output must lie to the left of the cut when visited. Flipping through that cut exposes this output at the top. The next visit joins it to the next input. The first input and last output are free ends of the row and have roles $-1,+1$, respectively. A singleton has both roles. Turning the entire row around swaps its roles and preserves its contacts.
* A **class** is a window and a tick within that window. We test each row under refinements of these class times. The separation argument in the main proof gives disjoint pieces for the surviving blocks of a refined class. At an end having a role on each stack, record the pair of classes, one on each stack. For each such cell $c$ write $S_{P,c},S_{Q,c}$ for its two signed sums. The discrepancy is

$$
\Delta=\sum_c\bigl(|S_{P,c}|+|S_{Q,c}|\bigr).
$$

Both sums matter. A cell of ends with sign pairs $(+,+)$ and $(-,+)$ can have zero input sum while every target role is positive.

We need roughly $N/2$ contacts in total, few starting pieces $\lambda,\mu$, and small $\Delta$, all in **one** choice of the schedules. The exact weighted statement appears at the end. On either side, opening a row's cuts and retaining its internal contacts decreases the number of retained adjacencies by one. The extra adjacencies in a physical stack, including the ones between rows, will be handled separately.

### What makes a direction legal?

Mark just the cuts visited by one row. A flip at a mark deletes it and reverses and negates the list of marks preceding it. Unmarked material changes the lengths of the flips but leaves this rule unchanged. Two successive marks on a piece are *linked* at their facing slots. A whole piece of marks may be turned over. A split can remove a link and preserves any display already found.

With no links, display the visits ready in traversal order. Write $x$ for a mark with its designated output on the left and $-x$ for the opposite orientation. Let $\overline V$ denote the list $V$ reversed with signs changed. Suppose there is one link between marks $x$ and $y$, in that traversal order. The table gives displays for the indicated part of the row. Leave the other visits before and after it in traversal order. Each display keeps the two linked marks together in the required relative orientation.

| Facing slots at $x,y$ | Visits | Initial display |
|---|---|---|
| Input, output | $x,V,y$ | $\overline V,x,y$ |
| Output, output | $x,y$ | $-y,x$ |
| Input, input | $x,z,V,y$ | $x,-y,\overline V,z$ |
| Output, input | $x,z,V,y$ | $y,x,\overline V,z$ |

Here $V$ can be empty. For instance, in the last line, playing $x$ turns $y$ over. Playing $z$ then leaves $V,y$ ready. For consecutive visits with two inputs, reverse the row to obtain two outputs. For separated visits with two outputs, reverse it to obtain two inputs. The only excluded case is a link joining the output of $x$ to the input of its immediate successor $y$, exactly the contact the row prescribes between them. The [four display constructions and `oneLink`](lean/Centers.lean) prove the rule.

Here is the form needed later. For **any** time assignment $\tau$ preserving strict class order, erase the openings of the current time. Keep fixed bonds, contacts of strictly earlier rows and closed cuts of strictly later rows. Test which slots of the current row are connected through this inventory. A valid test restricts the linked cuts to at most one pair and provides a display for each possible signed link in the chosen direction. See [`EdgeAt`, `LinkedAt`, `RosterTest`](lean/rate/Unjoined.lean) and [`LinkTest.shows`](lean/rate/LinkTest.lean). This formulation allows ties to be refined after the directions have been fixed.

## 1. Change the target first

Split $Q$ at the $s\le2$ blue cuts incident with the two exterior ends of $P$. The other blue cuts are live until used in a pair. A red cut with both slots on live cuts requests those two blue visits. The two visits are distinct, since a coincidence would have been a common adjacency. Each live cut occurs in at most two requests.

In a signed display, let $a<b$ be the two requested cuts and $L,R$ their left and right slots. On one piece the inward contact $R_aL_b$ is the forbidden link. The other types admit the following fixed directions.

| Contact | Visit order |
|---|---|
| $L_aR_b$ (outward) | Either |
| $L_aL_b$ | $b,a$ |
| $R_aR_b$ | $a,b$ |

For separate pieces either order works initially, because the two marked cuts can be oriented independently. Count a request as eligible if it crosses pieces or is noninward. While at least $N/h$ requests are eligible, orient the pieces independently and uniformly. Each cross-piece request is noninward with probability $3/4$, and each eligible same-piece request stays noninward. The expected total number of noninward requests is at least three quarters of the eligible count. Some display therefore has at least a quarter of all eligible requests in a single one of the three types. A maximal matching preserves at least a third of that type, since a chosen request removes itself and at most one competitor at each cut. Take that matching as one phase. Each phase spends at least $N/(6h)$ visits, so there are at most $6h$ phases. This counting argument is [`Phases.extract` and `Phases.plan`](lean/Phases.lean).

**A phase works in every order.** In an outward phase each new connection goes from the left portion at $a$ to the right portion at $b$, so surviving pieces still run in increasing order up to reversal. In a left-left phase a new contact joins two left portions. A piece can run forward, turn at such a contact and then run backward. There can be no second turn, since entering another left-left contact would require approaching it along the forward direction. For pending $a<b$ on that piece, the link is consequently $R_aL_b$ on an increasing stretch or $R_aR_b$ across a turn. In the first case $b,a$ works, and in the second the intended contact is outward. Reflection handles right-right phases. The formal invariant is [`Stable.after`, `Preferred.plays` and `admissible_order`](lean/PhaseRows.lean). [`phase_prefix`](lean/rate/PhasePrefix.lean) recovers actual pieces and both still-present cuts at an arbitrary step.

Let $F$ be the red contacts installed by these phases. Keep the final paths as a fixed reference. There are

$$
m=N-1-s-2|F|
$$

live blue cuts left. Any of them that becomes a target singleton can be opened earlier, since that merely removes an edge from the reference inventory. A live cut contracted for the entire target schedule stays closed. [`phase_test`](lean/rate/TargetProof.lean) compares the actual earlier contacts and later openings with a prefix of a permutation of the phase. It includes the case of removed rows, whose absence can only delete connections. This proves the target test for arbitrary refinements of the clocks.

## 2. From remaining blue cuts to input rows

Contract $F$ on $P$. Split at each remaining eligible request and at remaining red positions numbered $h,2h,3h,\ldots$. This costs at most $2N/h$ splits and leaves fewer than $h$ cuts per piece. The reference paths on $Q$ stay fixed throughout.

Orient each reference path and label live cuts by position along it. Draw a live cut as an arrow from the red site at its **right** slot to the red site at its **left** slot. At a split site treat the incident live ends separately and forbid their arrows. A surviving site with two live ends is **double**. Its request was inward, so it has one head and one tail on the same reference path, with

$$
\text{incoming position}>\text{outgoing position}.
$$

Hence the arrows form directed chains, with no cycle. A site with just one live end is a pure head or a pure tail. Sites with neither end are allowed. Break long chains by deleting arrows at positions $h,2h,3h,\ldots$ along each chain. This forbids at most $N/h$ additional arrows. The total forbidden count is at most $5N/h$ since each split affects at most two arrows. See [`Phases.linked`, `decreases`, `thin`, `Prepared`](lean/Phases.lean) and [the physical partition](lean/Incidences.lean).

Also split every site with at least one live end but no permitted incident arrow. This includes a pure tail whose only arrow was forbidden. Charge each such site, including the eligible requests already split, to one of its forbidden arrows. Each arrow takes at most two charges. Together with the periodic splits, the [total number of split sites](lean/IdealRows.lean) is at most $N/h+2(5N/h)=11N/h$. No further arrows are lost. Every unsplit pure tail now starts a nonempty chain of permitted arrows.

On each input piece list **all** tails in physical order. Independently for each piece, toss a fair coin for the odd or even positions and retain just the permitted arrows at the chosen positions. Keeping forbidden tails in the list preserves the spacing argument after subsequent deletions. The selected arrows, after the further deletions below, form $E$. Each maximal nonempty path of them gives a row

$$
a_1\longrightarrow a_2\longrightarrow\cdots\longrightarrow a_k\longrightarrow z.
$$

In this forward order the senders $a_i$ use their tails as outputs and the terminal $z$ uses its head as input. Keep these names even when reversing the row. Intermediate visits have opposite slots for the two functions. All remaining real sites are singletons. Every row has at most $h$ visits. The contacts $E$ use only slots on live blue cuts, so $E\cup F$ is a subgraph of the reference paths. In particular no circular piece is prescribed.

### Physical directions and dependencies

A tail points left or right according to which slot it occupies at its red cut in $P$. At a double site the neighbor on its head side, if still in the piece, has a tail pointing back. The neighbor on its tail side has a head facing it. Indeed the incoming blue cut has a predecessor and the outgoing one a successor on the reference path, by the strict inequality of their positions. The intervening block is the same signed block on both sides. Reading its other end gives the asserted slot, even if its display has been reversed. The proof uses all live ends here, including those whose arrows were forbidden. See [`head_neighbor`](lean/rate/DoubleSite.lean) and [`tail_neighbor`](lean/rate/Ordinary.lean).

At unsplit sites open unselected pure tails early as singletons. All other rows are late. On any remaining interval of a piece the sequence of tails, ignoring sites with no tail, now points first right and then left. Indeed consecutive tails pointing left and then right would both have to be pure by the neighbor rule. At least one of them was unselected by parity or deletion, and that site has been opened.

For a sender of row $B$, look at the neighboring cut on its tail side. If this cut belongs to a late row $A$, impose $A\to B$. A neighboring sender is impossible by alternation. Only a terminal can block, since every nonterminal is a sender. A site without a tail cannot block two senders, since those senders would be consecutive tails. A double site can block only on its head side. Thus the graph has outdegree at most one and indegree at most $h$. A loop is allowed when a sender faces its own row’s terminal.

### Shortening components without losing many contacts

Mark each preliminary dependency vertex independently with probability $1/h$. Cut an outgoing arc if its origin is marked or if the first $h^2$ successive origins starting there are distinct and all unmarked. The probability of cutting any given arc is at most

$$
1/h+(1-1/h)^{h^2}\le 2/h.
$$

Implement each cut by deleting the selected blue arrow of the sender responsible for that dependency. Recompute rows and early openings. Each surviving sender still faces the same neighbor, a fragment of its former row or an early opening. A newly exposed terminal that used to be a sender cannot block another sender. Consequently every surviving dependency maps to an uncut arc. Every old walk with $h^2$ distinct successive origins loses an arc. If one of its origins is marked then that origin loses its outgoing arc, and otherwise the first arc is cut. Its components have bounded depth into a sink or a short cycle. Counting backwards with indegree at most $h$ and allowing at most $h$ fragments per old row gives the convenient bound

$$
K=h(h+2)^{2h^2}
$$

on the number of rows in a new component. The [fragment count](lean/Trimming.lean) and [component bound](lean/Dependencies.lean) apply to the recomputed graph.

Before these deletions every permitted arrow had probability $1/2$. Using the count of live cuts and charging at most $2N/h$ deletions in expectation gives

$$
\mathbb{E}(|E|+|F|)\ \ge\ \frac{N-1-s}{2}-\frac{5N}{h}.
$$

This slightly rounded form follows by paying $5N/(2h)$ for forbidden arrows. The integer calculation is [`Trimming.contact_gain`](lean/Trimming.lean).

## 3. Choosing directions in a dependency cycle

Process rows with no remaining predecessor first. If none exists, the remaining graph is a union of cycles. Indeed every vertex then has indegree at least one, and summing degrees forces both degrees to equal one everywhere. A singleton cannot be in such a cycle since it has no sender.

For a nonsingleton let its rank be the position of the final selected arrow arriving at its terminal, the least position along its selected path. In a dependency $A\to B$ between nonsingletons, let a sender $x$ of $B$ face the terminal $y$ of $A$. If $y$ presents its head toward $x$, the two reference cuts are consecutive along the block between $x$ and $y$. The head at $y$ has strictly higher position than the tail of $x$. Therefore

$$
\operatorname{rank}(A)>\operatorname{rank}(B).
$$

Call such a dependency ordinary. In a cycle choose a row of maximal rank. Its incoming arc cannot be ordinary. The facing slot at $y$ must be unused, and both $x$ and $y$ must be pure by the neighbor rule. This works also for a loop. The precise consequence of [`ranked`](lean/rate/CycleOrder.lean), [`ordinary_rank` and `exceptional`](lean/rate/Ordinary.lean) is [`live_order`](lean/rate/LiveOrder.lean). Whenever a sender's facing neighbor is still present at the sender's turn, the neighbor is a pure head whose unused side faces that sender.

### Why there is only one possible link

A sender pointing into an exposed end is free. Before any cycle opens, a row with no outstanding predecessor has free senders. A blocking neighbor has either been split off or processed. If its facing side was joined, following that join leads to the free stretch of an earlier sender. Hence processing a free row can only split the intervals of still pending cuts. Two free senders on one piece would point away from one another, contradicting the direction order proved above. Only the terminal can link to another mark in its own row.

For a cycle we need this argument even after the first exceptional join. The useful invariant is a **center** in an interval of the original piece. It is a selected sender pointing either out of the interval or at a neighboring site without a tail. Every other tail on the interval points toward the center. For instance, suppose $x$ points right at a pure head. Tails to its left point right by the direction order. The first tail beyond the head, if present, was unselected by alternation. It must be double since an unselected pure tail would have opened early. It cannot point right, for its left neighbor would then carry a tail. Hence all tails beyond the head point left. There is at most one center. Two would have to point toward each other with no tail between them, contradicting alternation. See [`pointIn` and `uniqueCenter`](lean/Centers.lean).

To account for earlier joins, the proof traces a projected link **back through the actual inventory**. Fix a current row with terminal $z$. A stretch traverses closed cuts belonging to strictly later rows. A jump follows an earlier contact from tail to head along the selected arrow, regardless of the row’s traversal direction. Endpoints of the current row are barriers for a stretch.

1. **Orient the link.** A stretch can touch at most one distinct sender that has already been used or is being used now. If two existed, both would be centers of the intervening interval. For an inward-facing sender the first intervening cut was still pending when the sender played, so `live_order` gives the requisite neighbor without a tail. An outward-facing sender is already a center at that boundary. This proves [`separated_senders`](lean/rate/EdgeCenter.lean).
2. **Follow earlier contacts forward.** Collapse each stretch to a vertex. There is at most one outgoing earlier jump at a vertex by the preceding argument. A vertex at a current sender has none. In a graph of outdegree at most one, a path to such a sink can be followed by forward jumps. To see this, the property “reaches the sink by forward jumps” agrees at both ends of each arc, so it holds throughout the sink's undirected component. Two different current senders cannot be connected. Thus a link, if present, runs from $z$ to a sender. This is [`chase`](lean/rate/Chase.lean), [`follows`](lean/rate/Follow.lean) and [`orient_pass`](lean/rate/OrientPass.lean).
3. **Keep the trace local.** A jump used on such a route lands at the terminal of its earlier row. Otherwise the landing cut is itself an earlier sender. No different sender can share its stretch, and its own outgoing slot lies across that already opened cut. The trace would stop short of the desired current sender. The [arrival test](lean/rate/Arrival.lean) excludes this case. Moreover, if an earlier sender faces a terminal across a nonempty stretch, its immediate blocker belongs to the same dependency component as that sender's row. The blocker is still pending. The component has therefore started before the current time and has not finished. The component of the terminal at the other end cannot be a separate overlapping job on that same piece, by the reservation rule in Section 5. For adjacency the dependency itself gives the connection. [`jump_component`](lean/rate/JumpView.lean) makes both cases precise.
4. **Compare different realizations.** The trace has successive legs from terminals to senders. At its first terminal either side is possible a priori. Later the preceding jump fixes the arrival slot. Compare two proposed legs for the same local selection. If one sender lies strictly inside the other leg, it cannot be a mark of the current row, so it is an earlier sender pointing toward the terminal. On the interval spanned by the two senders they would again both be centers. At the initial terminal the same conclusion holds even for candidates on opposite sides, since the current terminal is still present when either sender plays. Hence the first sender and side agree. If it is a current sender the trace ends. Otherwise its selected arrow determines the next terminal and arrival slot. Induction gives the same signed link, up to reversing its display. See [`CurrentArm.unique`](lean/rate/Arms.lean), [`trace_chase`](lean/rate/TraceChase.lean) and [`Trail.determined`](lean/rate/LegPath.lean).

### Why the link cannot be a prescribed contact

Suppose a sender points toward $z$ through a stretch and the facing slot at $z$ is its selected head. For a direct forbidden link the sender is in the current row. For a link using earlier contacts take the sender of the first jump. In both cases its neighboring blocker is still present at its turn. Thus it opens a cycle, and that blocker presents an unused side. If the blocker is $z$ we have an immediate contradiction.

Otherwise, a double $z$ presenting its head would point its tail away from the sender, contradicting the center property. So $z$ is pure. It belongs to the remaining cycle at that turn, by the component and chronological order just proved. Its outgoing dependency supplies a sender next to $z$ pointing into it. Enlarge the interval by this one sender if necessary. Since $z$ has no tail, this gives a second center. The two centers must coincide, forcing the original blocker to be $z$ after all. The argument allows the sender of the first jump to differ from the sender whose contact is being tested. This is the distinction between [direct safety](lean/rate/CycleSafety.lean) and [`jump_safety`](lean/rate/JumpSafety.lean), combined in [`all_safe`](lean/rate/AllSafe.lean).

The quantifier over realizations matters. Fix the local component view and a proposed ranked order. Take the union of possible links on rows surviving the withdrawals of Section 5, across *all* admissible ranked policies, trials and time refinements realizing that view and order. The preceding uniqueness and safety arguments apply to that union. The one-link test therefore gives one sign that works for every realization. This avoids choosing a direction by inspecting the outcome of distant clocks. [`Possible` and `model`](lean/rate/LocalInput.lean), [`Model.feasible`](lean/rate/LocalPolicy.lean) and [`Input.compatible`](lean/rate/Answer.lean) implement this order of choices.

## 4. Balance before choosing ticks

Give $P$ an early and a late window. Give $Q$ one window per phase, with a default window available. A target singleton may use any window. We must control the means in every window pair even when the directions of all nonsingletons are forced.

For the ideal count, give each split input site a dummy late singleton. They never appear in the physical walk. Removing them later costs at most $22N/h$ input role incidences.

Take a maximal nonempty chain of permitted arrows before the parity choices. It may start at a pure tail or a double site. Its two outside ends have target roles in windows $A,B$ respectively when they belong to the fixed target pairs. Assign **every intervening target singleton** to window $A$. Use a default value where a boundary role is missing. Breaking a chain at an unselected arrow makes the corresponding blue cut a singleton on $Q$.

* If the initial pure tail opens early, the first target singleton gets the opposite role at that site to the role of the $A$ end. The two target roles cancel in the early window, as do the opposite input roles. The other end of that singleton inherits the original target sign at $A$.
* Every intervening late input row has both ends in window $A$. Its two input roles cancel there regardless of its direction. Each intervening target singleton also has opposite signs. The only possible input imbalance comes from the last row, which can straddle $A,B$.
* Let $p$ be the probability that the last arrow survives trimming, and $u$ the expectation of the input sign at the $B$ end multiplied by the indicator of survival. We have $|u|\le p\le1/2$. When that arrow is absent the terminal is a freely orientable singleton. Give its sign at $B$ mean $-u/(1-p)$, feasible since $p\le1-p$. This cancels the last row's unconditional expected contribution to each window. An isolated site needs only a fair sign.

For example, if the final arrow survives with probability $1/3$ and always forces a positive sign, a positive sign on one quarter of the free outcomes suffices. Its conditional mean there is $-1/2$, and the overall mean is zero.

On $Q$ the remaining boundary signs cancel in each window because each fixed target pair supplies opposite roles there. Missing boundary roles cost only a constant per missing end. In the formal construction the unpaired count equals twice the initial target splits plus twice the number of forbidden arrows, hence is $O(n/h)$. [`tips_paired` and `tips_limit`](lean/rate/Clockwork.lean) prove the census. [`Balance.path_cells` and `ticket_sum`](lean/Balance.lean) implement cancellation by integer multiplicities in a finite sample space. Correlations between chains are allowed.

## 5. Ticks, separation of simultaneous work, and withdrawals

Put $H=h^3(\lfloor\log_2 h\rfloor+1)$ and choose

$$
U=2^{16h^2(\lfloor\log_2 h\rfloor+1)},\qquad
J=hK+2hKU^2+1.
$$

Give each early singleton, late input component and target row an independent uniform start in $\lbrace 0,\ldots,J-1 \rbrace$. Within a component use consecutive ticks in its selected order. Windows take priority over ticks. Each actual role must carry the time of its own row at both ends. The physical identifications are in [`Times.paired`](lean/rate/Times.lean), [`RedPaint.lean`](lean/rate/RedPaint.lean), [`compiled_blue_exact`](lean/rate/BluePaint.lean) and [`compile_exact`](lean/rate/ExactDraft.lean).

Two safeguards prevent incompatible work at the same time.

* **Nearby jobs.** Group input cuts by their original periodic intervals. A component reserves all groups touched by its visits. On the target, contract the fixed blue cuts and use the graph of original cuts and possible installed red contacts. Its degree is at most four. Reserve neighborhoods of radius $2h^2+2$ at the incident items. Independent of the ticks, a job reserves at most $U$ locations and each location has at most $U$ users. Reject jobs with intersecting reservations whose start intervals of length $K$ overlap. Conditional on the first start the collision probability for each competitor is at most $2K/J$. The union bound gives at most $2KU^2/J\le1/h$ per job, also valid when charging every visit of a rejected component. See [`Booking.packed`](lean/rate/Footprints.lean) and [`touching`](lean/rate/Chronology.lean).
* **Long target connections.** Independently mark target owners with probability $1/h$ and withdraw marked rows. Conditional on the ideal ticks, follow continuations from both sides of each cut through earlier contacts and pending cuts. A simple continuation of $2h^2$ edges uses at least $h^2$ distinct owners since a target row has at most two cuts. Test $h^2$ of these owners. If all escape marking, withdraw the starting row as well. This costs at most $(1-1/h)^{h^2}\le1/h$ per tested continuation. Otherwise a withdrawal breaks the continuation. A surviving short connection to a different simultaneous row would contradict the reservation test. The actual probe count and path bounds are [`Timing.checks` and `escape`](lean/Timing.lean) and [`continuation` and `apart`](lean/rate/TargetTrail.lean).

Withdraw a row by splitting its cuts at the start and removing its contacts, also splitting the corresponding fixed bonds on the opposite side. These changes can only delete connections in the row tests. A rejected component releases all its visits. A target probe can flag just one visit of a pair, in which case both visits are withdrawn. [`withdrawals`](lean/ClockLoss.lean) counts the tags and [`Thinning.lean`](lean/rate/Thinning.lean) assigns the charged visits. Write $T$ for the trial's loss charge. Then $\mathbb{E} T=O(n/h)$. The surviving contact sets $E',F'$ lose $O(T)$ contacts, and $\lambda+\mu=O(1+n/h+T)$.

**Connections on the input.** A completed component cannot create a new passage between outside pending cuts. Follow one of its contacts on its sender side. Across the incident block one finds a free end or the neighboring cut that would have blocked the sender. That cut has opened, since the dependency was internal. Continuing requires the joined input of a terminal. The sender of that join has a strictly higher reference position on the same path. This cannot repeat indefinitely, and an unused slot stops the passage immediately. Thus a completed component can only separate outside pending cuts. For a component still running, all its contacts stay among the initial pieces it touches. Overlapping jobs have disjoint reservations there. Thus other simultaneous work cannot change the links tested on these input rows. In the early window there are no contacts to trace.

## 6. One trial with the required total cost

Measure the ideal cells before withdrawals and call their discrepancy $\Delta_0$. The window calculation controls the sum of absolute means. Conditional on all earlier choices, the two tick starts at any one end are independent. If the input tick has shift $d<K$, replacing it by a uniform unshifted tick changes the sum of absolute probability differences by $2d/J$. Over all ends and both coordinates this adds $O(nK/J)=O(n/h)$. Thus

$$
\sum_c\sum_{\sigma\in\lbrace P,Q \rbrace}\left|\mathbb{E} S_{\sigma,c}\right|=O(n/h).
$$

For fluctuations, view each signed cell sum as at most $2n$ contributions in $\lbrace -1,0,1 \rbrace$. Fix the possible random coordinates of each contribution **before** sampling. In the bounded-degree graph of physical neighbors and chain arrows, the [component view](lean/rate/ComponentOrder.lean) lies in a ball of radius $(K+2)h$ about the chain’s terminal. Include every possible pruning query for arrows in this ball. Each preliminary row spans at most $h$ cuts and pruning looks ahead $h^2$ successors. Include the relevant parity coins, correction coins and possible tick starts. The correction probabilities are fixed in advance. These [fixed neighborhoods](lean/Wiring.lean) bound both the number of coordinates per contribution and the number of contributions using each coordinate.

More precisely [`cells_bound` and `degree_bound`](lean/rate/ClockBounds.lean) allow $M\le2^{128H}$ signed cell coordinates and an overlap bound $D\le2^{2^{128H}}$. Contributions with disjoint sets of random coordinates have zero covariance. Every other covariance has absolute value at most two because each contribution is bounded by one. Counting the overlaps, including the contribution itself, gives variance at most $4nD$ per signed cell coordinate. Thus the expected absolute deviation per coordinate is at most $2\sqrt{nD}$ by Cauchy–Schwarz. Summing over the coordinates, [`chooseRadius`](lean/Discrepancy.lean) bounds the total expected fluctuation by $\lfloor n/h\rfloor$ once

$$
(8D+2)h^2(M+1)^2\le n.
$$

This is covered by the [double-logarithmic size hypothesis](lean/rate/Quantitative.lean). Each withdrawn row removes at most two role incidences. Missing ends and withdrawals therefore contribute only $O(n/h+T)$ in passing from the clock discrepancy to the actual $\Delta$.

Finally combine the contact gain, loss and discrepancy **before** choosing the trial. For any fixed weight $a\ge1$ the preceding estimates give

$$
\mathbb{E}\left[\frac N2-|E'|-|F'|+a(\lambda+\mu+\Delta)\right]
\le O_a(n/h)=O_a(N/h),
$$

where the last equality uses $n\le4N$. Some outcome meets the same bound. These surviving sets are the $E,F$ of [the schedule estimate](BURNT.md).

Lean chooses a sufficient absolute weight directly. With $r=\lfloor n/h\rfloor$ and the fixed absolute budget multiplier $W$ of [the clock construction](lean/FinalSteps.lean), [`selected`](lean/Bridge.lean) and [`Prepared.choose`](lean/Physical.lean) give a single outcome satisfying

$$
N+8W(r+T+\Delta_0)
\le 2(|E|+|F|)+\bigl(23+8W(2W+2)\bigr)r.
$$

Here $E,F$ are measured before clock withdrawals. This weighted inequality pays for missing contacts, starting pieces and imbalance together. There is no need to intersect separate events on which each random variable is near its mean.

The two rosters now have rows of length at most $h$ on $P$ and two on $Q$, with the chosen signs legal under the refined time tests. They have the same retained contacts $E'\cup F'$ at completion, and the number of visits is at most $2N-|E'|-|F'|$. [`red_schedules` and `geometry`](lean/rate/SharpDiameter.lean) supply the two sides of the construction. The [diameter proof](BURNT.md) takes up the matching of free ends and the passage to batches.
