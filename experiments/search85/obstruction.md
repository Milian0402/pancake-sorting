# Why a deeper local search cannot close the original table

This is a proposed mathematical argument. The finite computations are reproducible. The argument still needs independent review.

## Scope

A run is a maximal contiguous sequence of cyclic neighbors in either direction. A singleton counts toward S and a longer run toward B. An episode of d prefix reversals pays if it strictly reduces the number of runs and decreases 8S + 11B by at least 5d. Each reversal must preserve the **initial** runs as indivisible pieces. An episode may break temporary joins.

I obtain three results under those rules.

* For 318 of the 3,218 symbolic inputs, no finite tree of the current endpoint observations and gap peeks can supply a paying symbolic word on every branch.
* Already for input 0, for every fixed length limit L there are finite realizations that have no paying episode of length at most L. This holds even with full knowledge of the stack.
* For the supplied realization of input 0 on 10,002 pancakes, the shortest paying episode has length exactly ten.

These statements concern the potential and the required local progress. They leave open a global 8/5 upper bound, a different potential, an unbounded episode length, or a method that avoids reaching the troublesome states. Realizing a symbolic input does not require the earlier sorter to select it in preference to all alternatives.

## 1. Count the endpoints that can matter

Use one vertex per initial run. A red edge is a required target adjacency between endpoints of different runs, retaining the endpoint at each block. A black edge is a physical contact between consecutive initial runs, also retaining the endpoints. In a symbolic view, omit the black edges across unnamed gaps. We will use the count when the target edges selected at the end form paths. This always holds on the tree views and in the short finite examples below.

Suppose t ≥ 1 target edges between initial runs are present at the end. Take the last creation of each of these edges. A flip changes at most one unordered contact, so there are t distinct creation steps and h = d − t other steps. Let U contain the vertices incident to the t final edges. Write p for the number of nonempty path components formed by those edges and b for the number of initial blocks in U.

Then |U| = t + p. The singleton decrease is t + p − b, and the block decrease is b − p. The margin over cost is therefore

    r = 8(t + p − b) + 11(b − p) − 5(t + h)
      = 3(t − p + b) − 5h.                                  (1)

Mark each endpoint used by a final edge. On an active singleton both faces count as marked. On a block count just the marked ends. Let E be the number of current physical contacts between marked ends, and X the indicator that the exposed top is marked. Gaps are unmarked and may be treated as indivisible auxiliary objects. The final E is at least t.

For one flip, write X and X' for the old and new top indicators, and Y for the indicator at the first endpoint below the cut, zero for a full reversal. Reversing the prefix leaves internal contacts unchanged, hence

    ΔE = Y(X − X'),      Δ(E + X) = (1 − Y)(X' − X).

At every final creation Y = 1. Each of the other h steps increases E + X by at most one. All our inputs have a blocked top. The first flip cannot make a target join, so h ≥ 1. If X starts at one, that first step cannot increase E + X. If X starts at zero there is no initial bonus. In either case

    t ≤ E_initial + h.                                       (2)

This argument allows earlier creation and destruction of a final edge.

## 2. A tree with two blocks

Suppose the graph of all known contacts and target edges is a tree and exactly two vertices are blocks. On U the t red edges and the E_initial counted physical contacts form a forest, so E_initial ≤ |U| − 1 − t = p − 1. From (1) and (2),

    t − p ≤ h − 1,      r ≤ 3(b − 1) − 2h.

A paying word would force h = 1, b = 2 and t = p. All final joins would form a matching. Also E_initial = p − 1, so the selected red edges and counted physical edges would connect U. In a tree this leaves no other edge with both ends in U.

**Top singleton.** The top singleton has red edges to the bottom ends of the two blocks. Both blocks must be in U. Their unique path passes through the top singleton, forcing both red edges into the matching. This is impossible.

**Top block.** Call the top block A and the other block D. The top end of A targets the bottom end of D. The matching must include this edge by connectedness. Delete from the initial graph every contact or target edge using the bottom end of A or the top end of D. Those ends cannot be marked in this matching. Assume the component containing A after deletion has no vertex strictly between A and D in physical order. This test is performed by check.py. All of U must lie in that component.

The only step outside the final creations is the first flip. The new top after that flip must be marked. A cut before the end of D could expose only the unmarked bottom of A or a vertex between A and D. Thus the whole interval from A through D stays intact on the first flip. On any later step the endpoint just below the cut must be marked. Every internal boundary of the interval has unmarked ends in either orientation, so the interval remains intact. Its two outer ends can never touch. This contradicts the required edge.

**Top block with intervening vertices.** Here is a second test that handles 51 more inputs. Use letters A and D as above. Write a for the top end of A and z for the bottom end of D. Consider any tree extending this view by the all-fresh observations of Section 3. Suppose it admits a paying word. Take one of minimum length. By the matching argument the first flip is the only setup step. Every other flip creates one of the final disjoint matching edges. The step joining a and z must be last. As soon as this join is made it earns six spare points, covering the five-point setup cost. All other joins pair singletons for zero spare.

There is at least one singleton join before this last step. Indeed one initial flip cannot put a and z in position for a direct join. It leaves a facing down, and a can only be at the top after that reversal if A were a singleton. For two consecutive joins the physical contact cut at the first one links its destination to the source of the next join. Such a contact must be an initial black edge, with one conceivable exception. The first setup flip might have created it between a and the endpoint y below the setup cut.

Here is why that exception is impossible. The only way to remove this new contact before the end is to join into y just before the last step, exposing a as the final source. Let u be the top immediately after setup. The singleton joins up to and including the one into y give a path from u to y alternating red joins with removed initial black edges. These joins have disjoint vertices. The initial physical contact between u and y at the setup cut would close a cycle, contradicting the tree. A full setup reversal creates no such contact. Hence z must be the final source, a the destination. All contacts removed between successive joins are initial black edges.

Read the joins backwards from z. There is one simple path starting at z, alternating a black edge to the preceding destination, then a red edge to its source, and so on, ending at the source exposed by setup. It avoids A. This is a path in the tree. Call the vertices in the original input old. Each newly added vertex is a leaf when added, so once the path leaves the old tree it cannot return. Every new red edge goes to a fresh vertex in the original trailing gap. A black extension from an old vertex might enter a different gap, but its next red extension must enter the trailing gap. Descendants along the path after that stay in the trailing gap. Peeks there only add physical neighbors there, and new red queries again use that gap.

Let w be the last old vertex at even distance from z along the backwards path, possibly z itself. Run the flips forwards again. Before the flip exposing w, all cuts are within the original trailing gap or at its boundary. To see this, the next vertex after w on the path is either the destination touching w or absent. Every vertex at least two edges farther out is fresh and in the trailing gap. In particular any earlier setup source lies there. Until w is exposed, the old stack thus moves as an intact interval, possibly reversed. In the orientation immediately before the cut exposing w, this interval must be forward. Otherwise a is at the downward end of the last old run and remains so. The flip exposing w stops at w, and all later cuts before the final join are above old destinations other than A. None can reverse A in that orientation.

Project to the old stack. The cut exposing w has the same effect on its old vertices as one initial reversal through w. All subsequent joins use old red edges, and each required intervening physical contact is an old black edge. So a word on the extension implies a sequence on the original list consisting of one arbitrary initial reversal, disjoint direct singleton joins, then a direct a-to-z join. The function blocked in check.py exhausts these necessary sequences, keeping endpoint orientations. It even allows either direction on the final join. It finds none on these 51 inputs or on the previous 207. This is a finite test on the old list with no depth parameter.

## 3. Why observations cannot cure the obstructions

For an endpoint query, place a fresh singleton inside the trailing gap and declare only the requested edge. For a peek at either end of a gap, give a fresh singleton and retain the rest of the gap. Each operation attaches one leaf to the known tree by a red or black edge. No cycle or compulsory physical target adjacency arises. The trailing gap remains available.

For the interval test a new target vertex is always after D. A new physical leaf strictly between A and D cannot enter the protected component. It attaches to another intervening vertex or through one of the two deleted block ends. Thus the component test persists. Both top types remain blocked.

Every finite sequence of these answers is realizable. For instance, make each gap long with fresh singletons, then complete the red paths to a cycle as in Section 4 with girth at least four. Orient the two blocks according to their designated ends. The same completion works with an arbitrarily large number of extra singletons. Therefore the all-fresh branch of any finite decision tree reaches another valid obstruction. Counting in the original fixed ordering gives 60 top-singleton inputs, 207 top-block inputs passing the interval test and 51 additional top-block inputs using the matching test. The checker verifies the hypotheses and excludes overlap with the new repairs. It does not formalize this proof.

## 4. A stronger, unrestricted-information obstruction for input 0

Use the following initial view. A tilde joins the two endpoint names of a block and each underscore is an arbitrary gap.

    0  1  _  2  3  _  4  _  5  _  6~7  8  _  9~10  _
    Red edges     0–7    0–10    1–4    2–8    3–5

The nine named vertices and eight known edges form a tree. For any prescribed integer g ≥ 4, we can make the complete run graph have girth at least g, meaning every cycle has length at least g. Count parallel edges as a cycle of length two.

First fill each gap with a long chain of singleton vertices. All new paths connecting named vertices have length at least g, so the graph with these physical edges and the original red edges has girth at least g. Its maximum degree is four. The red edges form disjoint paths including isolated vertices. The number of vertices can be chosen arbitrarily large compared with g.

Join ends of different red paths when their distance in the combined graph is at least g. When this is impossible, take a free end u of one path and v of another. If only one path remains, use its two ends to close the cycle. If these ends are far enough, add the edge directly. Otherwise choose a nonprescribed red edge xy with both endpoints at distance at least g from both u and v. Delete xy and attach u and v to its two ends, choosing the pairing that combines the two paths or closes the last path.

Such an edge exists for sufficiently many vertices. When no two distinct paths have far ends, every other path has an end in the radius g ball of a chosen end. A degree-four graph has at most 1 + 4(3^g − 1)/2 vertices in that ball. Hence the number of paths is bounded in terms of g, while the number of red edges is the number of vertices minus the number of paths. Only a bounded number touch the two forbidden balls or were prescribed. The same bound continues to apply as the number of paths decreases.

If xy belongs to one of the two paths, attach its separated portion to the end of its old path and the other portion to the second path. If it belongs to a third path, the two halves extend the two selected paths. Either way the path count falls by one. For the last path, reconnect the two pieces into one cycle. A new short cycle using one new edge would contradict the distance test. One using both would either contain a long cross path or use an old x-to-y path of length at least g − 1 after deletion. This preserves the girth. Expanding each block into two endpoints and assigning consecutive labels around the red cycle realizes a stack. Parallel edges are excluded, so all physical runs are maximal.

Take g > 2L + 1 and more than L + 1 initial runs. A word of at most L flips has |U| ≤ 2L. The graph induced by U together with the top vertex is a forest. Section 2 for the top singleton needs only this forest, since its two red edges already give the unique path between the two block vertices. Hence no such word pays. This rules out every fixed length cap for this potential within the initial-run-preserving model.

### Consequence for alternative block weights

With the singleton weight fixed at 8 and cost fixed at 5, **no block weight at least 11** can give a uniformly bounded paying episode for every large stack under these rules. Equality was handled above. For a larger block weight, construct high-girth graphs starting with a physical path of singletons and no prescribed red edge, using exactly the same completion. For words of bounded length the active set still induces a forest. Now the top need not be blocked, so retain its possible extra point in (2). This gives t ≤ E_initial + h + 1 and t − p ≤ h. With b = 0 the margin at block weight 11 is at most −2h. Raising the weight by any positive amount subtracts that amount times p, because all p resulting blocks are new. Every nonempty episode then fails. This motivates investigating smaller block weights or allowing longer episodes and accumulated credit.

## 5. A finite example with minimum ten

Run `python3 exact10.py`. The file stack.txt contains a realization of input 0 with 10,000 maximal runs and girth at least ten, verified by breadth-first exploration. Indices of the two block runs are 42 and 53, starting at zero. The physical prefix lengths

    2192  2147  6300  7066  9451  6329  8241  1737  33  1747

change (S,B) from (9998,2) to (9982,9). They release 51 against a cost of 50.

For the converse, suppose d ≤ 9. Equation (1) implies

    |U| ≤ 2(d − h) + 2 − ceil(5h / 3).

If h = 1, the initial flip is followed exclusively by final creations. Each such flip has to join the top to one of its two cyclic neighbors, cutting directly above that neighbor. The checker tries every first cut between runs, including the full stack, and exhausts those continuations through length nine. A length-one initial flip is ineffectual and cannot permit the next flip to create a join. There is no success.

If h ≥ 2 then |U| ≤ 12. On at most 13 vertices a simple graph of girth at least ten has at most one independent cycle. Two edge-disjoint cycles meeting at most once require at least 19 vertices. Otherwise a pair of cycles contains three internally disjoint paths between two vertices. Each pair of paths has total length at least ten, requiring at least 15 edges and 14 vertices in those paths.

Consequently E_initial ≤ p and t − p ≤ h. Equation (1) gives r ≤ 3b − 2h, so h ≥ 4 is impossible. For h = 3 we have |U| ≤ 9 and therefore a forest on U, which already gives r < 0. For h = 2 we must have b = 2, t − p = 2 and E_initial = p. The t red edges and these p physical contacts exhaust a connected graph with one cycle on U. In particular every red edge inside U is used. Both blocks belong to U. The top belongs too, since adding it and its two red edges otherwise produces two independent cycles on at most 13 vertices.

Now |U| = 2t − 2 is ten or twelve. Its cycle must touch at least one of the three compulsory vertices, since the cycle alone takes at least ten vertices. The checker enumerates all simple cycles of length up to twelve meeting those vertices and retains twelve distinct cycle vertex sets small enough to fit with the three. It extends each by neighboring vertices up to size twelve. No candidate has the required count of red edges and every vertex incident to one of them. This eliminates the last possibility.

The finite example concerns the minimum length of a paying episode. It says nothing about the exact distance from this stack to increasing order.
