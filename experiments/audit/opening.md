# A proposed one-point improvement in the numerator

This is a new extension, separate from the archived proof. It relies on the same conditional suffix lemma. With S singleton runs and B longer blocks, put Ψ = 21S + 28B. When B ≥ 1 and S + B ≥ 6, the suffix costs at most (Ψ − 3)/13 flips. The original signed solver gets the remaining three points of initial saving by making three direct joins. Four points suffice to propose

$$
P(n) \le \left\lfloor (21n-7)/13\right\rfloor.
$$

This changes the rounded guarantee by one flip exactly at n ≡ 4 modulo 13. At n = 4 a shortest-path table already does better. The first useful change is from 27 to 26 at n = 17. This argument leaves the coefficient unchanged.

## Opening lemma

Suppose n ≥ 10 and all starting runs are singletons. Then at most four direct joins can earn at least four points of saving beyond their cost. A direct join with a singleton or block at the top takes one flip. Reverse the prefix ending just before a run whose top endpoint is a cyclic neighbor of the first label. Joining two singletons earns one point after the cost of 13. Joining a singleton and a block earns eight, and joining two blocks earns fifteen. We stop on the first join involving a block or after four joins.

A useful invariant follows immediately from maximality. Whenever two singletons join, the target becomes the bottom of the newest block. The new top is the former bottom endpoint of the run immediately above the target. It cannot be the target's cyclic neighbor, since otherwise the old boundary would have been joined. In particular it cannot point to the newest block's bottom.

### Force a good position after two joins

Let the initial top be a. Of its two neighbors choose the one farther down the stack, t. After the flip, block A has a above t. The other neighbor of a lies strictly above A, since it was inside the reversed prefix and different from a. The new top is a singleton that cannot be a neighbor of t. If it can join a immediately, take that join and stop. Otherwise both its neighbors are singleton targets.

If either target lies below A, use one there. If A itself was immediately above the target, the new top is a block and can join directly. Indeed, the only other block is the newest block and its bottom is forbidden by the invariant. Otherwise the new top is a singleton that was below A and the bottom of the reversed A is now a. This singleton cannot be adjacent in value to a. Both of a's neighbors are accounted for by t and the other original target above A.

If both targets lie above A, either flip leaves the bottom of A equal to t. Their two predecessors are distinct singletons. At most one of them can be t's other cyclic neighbor. Choose a target whose predecessor is not that neighbor.

Thus after two joins we either have an available direct block join, or a singleton top which cannot point to either block bottom. If it can join a block top, do so. Otherwise it has two singleton targets.

### One of the two third moves allows a fourth

Call the two existing blocks U and V in physical order. Consider the predecessor of each of the two possible targets. These predecessors are distinct runs. After either third join, the exposed endpoint is the predecessor's former bottom. The newest block bottom is again forbidden.

Assume that neither choice permits a fourth direct join. If a predecessor is a singleton, both its neighbors must be bottoms of U and V in their orientations after that choice. If a predecessor is a block, its exposed endpoint must point to the bottom of the other old block. A singleton or the top of any other block would permit a direct join.

- With two singleton predecessors, each must link U to V. If they use an endpoint twice its degree would exceed two. Otherwise these links and the interiors of U and V make a proper cycle on six labels.
- With one singleton and one block predecessor, the singleton must link U to V and there must be a direct U–V edge. This again either exceeds degree two or closes a proper cycle, this time on five labels.
- With two block predecessors, choosing the target immediately below U leaves V unreversed. It requires the old bottom of U to point to the old bottom of V. The other choice reverses U as well, so the old bottom of V must point to the old top of U. This would give V's bottom two external neighbors in addition to its internal one.

All three alternatives are impossible. The target is a single simple cycle on n ≥ 10 labels. At least one choice permits the fourth join. The implementation uses bounded backtracking after the fixed first choice, which includes the successful route above.

## Consequence and tests

After at most four such joins, at least n − 4 ≥ 6 runs and at least one block remain. The four saved points and the suffix lemma's three give the proposed numerator. With an initial block, the earlier proof already saves at least 14 before the finish. With at most five initial runs and n ≥ 10 it saves at least 70 against a final allowance of 24. At n = 9 both rounded bounds are 14, and exact search covers smaller inputs.

The separate C++ test enumerated 58,913,928 inputs with the first label fixed to zero, covering 760,555,348 labeled all-singleton inputs of sizes 10–13 by cyclic relabeling. Relabeling preserves the opening, but can change the ordinary numerical finish. This test checks the opening only. Another 4,160 all-singleton samples through size 1,000 checked the Python opening with 660 end-to-end trials. These experiments support the case argument. They do not prove it for every size.
