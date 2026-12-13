# Five points at each end

## Proposed bound and assumptions

For ordinary unsigned pancake sorting by prefix reversals, let P(n) be the worst of the minimum flip counts over all n-element permutations. For n ≥ 2 the proposal is

    P(n) ≤ floor((21n − 10)/13).

This is a computer-assisted argument. It depends on the earlier [run reduction and signed finishing lemma](base/argument.md) and on the correctness of the new finite checks below. It has not been independently reviewed or formalized. The fast search can be omitted from this argument.

Use cyclic neighbors of labels 0 through n−1. For a stack with S singleton maximal runs and B longer maximal runs, let

    m = S+B,     W = 21S+28B,     Φ = 13S+17B.

The earlier certificate supplies three facts.

1. For m ≥ 6, the signed algorithm costs at most floor((Φ−2)/8).
2. For m ≥ 6 and B ≥ 1, the 21/13 algorithm costs at most floor((W−3)/13).
3. Away from the small terminal cases, the 21/13 algorithm uses an episode of d flips that strictly decreases m and decreases W by at least 13d. A symbolic word may guarantee fewer joins than occur on the actual stack. Each additional join saves at least 14 points. An existing block persists.

The proof below strengthens the second fact to floor((W−5)/13) for m ≥ 7 and B ≥ 1. It also earns five points before that fact is invoked on a stack of singletons.

## Opening on singletons

Suppose n ≥ 11 and all starting runs are singletons. A direct join flips the prefix ending just above an exposed cyclic neighbor of the first label. Joining two singletons earns 14−13 = 1 point, joining a block and singleton earns 8, and joining two blocks earns 15. We seek either five direct joins or an earlier direct join involving a block. Choose the physically lower of the two targets for the first join. For later joins explore both choices when available.

The following small enumeration tests whether both choices can fail at every step. Until the first join involving a block, every block is a pair of earlier singletons. The program check_open.py names vertices, records required undirected edges in the target cycle and uses a gap for zero or more unnamed singletons. In the descriptions below 0, 1, 2 and 3 are names, independent of numerical values.

Name the top 0, its physically higher neighbor 1 and its lower neighbor 2. After flipping just above 2 the pair (0,2) is formed. Its immediate predecessor on the old stack is either 1 or a different singleton 3. Thus there are only two post-flip views.

    1  _  (0,2)  _
    3  _  1  _  (0,2)  _

Both have required edges 0–1 and 0–2. The new top cannot be adjacent in value to 2, by the original maximal boundary. Apply the following recursion with four direct joins left.

* If the top is a block, any direct join already wins. If just one join remains, any direct join also wins. A failure in either situation requires every external neighbor of the top endpoint to be a block bottom. Enumerate these choices, honoring known edges.
* Otherwise the top is a singleton. Examine its two distinct neighbors. If either is a block top the opening succeeds. A block bottom cannot be used directly, so continue to the other neighbor. For a singleton target, try each named possibility and a fresh singleton anywhere in each gap. If a target is preceded by a gap, that gap can be empty, or it has a fresh last singleton. Thus we know its physical predecessor.
* Simulate the direct join and enumerate all failures below it. Undo that flip on each returned view, retaining any newly exposed information, and require failure for the other choice on that same stack. The inverse is well defined since the pair just formed stays intact in the returned view. Gap contents reverse as a unit. Every new name introduced inside a gap remains when the operation is undone.
* Discard edges incompatible with degree two or required across physically touching distinct maximal runs. Finally discard a view containing a cycle shorter than 11. Additional impossible views are harmless since the test requires an empty result.

This is exhaustive for failures by induction on the number of joins remaining. For any actual failure the actual neighbors and gap contents provide a branch, and the two failed choices share their underlying stack. The first view gave zero possible failures. The second gave 368 before the short-cycle test, all eliminated by that test. The additional C++ enumeration uses incremental forbidden contacts and cycle checks. The Python check suffices for the opening.

## Endgame induction

Prove each margin K = 4, then 5, for m ≥ 7 and B ≥ 1. At each K use induction on m. The K = 3 statement was already established. Only inputs with W mod 13 = K−1 need attention, because on other residues the preceding bound rounds to the same integer. If the signed bound already suffices, use it.

If B = 1, there is always a direct join, since a singleton has two different targets and the sole block has one bottom. A block top can target only a singleton. The one-point saving reduces the requirement to K−1. In these residue classes with B = 1 one cannot be at m = 7, so this stays in range.

For B ≥ 2 the remaining cases have m ≥ 10. This follows by checking m = 7, 8 and 9 with 2 ≤ B ≤ m in the two tests above. Use one ordinary 21/13 episode unless a certified exception is available. If at least seven maximal runs remain, induction applies. For actions outside the symbolic trees, direct and two-flip moves leave at least eight runs. A five-flip probe is executed only if its first four flips remove exactly two runs. Its fifth flip is one direct join, so at least seven remain. A four-flip probe can cross the seven-run threshold only from m = 10, with four joins, leaving six runs. At m = 10 with B ≥ 2 the budget is at least floor((224−5)/13) = 16. The small signed tables cost at most 12 flips at six runs, which suffices after four flips.

For a symbolic word let a and b denote decreases in S and B, c = a+b, and r = 21a+28b−13d ≥ 0. Keep its guaranteed chains intact and expand every opaque gap back into its original runs. These are u = m−c units containing l = B−b blocks. If j extra joins occur, at least r+14j points are saved above cost. The previous finish has excess 13F−W at most 24 for one through five runs, at most 7 for four or five, and at most −3 for six. These follow from the earlier small-table bounds or the four-flip single-run finish.

This justifies omitting r ≥ 24+K. It also covers u ≥ 7 whenever the actual run count drops below seven. In fact j ≥ 3 always suffices, j = 2 can then leave only five or six, and j = 1 can leave only six. For u = 6 with j ≥ 1 the same inequalities suffice, with j = 1 leaving five and j = 2 leaving four.

## The remaining finite checks

Enumerate compact outcomes on u ≤ 6 units. Allow extra joins for u ≤ 5. The six-unit enumeration needs only maximal units. Let F be the cost of the small finish on the actual runs of this outcome. The tests retain only

    21u+7l−13F < K    and    d+F > floor((W−K)/13).

Here m = u+c and B = l+b, so the entire input count is determined. A single unit gets the four-flip allowance. A two-singleton compact outcome cannot matter since a guaranteed join produced a block. For K = 5, check_short.py separately verifies 30,002 shorter signed endings at compact and expanded lengths. These only improve the earlier table, so they are safe on K = 4 cases too.

For each dangerous outcome assign every untracked unit to an input gap. Undo the orientations and expand the named chains. Order their endpoint symbols around the target cycle. Try every position of the numerical break compatible with that compact outcome, including breaks inside expanded blocks. Reject any missing required edge and any boundary that would have joined on the input. This is the earlier inverse construction in [the appendix](base/argument.md). Every actual input projecting to the outcome appears in these assignments.

The two enumerations started with all 99,270 nonexcluded word occurrences. Generation assigned units in output order with base/landings.py. Verification separately enumerated weak compositions of the untracked units in input order with base/verify.py. Both yielded the same required keys. They share the symbolic model, underlying plans and small-outcome generator.

| K | Input (m,B) | Occurrences by input type | Distinct signed inputs |
|---|---|---|---:|
| 4 | (10,2), (14,3) | 19,259 and 254,887 | 198,861 |
| 5 | (10,4), (14,5) | 112,194 and 807,563 | 805,510 |

The two modes `threshold.py 4` and `threshold.py 5` require equality with the stored keys and replay the supplied signed flips to the increasing identity within budget. The executable checks this table before entering the dangerous episode. A signed flip lifts to the sum of the lengths of its current pieces. This covers the remaining cases of the induction. As an implementation check, check_dispatch.py created longer pieces and reached all four types through the actual lookup code.

In suffix.py a single integer budget is maintained. At each stage, if the previous bound with margin three and the signed bound both fail, the remaining W minus thirteen times the available flips is either 16 or 17. Indeed the starting margin is 5, rounding adds at most 12, and an episode cannot increase that difference. Failing the three-point test requires at least 16. These two values select the four- and five-point cases respectively.

## Starting and finishing

For n ≥ 12 and a stack of singletons, the opening gives at least five saved points, at least n−5 ≥ 7 remaining runs and at least one block. The suffix gives five more. For an input with any block, the saving against 21n is at least 14(n−m). With at least six runs the old three-point saving suffices. With five or fewer the saving covers even an excess of 24. At n = 10 and 11 the earlier bound with numerator 21n−6 rounds to the same value as 21n−10. The executable uses exact breadth-first search for the fallback at n ≤ 9. The exhaustive test also checks the actual distance against the new cap at these sizes.

The resulting proposal is floor((21n−10)/13). The larger asymptotic improvement relative to the PR comes from the earlier 21/13 coefficient. The new opening and endgame only change the additive constant.
