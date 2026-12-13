# A proposed upper bound of ⌊(13n − 5)/8⌋ for pancake sorting

> **Historical note.** The 48 cases mentioned in Section 5 are preserved in [examples.json](examples.json). The [subsequent argument](argument.md) uses [repairs.json.gz](repairs.json.gz). The [Lean proof](../../proof21/README.md) establishes the 21/13 coefficient with a different additive constant.

11 December 2026 · [PR #79](../../docs/13-8.md) · [Base commit 801e1e8](../../archive/13-8-initial/README.md)

**Claim.** Conditional on the maximal cyclic run reduction and prefix actions of PR #79, every permutation of n ≥ 2 elements can be sorted in at most ⌊(13n − 5)/8⌋ prefix reversals. This is a computer-assisted argument with a replayable certificate. The reduction and coverage argument below still need independent review. There is no Lean formalization of this new bound.

The PR gives ⌊(13n + 15)/8⌋. This reduces that integer ceiling by two or three flips for each n. The previous trial gave ⌊(13n + 6)/8⌋. The leading coefficient remains 13/8. The proposed bound concerns flips. Loading large finishing tables and comparing two solutions adds computation.

## Why look one episode earlier?

Near the end, the original algorithm can first make one cyclic run and then spend up to four more flips putting the numerical break in the right place. Sometimes it is cheaper to aim directly at the identity while there are still several runs. The difficulty is that an episode can jump over the entire range in which an improved finish is available. The larger table catches every potentially expensive jump before it happens.

On the stack `0 3 1 6 4 5 7 8 2` the PR uses 14 flips. A direct signed finish uses seven, with prefix lengths `2 4 6 5 8 9 3`.

## 1. Potential and the finite objects

Label pancakes from 0 to n−1. A run is a maximal contiguous string of cyclic neighbors in either direction. Let S count singleton runs and B count longer runs. Write Φ = 13S + 17B. Each PR episode of d flips reduces the number of runs and releases at least 8d points, subject to the PR's separate terminal conventions. The new algorithm takes over before the three-run special termination. A spanning run can always be sorted in at most four flips.

Use one symbol for a singleton and two endpoint symbols for any longer run. Keep orientations. Suppressing interiors preserves the cyclic order of all these symbols and all joins between distinct runs. At a cut between the maximum and zero inside a block, split it into two nonempty ordinary intervals. Rank all ordinary intervals in increasing numerical order and give each a sign for its direction. A true singleton may ignore its sign. Both pieces of a split block keep a sign even if one has length one.

A signed move reverses a prefix of pieces and changes its signs. It lifts to flipping the sum of those piece lengths, with the length list itself reversed over that prefix. Thus a verified signed word sorts every realization of its key. A length-one physical flip can be dropped, as can successive identical flips in pairs. Varying the location of the numerical break inside a given initial block changes piece lengths but preserves the signed key. The only other break positions are between runs.

## 2. A stronger budget from six runs onward

For a stack with at least six maximal runs, the new rule aims to sort in F flips with

$$
8F \leq \Phi - 2.
$$

For two through six maximal runs, enumerate the type of each run, the cyclic ordering of runs with the first physical run as the anchor, both orientations of every block and every numerical rotation of the endpoint labels. Discard inputs already joined across a run boundary. The checker verifies the following maxima for the supplied plans. These are upper bounds for the plans, without an optimality assumption.

| Maximal runs | Signed plans | Maximum of 8F − Φ |
|---:|---:|---:|
| 2 | 8 | 6 |
| 3 | 118 | 9 |
| 4 | 1,288 | 4 |
| 5 | 19,816 | 3 |
| 6 | 356,848 | −2 |

Six is the induction base. For more than six runs, take a larger table entry immediately if present. Otherwise consider one PR episode. If at least six runs remain, induction and nonnegative episode slack suffice.

### Episodes outside the ordinary certificate

- A one-flip direct join leaves at least six runs. For a two-flip block join the guaranteed slack is 1. If two joins occur, at least five runs remain and the extra join adds at least 9 points, covering the five-run excess of 3 with room to spare.
- The four-flip probe joins a singleton and two blocks into one block for a drop of 30. If it is executed because of an additional join, three joins leave at least four runs with slack at least 7. Four joins leave at least three with slack at least 16. These cover the table above. A prefix reversal creates at most one new adjacency.
- If the four-flip probe has exactly two joins and a favorable fifth flip follows, at least four runs remain. A block-block join gives slack 7, which suffices. A singleton-block join gives slack 3. Include these latter possibilities in the inverse enumeration below. There are three original hard cases. In each, a singleton on top after the probe can target the left end of a block in one of three gaps or the merged block. A block on top can target a singleton in one of three gaps. These give 3 × (4 + 3) = 21 templates. The target in the reversed region is reversed on mapping back to the input.

### Ordinary leaves and the 21 additional templates

Keep every declared final chain together. Expand each opaque gap into its original runs in the correct order and orientation. Call the resulting pieces units. The units may still join each other. Let P be their potential before those extra joins and let σ = Φ − 8d − P. The untouched contents of gaps cancel. Thus σ is exactly the symbolic slack recorded by the PR, or 3 for the additional fifth-flip templates.

If there are at least six units, either induction applies directly or they join down to at most five runs. Each extra join releases at least 9 points. Reaching five runs saves at least 9 against an excess of 3. Reaching four or fewer saves at least 18 against a worst excess of 15, including the spanning run.

It remains to consider at most five units. For one unit the excess is at most 8 × 4 − 17 = 15. For two through five, repeat the compact enumeration, this time retaining boundaries that already join. Recombine into actual maximal runs and compute E = 8F − P using the small table, allowing four flips for one actual run. A compact cycle of two singleton symbols is irrelevant since a declared merge has produced a block. Only E > −2 can matter. The checker finds 82 exceptional shapes, comprising 13 with two units, 12 with three, 28 with four and 29 with five.

Whenever E − σ ≤ −2, the episode followed by the small finish meets the budget. For every other possibility, sort the **input** of that episode directly instead.

## 3. Covering all such inputs

For each ordinary leaf and each extra template, retain the input list, declared target edges, final oriented chains, oriented gaps and slack. Skip slack ≥ 17, sufficient even with one final run. Compare the output with each dangerous shape from Section 2.

1. Match each named chain to one unit of the same type. Assign the other units in every possible distribution to the gaps, preserving order and undoing any reversal on the way back. A gap may receive zero units.
2. Restore the complete sequence of retained input endpoints inside each chain, in the cyclic order prescribed by the matched orientation. If the numerical break is within that unit, try every internal boundary of the restored sequence. With a single spanning chain try both orientations and every rotation.
3. Map the resulting labels to the physical input order. Reject a missing declared target adjacency or a join between consecutive original runs. Test every surviving input of at least seven runs against the larger signed table.

Every real input gives such an assignment by following its actual pieces through the symbolic cuts. The physical cuts never split an original run or a declared chain. Any undeclared temporary joins can be ignored until the end. Conversely, an unnecessarily included input only adds a plan to verify. This argument uses the PR's correspondence between symbolic cuts and prefix reversals on actual maximal runs.

The checking enumeration finds 225,975 occurrences from ordinary leaves and 784 from the fifth-flip templates. They reduce to **222,661 distinct signed keys**, all covered with 8F ≤ Φ − 2. No required key has more than 14 pieces. This justifies skipping the table lookup above 14 runs. The generator assigns units recursively in output order. The checker separately enumerates how many went into each gap in input order and reconstructs the target cycle by sorting the oriented chains. They share the original leaf replay and the definitions of the compact shapes and fifth-flip templates.

Therefore any episode that could exceed the induction budget has a verified alternative from its input. Every other episode descends to fewer runs within budget. This proves the claimed six-run rule conditional on the reduction and finite checks.

## 4. Paying for the start

For n ≥ 9, any initial block saves at least 9 points relative to 13n. With at least six runs this suffices. With two to five runs there are at least four elements beyond one per run. Each such element saves at least 9 points, enough even for the small table's excess of 9. A single run costs at most four flips.

If all runs are singletons, the first three PR actions are direct joins. The first pairs two singletons. The next top is a singleton with at least one singleton neighbor, since its two cyclic neighbors cannot be the two adjacent labels of the new length-two block. The second action therefore also pairs two singletons. The new top after that flip was just above the selected target, in a different maximal run. It cannot be a cyclic neighbor of the selected target, which is now at the bottom of the newest block. A singleton top cannot point to two block bottoms. A block top cannot point with its first endpoint to the bottom of the only other block. Thus the third action is direct as well.

Each direct join saves at least one point beyond the cost of the flip. At least six runs remain. Combining the three saved points with the two from the finishing rule gives 8F ≤ 13n − 5. For n ≤ 8 a breadth-first traversal from the identity gives explicit solutions for all inputs and the checker replays them. The sorter also compares with the original PR sequence and keeps the shorter valid answer.

## 5. A separate attempt at 21/13

For Ψ = 21S + 28B, charge 13 per flip. Of 3,453 ordinary PR leaves, 386 fall short by one point. Each removes five singletons, gains one block and uses six flips. The search now certifies alternatives for **338** of them. A useful tactic was to inspect the end of the gap that a near-paying word would expose at the top. That observation can guide a different sequence from the original stack. The checker considers the empty gap, singleton and block possibilities, and every allowed outcome of each endpoint observation.

The 48 open leaves are 16 in family 3-1, 22 in 8-1 and 10 in 9-1. The bundle gives a concrete input reaching each under the original implementation, all with actual slack −1. A bounded search found a paying two-flip alternative on 42 of these inputs and a three-flip one on the other six. Each input is just one realization of its branch. The universal coefficient remains open.

The new additive bound already implies the numerical target ⌊(21n + 24)/13⌋ through n = 264. Before rounding, the two expressions cross at n = 257. Checking the floors for 258 through 265 gives the first shortfall at 265, where the proposed bound gives 430 and the target gives 429. This comparison alone says nothing about whether a particular 265-pancake stack needs that many flips.
