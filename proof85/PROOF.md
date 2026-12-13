# Paying for a strict improvement over 8/5

For an arbitrary permutation $p$ of $0,\ldots,n-1$, let $d(p)$ be the minimum length of a list of prefix reversals taking $p$ to the identity. Write $f(n)=\max_p d(p)$. The theorem is

$$
10830 f(n)+5775\ \le\ 17327n\qquad(n\ge1).
$$

The result uses two ingredients. A finite decision program turns a partially grouped stack of weight $W$ into a sorted one on a budget of at most $\max(50,W+2)$ points, at five points per flip. A second program earns a surplus before that traversal starts. The key to lowering the **coefficient** is that the surplus grows with $n$.

[Diameter.lean](lean/Direct/Diameter.lean) defines the problem without referring to either program. It proves that the least sufficient bound is attained as a minimum distance. [Bound.lean](lean/Direct/Bound.lean) provides actual legal prefix lengths with a stronger integer bound. The proof below describes which inequalities are proved symbolically and where the finite checks enter.

**Why sorting to the identity is general.** To take a stack to any specified target order, give each pancake the number of its position in that target. Relabeling commutes with every prefix reversal. A sorting word for those numbers takes the original stack to the target, with exactly the same flip lengths. Conversely, sorting to the identity is one of the pairs of orders. [Between.lean](lean/Direct/Between.lean) proves that the two worst cases coincide. Its upper bound also applies to arbitrary label types, even when equal labels are distinguished temporarily by their target positions.

## 1. Why the 13/8 obstruction no longer applies

The [earlier calculation](../docs/13-8.md#6-exact-optimality-of-138-for-the-current-move-set-and-two-weight-potential) fixes a list of local moves and requires each to pay for itself. Its two tight examples require $3a+b\ge7$ and $5a-b\ge6$ for weights $a,b$ measured in flips. Together these force $a\ge13/8$.

Here $a=8/5$ and $b=10/5$. The second example pays exactly, but the first gives only $34/5<7$. Simply reweighting that old list would fail. Our decision program can learn the contacts exposed by a simulated sequence and execute a different sequence from the original stack. The proof therefore verifies the **new** program on all possible answers to its questions. Its final stage also has specific ways to finish small remainders without a fresh invocation of the ordinary traversal.

This explains the scope of the change. Every physical operation still takes a prefix, reverses it and puts it back. Bookkeeping operations neither move a pancake nor count as a flip.

The physical operation is unchanged. [Check79.lean](Check79.lean) imports the original `applyFlips` definition, proves equality with the new evaluator for every stack and every list of cuts, and states the stronger guarantee in that original vocabulary. The new proof does not depend on the 13/8 upper bound.

## 2. Pieces and their cost

Two labels are neighbors if they differ by one on the cycle of labels modulo $n$. Keep a decomposition of the stack into contiguous pieces, each following this cycle in either direction. A singleton has weight 8. A piece of length at least two, called a bar, has weight 10. Thus $W=8S+10B$, where $S$ and $B$ count pieces. We may start with all singletons, so $W=8n$. The pieces need not be maximal.

A prefix reversal ending at a piece boundary reverses the order of the affected pieces and each piece's orientation. When two exposed ends are neighbors in the label cycle, they may be joined at zero physical cost. For two singletons, a singleton and a bar, or two bars, the weight drops by 6, 8 or 10 respectively. A flip that produces one such join therefore earns a net 1, 3 or 5 points. Sequences can include setup flips that earn nothing immediately.

The proof uses cyclic adjacency only for this accounting. Even a single bar might wrap around zero or face the wrong way. Sorting means the exact linear list `List.range n`. See [Walk](lean/Pancakes/Walk.lean), [Model](lean/Pancakes/Model.lean), [Script](lean/Direct/Script.lean) and [Execute](lean/Direct/Execute.lean). A symbolic cut of physical length 0 or 1 is omitted from the final legal word.

## 3. The ordinary traversal

Let $A(W)=\max(W+2,R(W))$ where the reserve $R$ is given below.

| $W$ | 0–19 | 20–27 | 28–35 | 36–39 | 40–45 | 46 and above |
|---|---:|---:|---:|---:|---:|---:|
| $R(W)$ | 20 | 25 | 35 | 40 | 45 | 50 |

**Traversal lemma.** Given a real stack and a valid decomposition of weight $W$, there is a legal sorting word of length at most $\lfloor A(W)/5\rfloor$. In particular $A(W)\le\max(50,W+2)$.

Here is the finite verification behind this lemma.

1. A symbolic view records named pieces by their two ends. A gap represents an arbitrary list of hidden pieces, possibly empty. The proof carries their total weight separately. Reversing a gap preserves its weight.
2. An instruction can expose a gap boundary, ask for a neighbor of a visible end, hide information, or supply a word. An endpoint query may use a simulated sequence to identify the relevant end. Learning a contact updates the starting view. If the simulated piece already spans the stack, a separate closing condition has to hold.
3. [Decide](lean/Direct/Decide.lean) proves that a real input either yields a finish, yields a cheaper decomposition, or selects a listed successor. [Graph](lean/Direct/Graph.lean) checks the selected address, the full successor list and strict descent in the program address. Each instruction is checked on its actual symbolic input. A successful lookup by itself proves nothing.
4. [Last](lean/Direct/Last.lean) checks the payment. An ordinary continuation has $W'<W$ and $5k+A(W')\le A(W)$ for the $k$ charged flips. When the reserve makes this stronger than $5k+W'\le W$, the incoming episode may have to finish directly. After the other payment tests, the only weights requiring the extra reserve check are $20,28,30,32,36,40,42,46$. The checker enumerates the possible hidden weight and verifies the relevant signed piece orders. The test includes a target interval cut internally by the boundary at zero.
5. The endgame covers 29 piece shapes and 12,032 signed orders in the special order table. Of these, 12,024 are handled directly and eight need the earlier state. The eight are explicit in [OrderData](lean/Direct/OrderData.lean). [RuleBook](lean/Direct/RuleBook.lean), [Compact](lean/Direct/Compact.lean) and [Recovery](lean/Direct/Recovery.lean) check the permitted repairs and their use. Labels, lengths and legal physical cuts are related by [Collapse](lean/Direct/Collapse.lean) and [Rotations](lean/Direct/Rotations.lean).
6. [Certificate](lean/Direct/Certificate.lean) supplies the initial program proof. [Run](lean/Direct/Run.lean) first inducts on the program address to obtain a whole episode, then on $W$ to concatenate episodes. A zero-flip continuation still decreases $W$. This proves the traversal lemma.

The distinction between a gap and a visible singleton matters. The proof never assumes a bound on the number of pancakes inside a gap. The tables are finite because they operate on views, with separate arguments justifying every collapse and every change back to physical prefix lengths.

## 4. Local savings

Start with $n\ge13$ and all singletons. A local step has a charged length $k$, decreases $W$ by $\Delta$, and earns the surplus $\Delta-5k$. Two finite strategy lemmas are used.

| Step | Maximum $k$ | Minimum surplus | Conditions |
|---|---:|---:|---|
| Opening | 10 | 6 | All singletons, using the physical top |
| Repeat | 9 | 1 | A suitable starting singleton, with the setup already charged |

The programs ask about neighbors in cyclic label order or neighbors in the physical stack. They work with visible singletons and gaps. Existing bars are protected during the repeat strategy. Each terminal supplies cuts and free joins. The checker establishes both the length and the surplus. See [Protocol](lean/Direct/Protocol.lean), [Opening](lean/Direct/Opening.lean), [Guarded](lean/Direct/Guarded.lean) and [LocalPlan](lean/Direct/LocalPlan.lean).

A repeat attempt can encounter a protected bar. In that case the attempt is discarded before changing the stack. The next section shows how to guarantee a successful starting point for every repeat we actually need.

## Why a starting point remains

Let $D=n-S$ be the number of labels in bars. Exclude these $D$ starting labels first. Consider any other attempted start, and the *first* query that enters a bar. Its parent label is outside all bars. The query direction is one of four signed neighbor steps, two in label order and two in physical order.

**Entry lemma.** For a fixed bar and a fixed direction, at most one label of that bar can be entered from outside. The bar is contiguous in physical order and an interval in cyclic label order. An entry from outside can only be at the appropriate endpoint. If there is no such endpoint there is no entry. [Fence](lean/Direct/Fence.lean) proves the bound, including the cyclic boundary.

**Recovering the starting label.** Each query in the repeat program has a certificate naming one of 359 deterministic procedures. A procedure has a fixed first direction. Starting at the blocked label it inverts that step to obtain the parent, then follows contacts known from the attempted search. It can branch on relative physical order and equality among visited labels. A step can use an earlier visited label, so revisiting a label is explicitly accounted for.

There are 853 non-root query names. Different queries can use the same procedure when the observed identities or orders tell the procedure how to distinguish them. For a fixed physical stack and blocked label a procedure always returns **one** label. [Atlas](lean/Direct/Atlas.lean) proves that the local certificate makes it return the original start, and [CertifyAtlas](lean/Direct/CertifyAtlas.lean) requires such a certificate at each internal instruction. The independent [atlas audit](audit/atlas.py) checks 29,611 queries and 251,875 inverse steps.

Thus for each bar we exclude at most one further starting label per procedure. The union bound on all excluded origins is

$$
E=D+359B.
$$

Exclusions can overlap, which only helps. This is a deterministic statement about a fixed permutation. It makes no assumption that different queries or starting labels behave independently. Whenever $E<n$, [Exclusions](lean/Direct/Exclusions.lean) and [Guarded](lean/Direct/Guarded.lean) guarantee a successful repeat.

## 5. How fast exclusions can grow

Write $b$ for the number of new bars and $s$ for the number of singletons consumed by one local word. Old bars are protected. The weight change is $\Delta=8s-10b$. The quantity $W+6B=8S+16B$ cannot increase under reversals and joins. Hence $6b\le\Delta$ and $\Delta+10b$ is divisible by eight. The increase in the upper bound $E$ is $s+359b$.

Write the surplus as $6+h$ in the opening and $1+h$ in a repeat, with $h\ge0$. [Volume](lean/Direct/Volume.lean) proves

| Step | $b$ at most | $s$ at most | Increase in $E$ at most |
|---|---:|---:|---:|
| Opening | $8+6h$ | $17+12h$ | $2889+2166h$ |
| Repeat | $6+6h$ | $12+12h$ | $2166(1+h)$ |

For example, in a repeat with $h=0$ we have $\Delta=5k+1\le46$. The crude inequality $6b\le46$ would allow seven bars. Seven would require $k=9$, yet $46+70$ is not divisible by eight. With $b\le6$ we get $s\le\lfloor(46+60)/8\rfloor=13$ as a first estimate. The same divisibility condition rules out 13, since $8\cdot13=5k+1+10b$ is impossible modulo five. The proof checks the opening and all larger $h$ using the same integer constraints.

To see the total, set

$$
t=\left\lfloor\frac{\max(0,n-724)}{2166}\right\rfloor.
$$

For $t>0$, $2889+2166(t-1)<n$. We want a total surplus of at least $6+t$. The opening earns $6+h_0$. Every repeat earns $1+h_i$. While the target is still unmet, the cumulative surplus beyond six is an integer $j\le t-1$. The excluded count is at most $2889+2166j<n$, so another repeat exists. An extra point earned in one step pays for the same extra exclusions as a whole further repeat. At most $t$ repeats are needed. For $t=0$ the opening alone meets the target.

The implementation can stop earlier if the traversal is already affordable. In [Amplify](lean/Direct/Amplify.lean), `risk` is $(10+8\cdot359)B$. The identity $8E=8n-W+\mathrm{risk}$ turns $E<n$ into $\mathrm{risk}<W$. This avoids divisions inside the induction.

## 6. Paying for the finish and rounding

Start with $8n-4-t$ points. Let $K$ be the number of flips charged before the traversal. When the target surplus is met, $W+5K\le8n-6-t$. This pays for $W+2$. It also leaves at least 50 points, because $K\le10+9t$ and $46t+104\le8n$ for $n\ge13$. Thus the whole traversal, including its reserve, fits the remaining budget. The main place where a constant could be lost is the small remainder, which is why the reserve was included in the traversal lemma.

We have proved $5f(n)\le8n-4-t$. Also $2166t\ge n-724-2165=n-2889$, even if the right-hand side is negative. Multiplication and substitution give

$$
10830 f(n)\le (8\cdot2166-1)n-(4\cdot2166-2889)
=17327n-5775.
$$

In particular the coefficient improves by $1/10830$ over $8/5$. The opening alone would only have reduced the additive constant. The strict comparison with the rounded 13/8 bound at every positive size uses the stronger integer cap, including the small cases below.

## 7. Small stacks and sharpness

Sizes through twelve use separate certificates. [Planes](lean/Direct/Planes.lean) represents many permutations by the bits of a list of natural numbers. The proof interprets each bit position as a separate stack, verifies the effect of masked reversals at each position, and proves that the initial grid covers every permutation.

For larger layers the inverse construction removes the maximum. If the stack is $L\,m\,R$, placing $m$ at the bottom in at most two flips leaves $\mathrm{reverse}(R)\,L$. A shorter word for that predecessor immediately gives a word for the new stack. When the allowance is too small, [Depth](lean/Direct/Depth.lean) and [Residues](lean/Direct/Residues.lean) use verified coverage of exceptional columns to supply different words. A lookup is accompanied by a check that the actual column matches. At the final layer there are six predecessor stacks of size eleven requiring 13 flips. All 72 insertions of a new maximum into them have words of length at most 14.

For a matching lower bound, [Witness](lean/Direct/Witness.lean) gives one hard permutation for each size. Count nonconsecutive adjacencies, including the bottom against a fixed sentinel $n$. A prefix reversal changes at most one boundary. If the gap count alone cannot prove the required lower bound, check every possible first flip recursively with a smaller bound. At twelve, the witness is `[0,2,11,6,9,4,7,1,8,3,10,5]`.

The matched diameters from zero through twelve are $0,0,1,3,4,5,7,8,9,10,11,13,14$. For $n>12$ the construction can keep placing a maximum for at most two additional flips each. [Small](lean/Direct/Small.lean) gives $2n-10$. [Direct](lean/Direct.lean) chooses the cheaper of placement and the uniform construction. [Select](lean/Direct/Select.lean) and [Bound](lean/Direct/Bound.lean) check all remaining integer comparisons, including the transition sizes.

## 8. Executable interpretation

The formal algorithm produces a list of legal prefix lengths. Optional proposals are replayed from the original stack and must be within the cap. A valid proposal above the cap cannot be better than the fallback. If no proposal qualifies, [Select](lean/Direct/Select.lean) calls the constructive algorithm. The resulting [comparison theorem](lean/Direct/Compare.lean) applies to arbitrary proposals, regardless of how they were obtained.

For the special strides $n/2\pm1$ with $n=4t+8$, the [upper words](lean/Direct/StridePaths.lean) and [lower bounds](lean/Direct/StrideBound.lean) also give individual shortest solutions of length $n+1$, even with an already sorted suffix. Those results are separate from the worst-case theorem. The latter makes no claim that every returned word is shortest.
