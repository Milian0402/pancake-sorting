[Overview](README.md) · [Research history](HISTORY.md) · [An exact example](docs/EXACT.md) · [Benchmarks](docs/BENCHMARKS.md)

# How the bound goes below 8/5

For an ordering $p$ of the labels $0,\ldots,n-1$, let $d(p)$ be the shortest length of a sequence of prefix reversals that sorts it. A legal reversal has length between 2 and $n$. The pancake number is $f(n)=\max_p d(p)$.

**Theorem.** For every $n\ge1$,

$$
10830 f(n) + 5775 \le 17327n.
$$

The leading coefficient is $17327/10830 = 8/5 - 1/10830$. This page derives the inequality from three computer-checked constructions and explains where the constants come from. The [verification notes](#what-lean-checked) identify the parts that depend on the finite certificates.

## How far is this from optimal?

A lower bound asks how many flips some stack must require. Heydari and Sudborough obtained $15n/14$ when $n$ is a multiple of 14. [Marcin Peczarski, *Note on pancake sorting* (2026)](https://doi.org/10.1016/j.ipl.2025.106597) extended the result to every $n\ge6$. Combining that result with the upper bound here gives

$$
\left\lfloor\frac{15n+9}{14}\right\rfloor
\le f(n) \le
\left\lfloor\frac{17327n-5775}{10830}\right\rfloor
\qquad (n\ge6).
$$

The general lower bound comes from the cited paper. The Lean project proves the upper bound and separately establishes [exact values through 12](proof85/lean/Direct/Diameter.lean#L93-L96).

## Why a new set of moves mattered

In the [earlier 13/8 argument](HISTORY.md#december), assign a cost of $a$ flips to a single pancake and $b$ to a longer group. Two of the prescribed sequences impose

$$
3a+b\ge7,\qquad 5a-b\ge6.
$$

Adding them forces $8a\ge13$. This limits what those particular moves and weights can prove. A different sequence can still sort the same stack more cheaply. In fact, the two full stacks used for those inequalities each took 15 flips with the earlier sorter. Their exact minima are 11 and 10.

The new strategy can simulate a sequence to learn which ends would meet, then choose a different sequence from the original stack. Only the flips actually made count.

## A budget for the stack

Use cyclic order when recognizing neighbors, so 0 and $n-1$ count as neighbors. Split the stack into individual pancakes and contiguous runs of two or more consecutive labels in either direction. Call such a run a **bar**. Runs need not be maximal. A stack can always start as $n$ singletons.

Let $S$ count singletons and $B$ count bars. Give the stack weight $W=8S+10B$ and charge five points per flip. When two exposed ends are neighbors, we can describe their pieces as one run without moving anything.

| Pieces joined | Weight before | Weight after | Points left after one flip |
|:---|---:|---:|---:|
| Two singletons | 16 | 10 | 1 |
| A singleton and a bar | 18 | 10 | 3 |
| Two bars | 20 | 10 | 5 |

A sequence of $k$ flips that lowers the weight by $\Delta$ has **surplus** $\Delta-5k$. Setup flips count even when they make no join. Cyclic order is only an accounting device. The final stack must be in ordinary increasing order, with 0 on top.

## Three finite constructions

| Construction | When it applies | What it guarantees |
|:---|:---|:---|
| Finish | Any valid decomposition of weight $W$ | Sort within $\max(50,W+2)$ points |
| Opening | All singletons, $n\ge13$ | At most 10 flips, at least 6 points of surplus |
| Repeat | A suitable starting singleton, avoiding the existing bars | At most 9 flips including setup, at least 1 point of surplus |

The opening pays for the two extra points in the finish and still leaves four points. **A one-time saving changes the additive constant.** To improve the coefficient, the proof needs a number of savings that grows with $n$.

<details>
<summary>How a finite construction can cover unbounded stacks</summary>

A decision tree records visible pieces by their endpoints. An unknown region stands for any number of hidden pieces, including zero. The checker derives the possible answers when the tree requests a neighbor in the physical stack or in label order. An unknown region can reverse direction without changing its total weight.

For the finish, the actual allowance is $A(W)=\max(W+2,R(W))$.

| Weight | 0–19 | 20–27 | 28–35 | 36–39 | 40–45 | 46 and above |
|:---|---:|---:|---:|---:|---:|---:|
| Reserve $R(W)$ | 20 | 25 | 35 | 40 | 45 | 50 |

Every branch either finishes or gives a strictly lighter decomposition of weight $W'$ with $5k+A(W')\le A(W)$. The proof checks that the branch covers the physical input, that all required successor branches exist, and that following the tree terminates. Induction on the weight then permits repeated use of the tree.

The small endgames include 12,032 signed orders of pieces, where the sign indicates the direction of a run. Direct handling covers 12,024. The other eight use information from the preceding state. The independent replay checked 1,417,250 terminal sequences for the opening and 192,564 for the repeat. These are counts of checks within the decision trees. The all-size argument comes from the interpretation of the unknown regions and the two inductions.

</details>

## Where the next saving comes from

Trying a start that would touch an existing bar costs no flips. We can examine it and discard it before changing the stack. The question is whether at least one candidate must succeed.

There are $D=n-S$ labels already in bars. Exclude these first. If an attempted start outside a bar fails, consider the first query to enter a bar. It must come from outside, in one of four directions, forward or backward either in physical order or in cyclic label order.

A bar is an interval in both orders. For any one direction, entry from outside can occur at only one endpoint. The repeat certificate supplies **359 ways to reconstruct the starting label** from such a blocked query. Each reconstruction fixes its entry direction and traces earlier contacts, branching on their order or equality. For a fixed bar and a fixed reconstruction there is at most one possible start.

Across the 29,611 queries checked, every first obstruction has such a reconstruction. Thus an upper bound on the number of excluded starts is

$$
E=D+359B.
$$

Overlapping exclusions only help. Whenever $E<n$, at least one starting label works.

## Where 2,166 comes from

Suppose a step consumes $s$ singletons and creates $b$ bars, leaving all older bars intact. It increases $E$ by $s+359b$. Write $h$ for the surplus beyond the minimum guaranteed by that step.

| Step | Surplus | New bars at most | Singletons consumed at most | Increase in $E$ at most |
|:---|---:|---:|---:|---:|
| Opening | $6+h$ | $8+6h$ | $17+12h$ | $2889+2166h$ |
| Repeat | $1+h$ | $6+6h$ | $12+12h$ | $2166(1+h)$ |

In particular a repeat that earns one point consumes at most 12 singletons and creates at most six bars. Hence $12+359\cdot6=2166$.

<details>
<summary>Check the integer arithmetic behind the table</summary>

Each new bar uses at least two singletons. Therefore $s\ge2b$, $\Delta=8s-10b\ge6b$ and $8s=\Delta+10b$. In particular $s\le\Delta/3$.

With no excess, the opening gives $\Delta=5k+6\le56$. Nine bars would force $k=10$ and $8s=56+90=146$, impossible. Thus $b\le8$ and $s\le17$.

For a repeat with no excess, $\Delta=5k+1\le46$. Seven bars would force $k=9$ and $8s=46+70=116$, also impossible. So $b\le6$ and $s\le13$. The value 13 is impossible because $8\cdot13$ is 4 modulo 5, while $5k+1+10b$ is 1 modulo 5.

For $h\ge1$, use $\Delta\le56+h$ or $\Delta\le46+h$ respectively in $b\le\Delta/6$ and $s\le\Delta/3$. These give the stated bounds with room to spare. Each additional point covers at most $12+359\cdot6$ more exclusions.

</details>

## Paying for the finish

For $n\ge13$ put

$$
t=\left\lfloor\frac{\max(0,n-724)}{2166}\right\rfloor.
$$

Aim for a total surplus of $6+t$. The opening guarantees six. While the target is unmet, the extra surplus $j$ so far satisfies $j\le t-1$. The table gives

$$
E\le2889+2166j\le2889+2166(t-1)<n.
$$

Another start therefore exists. At most $t$ repeats are needed. When $t=0$ the opening is enough.

After $m$ flips in these steps, $W+5m\le8n-6-t$. Starting with $8n-4-t$ points leaves at least $W+2$. It also leaves at least 50 because $m\le10+9t$ and $46t+104\le8n$ for $n\ge13$. The finish is paid for in either case.

Consequently $5f(n)\le8n-4-t$. Rounding down costs at most 2,165 in the numerator of $t$, so $2166t\ge n-2889$. Multiplying by 2,166 gives

$$
10830 f(n)\le(8\cdot2166-1)n-(4\cdot2166-2889)=17327n-5775.
$$

## The integer bound

For $n$ from 0 through 12 the exact values are $0,0,1,3,4,5,7,8,9,10,11,13,14$. The proof gives a sorting sequence within the bound for every stack at each size and a matching hard stack. Direct substitution handles the small positive sizes in the theorem. The empty stack needs no flips.

For $n>12$, putting the largest remaining pancake in place takes at most two flips. Stopping at size 12 gives $2(n-12)+14=2n-10$. Taking the better of this and the repeated strategy gives the stronger integer cap

$$
K(n)=\min\left(2n-10,\left\lfloor\frac{8n-4-t}{5}\right\rfloor\right) \qquad(n>12).
$$

| Size | Earlier 13/8 cap | Earlier 21/13 cap | Floor of 1.6n | Linear bound | Integer cap |
|---:|---:|---:|---:|---:|---:|
| 12 | 20 | 21 | 19 | 18 | **14** |
| 86 | 140 | 140 | 137 | 137 | **136** |
| 100 | 163 | 163 | 160 | 159 | **159** |
| 1,000 | 1,625 | 1,617 | 1,600 | 1,599 | **1,599** |
| 2,888 | 4,693 | 4,666 | 4,620 | 4,620 | **4,620** |
| 2,889 | 4,695 | 4,668 | 4,622 | 4,621 | **4,621** |
| 10,000 | 16,250 | 16,155 | 16,000 | 15,998 | **15,998** |
| 1,000,000 | 1,625,000 | 1,615,386 | 1,600,000 | 1,599,907 | **1,599,907** |

The integer cap is strictly below $\lfloor13n/8\rfloor$ at every positive size. It is also strictly below $8n/5$, even when rounding that expression down gives the same integer. The last tie with $\lfloor8n/5\rfloor$ is at 2,888.

**Any target order.** Relabel each pancake by its position in the target. Relabeling commutes with every prefix reversal, so the very same cuts take the original stack to that target. The worst distance between two orders therefore equals the worst distance to sorted order.

## What Lean checked

The final proof uses Lean 4.30.0-rc2. It constructs legal prefix lengths, proves that applying them sorts the stack and bounds their count. A separate theorem identifies the worst-case minimum with the least sufficient budget. The main proof has no custom axioms, proof holes or use of `native_decide`. The [axiom report](data/axioms.csv) lists the dependencies of 25 statements, including the comparisons, exact examples and faster checker.

The complete [Lean project](proof85/lean) and [finite certificates](proof85/CERTIFICATES.md) are included. The [technical proof](proof85/PROOF.md) follows the argument through the individual modules.

| To inspect | Start here |
|:---|:---|
| The ordinary finish and the small endings | [Last](proof85/lean/Direct/Last.lean) · [Certificate format](proof85/CERTIFICATES.md) |
| The first saving and the repeat | [Opening](proof85/lean/Direct/Opening.lean) · [Guarded](proof85/lean/Direct/Guarded.lean) |
| Counting blocked starts | [Fence](proof85/lean/Direct/Fence.lean) · [Atlas](proof85/lean/Direct/Atlas.lean) · [CertifyAtlas](proof85/lean/Direct/CertifyAtlas.lean) |
| Repetition and the integer budget | [Amplify](proof85/lean/Direct/Amplify.lean) · [Select](proof85/lean/Direct/Select.lean) |
| The sorting sequence, diameter and arbitrary targets | [Bound](proof85/lean/Direct/Bound.lean) · [Diameter](proof85/lean/Direct/Diameter.lean) · [Between](proof85/lean/Direct/Between.lean) |

Run `make -C proof85 verify-lean` from the repository root to regenerate the inputs, check the proof and run [the axiom audit](proof85/lean/Trust.lean). See the [verification guide](docs/VERIFY.md) for requirements. Timings and native implementations have their own [empirical checks](docs/BENCHMARKS.md).

[How the proof developed](HISTORY.md) · [A shortest solution by hand](docs/EXACT.md)
