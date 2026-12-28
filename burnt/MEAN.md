# The mean burnt pancake distance

Choose the order of $n$ pancakes uniformly and toss a fair coin independently for each sign. Each flip reverses a nonempty prefix and changes every sign in it. Let $D=D_n$ be the minimum number of flips needed to reach $(1,\ldots,n)$. Then

$$
\lim_{n\to\infty}\frac{(\mathbb E D-n)\log_2 n}{n}=1.
$$

[Cibulka, Theorem 5](https://arxiv.org/abs/0901.3119) gave a lower bound of order $n+\Omega(n/\log n)$. The argument below identifies the coefficient one by counting the cost of the $n$ signs. The matching upper bound comes from growing a stack in reverse and proving that sufficiently many **distinct** stacks are reached.

[The Lean theorem](lean/mean/MeanSharp.lean) · [Upper bound](#upper-bound)

## Correct contacts

Count a contact whenever adjacent entries $a,b$ satisfy $b=a+1$. This includes both $(i,i+1)$ and $(-(i+1),-i)$. Let $c(x)$ be the count in a stack $x$.

For $n\ge 2$, in any pair of consecutive positions, condition on the first signed entry. At most one of the $2(n-1)$ possible second entries completes a contact. Summing over the $n-1$ positions gives $\mathbb E c\le 1/2$. In particular, for $t>0$ at most a fraction $1/t$ of stacks have more than $t$ contacts.

A signed flip changes $(a,b)$ inside its prefix to $(-b,-a)$, preserving the contact test. Thus it can lower $c$ only by cutting a contact at the boundary. From a stack with $c$ contacts, at most $c$ flips lower the count, and each lowers it by one.

[Uniform sample and contact count](lean/mean/MeanWorld.lean) · [Flip analysis](lean/mean/MeanSteps.lean)

## A weighted tree of flips

Start at the positive identity and grow a tree to depth $N$. Allow all $n$ flips and a step that stays put. Reversing a shortest path and padding it with stays shows that every stack at distance at most $N$ occurs at a leaf. A stack may occur many times.

For an integer $k\ge 1$ set $A=nk$. Give a node with $c$ contacts weight

$$
W(c)=c! \cdot A^{n-1-c}.
$$

Decreasing $c$ by one multiplies the weight by $A/c$. This is exactly where we use the bound of $c$ choices. Together the children that decrease $c$ weigh at most $A W(c)$. Each other child weighs at most $W(c)$ since $A\ge n$. The total leaf weight is therefore at most $(A+n+1)^N(n-1)!$.

For an integer $t$ with $1\le t<n$, every leaf with at most $t$ contacts weighs at least $A^{n-1-t}$. Counting each eligible stack once, dividing by the $2^n n!$ possible signed stacks and dropping a factor $1/n$ gives

$$
\Pr(D\le N)\le
\frac1t+
\frac{(A+n+1)^N}{2^n A^{n-1-t}}.
$$

This argument allows a path to destroy contacts it already made. It also takes account of the many different paths that might lead to the same stack.

[Weight identities](lean/mean/MeanMass.lean) · [Tree bound](lean/mean/MeanBall.lean) · [Minimum distance](lean/mean/MeanDistance.lean)

## Extracting the coefficient

Fix $0<\varepsilon<1$. Write $L=\lfloor\log_2 n\rfloor$, take $t=L^2$ and set $N=n+\lfloor(1-\varepsilon)n/L\rfloor$. Choose $k$ large enough that $\log_2(1+2/k)<\varepsilon/4$ and then hold it fixed. The binary logarithm of the second term above is

$$
-n+(N-n+1+t)\log_2(nk) + N\log_2\left(1+\frac{n+1}{nk}\right).
$$

The middle term is $(1-\varepsilon+o(1))n$ and the last is at most $(\varepsilon/4+o(1))n$. The sum is at most $-\varepsilon n/2$ for all sufficiently large $n$. Hence $\Pr(D\le N)=o(1/L)$. The estimate $\mathbb E D\ge N\Pr(D>N)$ gives the claimed lower bound by letting $\varepsilon$ decrease to zero.

## Integer form of the lower bound

[`signed_mean_lower`](lean/mean/MeanLower.lean) proves that for every positive integer $r$, all sufficiently large $n$ satisfy

$$
rL\sum_x D(x)\ \ge\ 2^n n!\big(rLn+(r-1)n\big).
$$

The sum runs over every signed permutation exactly once. The [integer estimates](lean/mean/MeanScale.lean) use $t=8rL$, $k=2^{64r}$ and take $1+\lfloor(1-1/(2r))n/L\rfloor$ additional flips. The extra slack absorbs both exceptional sets. This version proves the same lower bound without real logarithms.

## Upper bound

We will build stacks that can be sorted in roughly one flip per pancake with one extra flip per block of nearly $L$ pancakes. The difficulty is that many choices in the construction can lead to the same stack. We first explain how many distinct stacks suffice.

**From a subset to the mean.** Suppose a fraction $\delta$ of the signed stacks can be sorted in at most $m$ flips. Expose a uniform stack one letter at a time. Two possible next letters $a,b$ admit a bijection of completions. If their absolute labels differ, replace the one occurrence of $|b|$ in the tail following $a$ by $|a|$, keeping its sign. Otherwise leave the tail unchanged. This alters at most two positions in the full stack.

Turning over an arbitrary interval costs at most three prefix flips. Flip through its far end, flip its own length, then repeat the first flip. Turning an interval and then its interior exchanges its endpoints and negates them. Two more singleton turns can correct their signs. Thus coupled stacks are [at distance at most 12](lean/mean/MeanClose.lean). By the triangle inequality, the possible conditional means at each exposure differ by at most 12.

Each increment $Z$ of the successive conditional means lies in $[-12,12]$ and has mean zero given the preceding letters. By convexity, the chord joining the endpoint values of $e^{-\lambda Z}$ bounds it from above. Its conditional expectation is thus at most $\cosh(12\lambda)\le e^{72\lambda^2}$, by the power series. The increments sum to $D-\mathbb E D$. Iterating the bound and applying Markov’s inequality to $e^{-\lambda(D-\mathbb E D)}$ with $\lambda=h/(144n)$ gives

$$
\Pr(D\le \mathbb E D-h)\le \exp\big(-h^2/(288n)\big),\qquad h\ge0.
$$

Taking $h=\mathbb E D-m$ when this is positive gives $\mathbb E D\le m+\sqrt{288n\ln(1/\delta)}$. Consequently $\delta\ge 2^{-o(n/L^2)}$ suffices for $\mathbb E D\le m+o(n/L)$. Lean proves the needed transfer directly with a [paired exponential moment](lean/mean/MeanConcentration.lean) and [integer inequalities](lean/mean/MeanTransfer.lean).

### Generate stacks in reverse

Fix an integer $r\ge1$. Set $\ell=\lfloor(1-1/(8r))L\rfloor$ and take $s$ to be the least integer above $n/L^4$ such that $n=s+j\ell$ for an integer $j$. For large $n$ we have $3\le\ell\le s$.

Start with $+1$. A **birth** chooses an item uniformly by position. If its absolute label is $i$, increase all larger absolute labels by one, keeping their signs. Replace the chosen item by $(i,i+1)$ or $(-(i+1),-i)$ according to its sign. Flip the prefix ending at the first new item. Undoing this flip restores a correct contact. Contract the two items into one and sort the shorter stack. Each flip in that sorting path lifts to one flip of whole blocks. Thus a birth increases the required budget by at most one.

Call the boundary after position $i$ a cut of rank $i$. Give each new cut a permanent name in order of birth. Use births to grow to size $s$. From each size $t=s+i\ell$, $0\le i<j$, take $\ell$ more births followed by a **setup**. Choose uniformly among the $t-1$ cut names present before those births, and flip the prefix ending at the chosen cut. Its replacement inherits the same name. The elementary three-flips-per-item bound on the seed gives every output a budget of $3s+j(\ell+1)$ flips.

Call these histories *restricted*. For comparison, *unrestricted* histories start from any signed seed of size $s$ and allow all $t+\ell$ setup lengths at each block. Let $w_t(y)$ count the ways one unrestricted block can produce $y$, counting the input stack too. Once the setup is undone, each inverse birth from a top letter $x$ requires the partner $1-x$ below it. The cut immediately above that partner determines the flip undoing the birth. Contraction then recovers the preceding stack. Thus each proposed setup length yields at most one explanation.

For example, splitting $-1$ in $(2,-1)$ gives $(3,-2,-1)$, then flipping the first two items gives $(2,-3,-1)$. The top $2$ singles out the partner $-1$ in position three. Reversing the first two items with sign changes restores the pair $(-2,-1)$, which contracts back to $-1$.

Dividing the total number of one-block histories by the number of possible outputs gives the mean of $w_t$ under **uniform** $y$,

$$
\frac{2^t t! \cdot \bigl[t(t+1)\cdots(t+\ell-1)\bigr] \cdot (t+\ell)}
{2^{t+\ell}(t+\ell)!}=\frac{t}{2^\ell}.
$$

We must control this multiplicity under the **restricted** experiment, where outputs need not be uniform.

[Births and contraction](lean/mean/MeanSplit.lean) · [Multiplicity](lean/mean/MeanBlock.lean) · [Named histories](lean/mean/MeanNamed.lean)

### Test a proposed setup

Give each item $x$ an upper end $x$ and a lower end $-x$. Red edges represent physical cuts, joining the lower end of one item to the upper end of the next. Blue edges join pairs of ends whose labels sum to one, as in the sorted stack. Each colour is a matching. A **window** is a directed alternating walk starting and ending with red edges, using distinct cuts. Its length is the number of cuts. Put $k=\ell+1$. There are at most $2t$ windows of length $k$ at size $t$, since the initial directed cut determines the rest. A particular rank occurs in at most $2k$ windows, since its place and direction determine the walk in both directions.

The path from the exposed top starts with a blue edge if one exists, and is empty otherwise. Each birth extends it at the front by one new cut. Indeed the new top $x$ is paired with $1-x$ on the new cut, and the other end of that cut is the old top under relabelling. The two exterior ends of the split item represent its original ends, so all old red and blue incidences survive. In particular a birth creates no circuit.

Consider any proper prefix flip. Write $T$ for the old top and $A,B$ for the ends immediately above and below its cut. The flip removes $AB$, makes $A$ the new top and inserts $TB$. Two observations control the exceptional cases.

- A new alternating circuit of at most $\ell$ cuts would use $TB$. Removing this edge would give an old path from $T$ to $B$ reaching the cut $AB$ within $\ell$ cuts. Every permitted setup avoids this, since the first $\ell$ cuts from the top are the new ones. By induction the restricted outputs have no such short circuit.
- Suppose we undo a proposed setup on one such output. The path from $A$ used to undo the births might reach the replacement $TB$ within $\ell$ cuts. If it reaches $B$ first, closing the preceding path by $AB$ gives an old short circuit. If it reaches $T$ first, tracing backwards from $T$ places $AB$ among the first $\ell$ cuts from the old top.

Thus apart from at most $k$ choices (these $\ell$ cuts and the full flip), a successful trial traces a window in the output, beginning with $AB$ directed from $B$ to $A$. The output end of a directed cut is where its red edge finishes. Record the rank and a sign, positive if that end lies above the cut. At each visit the current mark must be positive. The flip reverses the order of the cuts above it and negates their marks. Contraction at an inverse birth removes the cut and shifts all lower ranks up one position. These rank changes are independent of the marks. Hence for any ordered vector of ranks at most one orientation vector passes the trial.

[Windows](lean/mean/MeanWindows.lean) · [Circuits](lean/mean/MeanSafe.lean) · [Exceptions](lean/mean/MeanPass.lean) · [Orientation test](lean/mean/MeanTrial.lean)

### Obtain fair orientation bits

At each block boundary, collect all windows of length $k$ across all restricted histories. Keep repetitions. A **cell** consists of rows with identical ordered ranks, some orientations fixed, and each combination of the other $h$ orientations represented once. At most one of its $2^h$ rows passes. Partition the rows into cells, initially singletons. Write $C_t$ for the number of cells divided by the number of histories at size $t$, and $Q=2^k$. Our aim is to approach the count that would result if all $k$ orientations were free.

A birth at position $j$ sends a mark $(i,\sigma)$ to $(j-i,-\sigma)$ for $i<j$, and to $(i+1,\sigma)$ otherwise. It therefore carries each cell to a cell. Choose $u=\lfloor n/L^{55}\rfloor+1$, $d=20u$, $P=L^{165}$. Call a rank bad if its distance from any other marked rank or from $t$ is less than $d$. Write $b$ for the number of bad ranks in a row.

In a cell with a fixed mark at a non-bad rank $i$, pair the following triples of birth positions for $1\le x,y,z\le u$ and $p=u+x$.

$$
(i+p,p+y,y+z)\quad\longleftrightarrow\quad(i+p,y,p+1+z).
$$

All positions are legal because $i+d\le t$. The two trajectories of the chosen rank are $i\to p\to y\to z$ and $i\to p\to p+1\to z$, with three and two sign changes respectively. Every other marked rank ends the first birth beyond the reach of either remaining flip. Thus each pair of transported cells merges into one with an additional free bit. The second coordinate distinguishes the two kinds of triples, and either triple recovers $x,y,z$. This saves $u^3$ cells among $t(t+1)(t+2)\le n^3\le Pu^3$ continuations of the original cell.

If no fixed mark qualifies, then $b\ge k-h$, so the sum of $2^b$ over this cell is at least $Q$. This pays for the missed saving. Consequently after the first three births, the transported old rows need at most

$$
(1-1/P) C_t + \frac{1}{PQ} \mathbb E\sum_{\text{windows}}2^b
$$

cells per history. Here and below expectations on histories use the restricted experiment. Each remaining birth preserves the normalized count for transported rows. Every window avoiding the new cut pulls back through the birth, so at most $2k$ extra rows per birth must be added as singletons.

[Paired triples](lean/mean/MeanCoins.lean) · [Cells](lean/mean/MeanFair.lean) · [Mixing inequality](lean/mean/MeanCooling.lean)

### Bound the short gaps

Condition on the entire sequence of setup names. The order of the names at a block boundary is still uniform. A birth inserts a new name at a uniform rank and reverses the preceding names, a bijection from an old order and an insertion rank to the new order. A setup at a fixed name reverses the names preceding it, an involution. Actual windows can depend on that order, so we first bound them by lists of candidates that use only names.

Keep lists of candidate name sequences for windows and for paths starting at the exposed top, retaining duplicates. The empty top path is always included. At size one there are no other candidates.

- At a birth, prepend the new cut name to every old top path of length at most $\ell$. Add the resulting sequences of lengths $1$ through $k$ in both directions to the window lists, keeping all old windows. Only the forward sequences of length at most $\ell$ become new nonempty top paths.
- At a setup with pivot name $x$, retain old window candidates even when broken. Add both directions of every concatenation of a reversed top path with a window beginning at $x$. These cover the windows crossing $TB$ by splitting at that edge. For new nonempty top paths, take tails of old windows beginning at $x$, since the exposed end is now $A$ and the short paths from $A$ avoid $TB$.

We only need windows of lengths $1$ to $k$ and top paths of lengths $0$ to $\ell$. Just before setup, the $\ell$ fresh cuts give exactly one top candidate of each required length.

**Size of the lists.** Average over the setup names. Put $R_t=2(t/s)^9$. At size $t$ bound the expected number of candidates of each window length by $tR_t$ and of each top length by $R_t$. The seed satisfies these bounds since it grows by births alone. The next $\ell$ births keep the top bound and increase the window bound to $(t+2\ell)R_t$. Each window starts at just one name, so averaging over the pivot divides the bound on candidates starting there by at least $t-1$. There are at most $k$ possible prefix lengths and two directions. Thus the new bounds for windows and top paths are respectively

$$
\left(1+\frac{2k}{t-1}\right)(t+2\ell)R_t,\qquad
\frac{t+2\ell}{t-1}R_t.
$$

These are at most $(t+\ell)R_{t+\ell}$ and $R_{t+\ell}$. Indeed $1+2k/(t-1)\le(1+\ell/t)^8$ and $(t+2\ell)/(t+\ell)\le 1+\ell/t$, while $(t+2\ell)/(t-1)\le1+6\ell/t$. This proves the bounds by induction. In particular $R_t\le 2L^{36}$.

**Ranks of a candidate.** Conditional on the setup names, each candidate sequence of $k$ distinct legal names has ranks sampled uniformly without replacement from $1,\ldots,m$ with $m=t-1$. Other sequences cannot represent windows. Count a hit when a rank is at distance less than $2d$ from $m$ or an earlier rank. Non-hits are mutually separated by at least $2d$, so each hit can spoil at most one non-hit. If $H$ is the hit count, $b\le 2H$. Using $m$ for the bottom here only enlarges the bad set.

At each draw the conditional hit probability is at most $4kd/(m-k+1)\le8kd/m$. Iterating the conditional expectation for $16^H$ gives

$$
\mathbb E(2^{2b}-1)
\le (1+120kd/m)^k-1
\le 4096k^2d/m
$$

when $4096k^2d\le m$, as holds for large $n$. The last step uses $e^x-1\le2x$ for $0\le x\le1$. Each candidate supports at most two physical directions. Charge only the excess $2^b-1$ to the candidate lists and use $2t$ for the actual window count. With $a=L^3$, we get

$$
a \mathbb E \sum_{\text{windows}} 2^b
\le 2ta+ 4atL^{36} \frac{4096k^2d}{t-1}
\le 2ta+t,
$$

since $8a(4096k^2d)L^{36}\le s$ for large $n$.

[Gap estimate](lean/mean/MeanGaps.lean) · [Candidate growth](lean/mean/MeanFamilies.lean) · [Coverage](lean/mean/MeanCoverage.lean) · [Uniform ranks](lean/mean/MeanSpread.lean) · [Summation](lean/mean/MeanStats.lean)

### Pay for the setups

After the births, carry the cells through each of the $t+\ell$ possible setup lengths, applying the corresponding reversal and sign changes to the marks. This gives a partition for each length before we remove the windows broken at the pivot or coming from a forbidden setup. For each history exactly $k$ lengths are forbidden, including the full flip. Which lengths are forbidden can depend on the history.

Deleting a row splits its cell into at most $k$ pieces, classified by the first free bit where they differ from the removed row. This costs at most $k$ extra cells per deletion. Write $T=t+\ell$ and let $Y$ be the number of cells per history just before setup. Since $Y\le 2T$, the change in normalization from all lengths to permitted lengths costs at most $kY/(t-1)$. Forbidden lengths remove at most $2Tk$ rows per history. For each permitted length, at most $2k$ windows touch the pivot on each side of the change, so we delete at most $2k$ rows and add at most $2k$ singletons. As $T/(t-1)\le4$, the total increase per new history is at most

$$
\frac{kY+2Tk^2}{t-1}+2k^2+2k\le 350k^2.
$$

The births cost at most another $2k\ell$ cells. For fixed $r$ we have $Q\le 2 n^{1-1/(8r)}$, so $1000aPQk^2\le s$ for sufficiently large $n$. Combine the estimates for the first three births, the short gaps and the repairs to obtain

$$
aQP C_{t+\ell}\le a(P-1)Q C_t+2ta+2t.
$$

Charge a block ending at $y$ the integer $p_t(y)=1+\lfloor a2^\ell w_t(y)/t\rfloor$. The successful trial bound gives $\mathbb E w_t\le C_{t+\ell}+k$, since each cell contributes at most one passing row. Put $V_t=a(P-1)Q C_t/(2t)$. Dividing the preceding inequality by $2t$ gives

$$
\mathbb E p_t+V_{t+\ell}
\le 1+\frac{aQk}{2t}+\frac{aQP C_{t+\ell}}{2t}
\le a+3+V_t.
$$

Initially $C_s\le 2s$, so $V_s\le aPQ$. Summing over the blocks bounds the mean cumulative charge by $aj+e$ with $e=3j+aPQ$.

[Setup repairs](lean/mean/MeanSetup.lean) · [Potential inequality](lean/mean/MeanAmortize.lean) · [Block induction](lean/mean/MeanRun.lean)

### Count distinct stacks

Let $H$ count unrestricted histories, $K$ count restricted histories and $S=2^n n!$. At the seed the ratio of counts is $2^s s!/ (s-1)!=2^s s$. At each block the ratio increases by a factor $(t+\ell)/(t-1)\le ((t+\ell-1)/(t-1))^2$. Multiplying these bounds telescopes, so

$$
H/K\le 2^s s\left(\frac{n-1}{s-1}\right)^2\le 2^{s+5(L+1)}.
$$

Put $q=a/(a+1)$. Give each history of cumulative charge $p$ weight $q^p$. We claim that at any one endpoint the total unrestricted weight is at most $(H/S)q^{aj}$. At the seed every stack has weight one. In a block, the *average* number of histories per stack grows by a factor $t/2^\ell$, as counted above. The *maximum weight* per stack grows by a factor at most $\max_y w_t(y)q^{p_t(y)}$. For each $y$,

$$
\frac{w_t(y)}{t/2^\ell}q^{p_t(y)}
\le \frac{p_t(y)}a q^{p_t(y)}\le q^a.
$$

The last inequality follows by taking the ratio of successive values of $p q^p$ for integer $p\ge1$. The maximum occurs at $a$ and $a+1$. This proves the claim by induction.

Restricted histories are included with all their multiplicities. Indeed the seed births can be uniquely recovered from their output, and their continuations use only allowed unrestricted choices. By convexity and the bound on the mean charge, their total weight is at least $Kq^{aj+e}$. Dividing by the weight bound at a single endpoint gives at least

$$
S(K/H)q^e \ge S \cdot 2^{-s-5(L+1)-2e/a}
$$

distinct outputs, using $\log_2(1+1/a)\le 2/a$. The exponent loss is $O(n/L^3)=o(n/L^2)$, since $s=O(n/L^4)$, $j\le n$, and $aPQ\le s$. The concentration estimate therefore gives

$$
\mathbb E D\le 3s+j(\ell+1)+o(n/L)
=n+\left(\frac{1}{1-1/(8r)}+o(1)\right)\frac nL.
$$

First take the upper limit as $n$ tends to infinity for fixed $r$, then let $r$ tend to infinity. Together with the lower bound this proves the claimed coefficient one. Replacing $L$ by $\log_2 n$ does not change the limit.

Lean uses a truncated weight with cleared denominators and proves the convexity step by a supporting line. All parameter inequalities hold for each fixed $r$ beyond a finite threshold. The proof gives no useful small-size threshold.

[Weight per endpoint](lean/mean/MeanFibre.lean) · [Support bound](lean/mean/MeanRestrict.lean) · [Parameters](lean/mean/MeanPlan.lean) · [Final theorem](lean/mean/MeanSharp.lean)
