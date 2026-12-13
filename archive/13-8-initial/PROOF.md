# Complete Mathematical Proof of $f(n) \le \lfloor (13n + 15)/8 \rfloor$

This document gives the complete, self-contained mathematical proof that every permutation $\pi \in S_n$ ($n \ge 2$) can be sorted into $[0, 1, \dots, n-1]$ using at most

$$\left\lfloor \frac{13n + 15}{8} \right\rfloor = \frac{13}{8}n + \frac{15}{8} = 1.625\,n + O(1)$$

prefix reversals. Every non-combinatorial inequality, list-reversal identity, gap-peek exhaustiveness lemma, coarsening theorem, and global telescoping argument is formally machine-checked in [`proof/StandaloneRecordProof13_8.lean`](proof/StandaloneRecordProof13_8.lean), and every finite symbolic decision tree is independently audited from scratch by [`src/audit_13_8_certificate.py`](src/audit_13_8_certificate.py).

---

## 1. Maximal Cyclic Runs and Potential Function

Represent a stack of $n \ge 2$ pancakes as a permutation $\pi = (\pi_0, \pi_1, \dots, \pi_{n-1})$ of $\{0, 1, \dots, n-1\}$, where $\pi_0$ is the top of the stack. Two values $u, v \in \{0, \dots, n-1\}$ are **cyclically adjacent** (written $u \sim v$) if $(u - v) \bmod n \in \{1, n - 1\}$.

Decompose $\pi$ greedily left-to-right into **maximal cyclic runs** $R_0, R_1, \dots, R_{m-1}$, where each $R_i$ is a maximal contiguous slice with constant cyclic step $\pm 1 \pmod n$ (for $n \ge 3$, every maximal run of length $\ge 2$ has a unique step $+1$ or $-1$; for $n = 2$, every stack is a single cyclic run $m = 1$):

- A run of length $1$ is a **singleton** ($S$).
- A run of length $\ge 2$ is a **block** ($B$), with distinct **top (left)** endpoint $L(R_i)$ and **bottom (right)** endpoint $R(R_i)$.

Let $S(\pi)$ and $B(\pi)$ be the counts of singletons and blocks in $\pi$, so $m(\pi) = S(\pi) + B(\pi)$ and $S(\pi) + 2B(\pi) \le n$. Define the integer potential with weights $(A, B, C) = (13, 17, 8)$:

$$\Phi(\pi) = 13\,S(\pi) + 17\,B(\pi).$$

**Lemma 1 (Initial Envelope — `potential_envelope`).** For every permutation $\pi \in S_n$,
$$\Phi(\pi) \le 13n.$$
*Proof.* Since $17 \le 2 \cdot 13 = 26$, $\Phi(\pi) = 13S + 17B \le 13(S + 2B) \le 13n$. $\square$

**Lemma 2 (Extra Merges / Coarsening — `extra_merge_decreases_potential`, `coarsening_decreases_potential`).** Merging any two distinct maximal runs along a cyclic adjacency changes $(S, B)$ by one of:
- $S + S \to B$: $\Delta\Phi = 2A - B = 26 - 17 = 9$;
- $S + B \to B$: $\Delta\Phi = A = 13$;
- $B + B \to B$: $\Delta\Phi = B = 17$.

In all cases, every extra merge strictly decreases $\Phi$ by at least $9$ and decreases $m = S + B$ by $1$. Consequently, if a symbolic flip sequence executes $d$ cuts on tracked maximal runs and opaque gaps — never splitting an initial maximal run or a previously created symbolic merge — then the concrete final maximal-run decomposition is a coarsening of the symbolic final run decomposition, and any concrete empty-prefix cuts only reduce the flip count $d_{\text{act}} \le d$. Therefore, symbolic payment $8d + \Phi_{\text{sym}} \le \Phi_{\text{before}}$ unconditionally implies concrete payment $8 d_{\text{act}} + \Phi_{\text{act}} \le \Phi_{\text{before}}$ (`symbolic_to_concrete_pays`). $\square$

---

## 2. Gates–Papadimitriou Root Classification ($m \ge 2$)

Suppose $m(\pi) \ge 2$. Since maximal runs cannot be cyclically adjacent across their shared physical boundary, every outside cyclic neighbor of $R_0$'s endpoint(s) lies in some $R_j$ ($j \ge 1$) at an endpoint of $R_j$. Every stack with $m \ge 2$ falls into exactly one of the 9 classical Gates–Papadimitriou root cases:

| Root Case | Top Run $R_0$ | Target Neighbor Structure | Action | Flips $d$ | Min $\Delta\Phi$ | Slack $\Delta\Phi - 8d$ |
|---|---|---|---|---:|---:|---:|
| **Case 1** | Singleton $B$ | At least one neighbor is a singleton | 1 flip before singleton neighbor | 1 | $9$ (`SS`) | $+1$ |
| **Case 2** | Singleton $B$ | No singleton neighbor; a neighbor is $L$ of a block | 1 flip before that block | 1 | $13$ (`SB`) | $+5$ |
| **Case 4** | Block $B\sim C$ | Neighbor of top $B$ is a singleton | 1 flip before that singleton | 1 | $13$ (`SB`) | $+5$ |
| **Case 5** | Block $B\sim C$ | Neighbor of top $B$ is $L$ of a block | 1 flip before that block | 1 | $17$ (`BB`) | $+9$ |
| **Case 6** | Block $B\sim C$ | Top $B \sim R(\text{block})$, bottom $C \sim L(\text{block})$ | 2 flips: reverse $R_0$, flip before $C$'s target | 2 | $17$ (`BB`) | $+1$ |
| **Case 7** | Block $B\sim C$ | Top $B \sim R(\text{block})$, bottom $C \sim R(\text{block})$ | 2 flips: flip through $C$'s target, flip prefix before $R_0^R$ | 2 | $17$ (`BB`) | $+1$ |
| **Case 3** | Singleton $B$ | Both neighbors are $R$ of blocks $\sim A$ above $\sim C$: $B\,X\,\sim\!A\,Y\,\sim\!C\,Z$ | Handled in Sections 3–4 | — | — | $\ge 0$ |
| **Case 8** | Block $B\sim C$ | $B \sim R(\sim\!A)$, $C \sim D$ (singleton), $\sim\!A$ above $D$: $B\sim\!C\,X\,\sim\!A\,Y\,D\,Z$ | Handled in Sections 3–4 | — | — | $\ge 0$ |
| **Case 9** | Block $B\sim C$ | $B \sim R(\sim\!A)$, $C \sim D$ (singleton), $D$ above $\sim\!A$: $B\sim\!C\,X\,D\,Y\,\sim\!A\,Z$ | Handled in Sections 3–4 | — | — | $\ge 0$ |

Cases 1, 2, 4, 5, 6, and 7 pay immediately with strictly positive slack (`direct_root_cases_pay`).

---

## 3. Exact Exhaustive Partition of Root Cases 3, 8, and 9

In Cases 3, 8, and 9, the middle gap $Y$ (between $\sim\!A$ and $\sim\!C$ in Case 3, between $\sim\!A$ and $D$ in Case 8, or between $D$ and $\sim\!A$ in Case 9) is either empty or nonempty.

### 3.1 Empty $Y$ (3 root prestates)

When $Y$ is empty, the three canonical prestates are:
- Case 3: `((0,0), None, (1,2), (3,4), None)` with edges `(0,2), (0,4)`
- Case 8: `((0,1), None, (2,3), (4,4), None)` with edges `(0,3), (1,4)`
- Case 9: `((0,1), None, (2,2), (3,4), None)` with edges `(0,4), (1,2)`

Each of these 3 prestates is closed by a finite `observe` decision tree in `certificates/standalone_13_8_certificate.json` (`empty_Y`), with every branch reaching either a paying macro (slack $\ge 0$, contractions $\ge 1$), an `impossible_adjacent` state, or — in Case 3 when $X = Z = \emptyset$ and top of $\sim\!A$ bonds to top of $\sim\!C$ — the **unique** 3-run spanning cycle `terminal_3run_n5` (`((0,0), (1,2), (3,4))`, edges `(0,2), (0,4), (1,3)`), handled in Section 5.

### 3.2 Nonempty $Y$: Standard 4-Flip Probe

When $Y$ is nonempty, write $Y = R_Y \cdot Y'$ where $R_Y$ is the topmost maximal run of $Y$ and $Y'$ is the remaining gap. Applying the classical 4-flip move (`cuts = [3,2,5,3]` for Cases 3 & 9, `[6,5,5,3]` for Case 8) merges the 3 named runs into a single block $M_{\text{new}}$ of length $\ge 5$ ($\Delta\Phi_{\text{base}} = A + B = 30$) and produces the stack:

$$P = \bigl[R_Y,\; Y',\; M_{\text{new}},\; X^R,\; Z\bigr],$$

with free endpoints $(m_L, m_R)$ of $M_{\text{new}}$ equal to `(top(~C), top(~A))` in Case 3, `(D, top(~A))` in Case 8, and `(top(~A), D)` in Case 9.

Now classify $P$ (which is read-only — if $P$ is not handled directly, we discard the probe and execute a fresh decision-tree macro directly from the original prestate!):

1. **Accidental merge ($m(P) \le m(\pi) - 3$):** At least one extra merge occurred during the 4 flips, so $\Delta\Phi \ge 30 + 9 = 39 \ge 4 \cdot 8 + 7$ (`case_389_accidental_merge_pays`). Execute the 4 flips directly!
2. **No accidental merge ($m(P) = m(\pi) - 2 \ge 2$):** Classify $P$ into its Gates–Papadimitriou root case $s \in \{1, \dots, 9\}$:
   - **$s \in \{2, 4\}$**: Append the 1-flip `SB` move on $P$ (5 flips total, $\Delta\Phi \ge 30 + 13 = 43 \ge 5 \cdot 8 + 3$, `case_389_plus_case24_pays`).
   - **$s = 5$**: Append the 1-flip `BB` move on $P$ (5 flips total, $\Delta\Phi \ge 30 + 17 = 47 \ge 5 \cdot 8 + 7$, `case_389_plus_case5_pays`).
   - **$s \in \{1, 3, 6, 7, 8, 9\}$**: Tracking the target neighbor(s) of $R_Y$'s endpoint(s) in $P$ lifts back unambiguously to the prestate (accounting for the reversal of $X^R$ and the region ordering $[Y', M_{\text{new}}, X^R, Z]$). Enumerating all placements yields:
     - **Section `{3,8,9} × {1}`**: $3 \times 3 = \mathbf{9}$ physically realizable prestates (since $M_{\text{new}}$ is a block, $R_Y$'s singleton neighbor must lie in $X, Y',$ or $Z$).
     - **Section `{3,8,9} × {6,7}`**: $120$ syntactic combinations minus **18 physically impossible** configurations (`7` with adjacent edge $D \sim I$ in `9-{6,7}:H=mR`, `9` with proper 2-run subcycle `{R_Y, B_other}` disjoint from $M_{\text{new}}$ in `{3,8,9}-6:sameBlk`, and `2` spanning cycles forcing $Y' = \emptyset$ and adjacent edge $J \sim m_L$ in `{3,8}-6:H=mR,K=mL`) = **102** physically realizable prestates.
     - **Section `{3,8,9} × {3,8,9}`**: $72$ syntactic combinations minus **6 physically impossible** configurations (`9-{3,8,9}:H=mR`, adjacent edge $D \sim I$) = **66** physically realizable prestates.

Together with the **3** empty-$Y$ prestates, there are **exactly 180 physically realizable root prestates** (and **24** excluded impossible configurations). Every single one of the 180 prestates has a complete, finite, paying decision tree in `certificates/standalone_13_8_certificate.json`, verified by `src/audit_13_8_certificate.py`.

---

## 4. Lossless Zero-Flip Observation Primitives

Every internal node of a certificate decision tree is one of two zero-flip, lossless case splits:

1. **`observe(ep)`**: Given a free endpoint `ep` of a tracked run, its unknown cyclic target neighbor must be either:
   - another free tracked endpoint (excluding `ep` itself, existing edges since $n \ge 3$, and any edge forming a proper subcycle — if it closes a spanning simple cycle covering all tracked runs, then every gap must be empty), OR
   - an endpoint of an untracked maximal run inside one of the gaps `None` (which splits that gap into `(None, shape, None)` with `shape` in `{singleton, forward-block, reverse-block}`).
2. **`gap_peek(gap_index, side)`** (`side ∈ {"top", "bot"}`): Formally proved exhaustive in Lean (`gap_peek_top_exhaustive`, `gap_peek_bot_exhaustive`). Any finite list of maximal runs in a gap is either `empty` (eliminating `None`), or begins/ends with a maximal run that is either a `singleton` or a `block` followed/preceded by the remaining gap.

Every branch terminates at one of:
- `leaf`: an explicit list of $d \ge 1$ symbolic prefix cuts preserving all opaque gaps, performing $\ge 1$ tracked run contractions, and satisfying $13\Delta S + 17\Delta B - 8d \ge 0$;
- `impossible_adjacent`: two consecutive non-gap tracked tokens share a declared cyclic target edge (impossible for distinct maximal runs);
- `terminal_3run_n5`: the unique 3-run Case-3 empty-$Y$ spanning cycle.

---

## 5. Terminalization and Global Telescoping Theorem

Starting from any permutation $\pi_0 \in S_n$ ($n \ge 2$), repeatedly apply paying episodes. Since every episode strictly decreases the finite maximal-run count $m(\pi) \ge 1$, the loop terminates in finitely many episodes at either:

1. **1-run spanning stack ($m = 1$, $\Phi_{\text{end}} = 17$):**
   - If forward-oriented ($xs \cdot ys$): `forward_rotation_three_flips` sorts it in $\le 3$ flips.
   - If reverse-oriented ($a^R \cdot b^R$): `reverse_split_rotation_four_flips` sorts it in $\le 4$ flips.
   - Hence $8 \cdot \text{termFlips} + 17 \le 17 + 32 = \Phi_{\text{end}} + 4 \cdot 8$ (`terminal_one_run_bound`).

2. **Unique 3-run Case-3 empty-$Y$ spanning cycle ($m = 3$, $\Phi_{\text{end}} = 13 + 2 \cdot 17 = 47$):**
   The stack has the form $[b] \cdot U \cdot V$ with cyclic bonds $b \sim R(U)$, $b \sim R(V)$, and $L(U) \sim L(V)$, for arbitrary block lengths $|U|, |V| \ge 2$. There are exactly two cyclic orientations:
   - **Forward ($[b] \cdot u \cdot v^R$):** 4 flips (`1+|u|`, `n`, `|v|`, `|v|+1`) produce the forward spanning run $[b] \cdot v \cdot u$ (`case3_emptyY_3run_fwd_four_flips`), which canonicalizes in $\le 3$ flips $\implies \le 7$ flips total.
   - **Reverse ($[b] \cdot u^R \cdot v$):** 3 flips (`1+|u|`, `|u|`, `1+|u|`) produce the forward spanning run $[b] \cdot u \cdot v$ (`case3_emptyY_3run_rev_three_flips`), which canonicalizes in $\le 3$ flips $\implies \le 6$ flips total.
   - Hence $8 \cdot \text{termFlips} + 17 \le 8 \cdot 7 + 17 = 73 \le 79 = 47 + 32 = \Phi_{\text{end}} + 4 \cdot 8$ (`terminal_3run_case3_bound`).

**Theorem (Master Global Bound — `global_13_8_bound`).** For every $n \ge 2$ and every permutation $\pi \in S_n$, telescoping $8 \cdot \text{chainFlips} + \Phi_{\text{end}} \le \Phi(\pi_0) \le 13n$ with $8 \cdot \text{termFlips} + 17 \le \Phi_{\text{end}} + 32$ gives:
$$8 \cdot (\text{chainFlips} + \text{termFlips}) + 17 \le 13n + 32 \implies \text{totalFlips} \le \left\lfloor \frac{13n + 15}{8} \right\rfloor. \qquad \blacksquare$$
