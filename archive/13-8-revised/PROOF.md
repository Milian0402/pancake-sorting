# Complete Mathematical Proof of $f(n) \le \lfloor (13n + 6)/8 \rfloor$

This document gives the complete, self-contained mathematical proof that every permutation $\pi \in S_n$ ($n \ge 2$) can be sorted into $[0, 1, \dots, n-1]$ using at most

$$\left\lfloor \frac{13n + 6}{8} \right\rfloor \le \frac{13}{8}n + \frac{3}{4} = 1.625\,n + 0.75$$

prefix reversals.

**Verification split.** The arithmetic inequalities, opening-slack bounds, coarsening soundness, `gap_peek` list exhaustiveness, arbitrary-length prefix-flip identities, episode telescoping, and master global bound (`global_13_8_tight_bound`, conditional on a valid opening, paying episode chain, and smart finish) are formally machine-checked in Lean 4 ([`proof/StandaloneRecordProof13_8.lean`](proof/StandaloneRecordProof13_8.lean)). The finite reduction from concrete permutations to the 180 realizable root prestates, the faithfulness of symbolic cut replay, all 3,446 certificate leaves, and all 494 smart-finish piece words are established below and audited unconditionally (including under `python3 -O`) by [`src/audit_13_8_certificate.py`](src/audit_13_8_certificate.py).

---

## 1. Maximal Cyclic Runs and Potential Function

Represent a stack of $n \ge 2$ pancakes as a permutation $\pi = (\pi_0, \pi_1, \dots, \pi_{n-1})$ of $\{0, 1, \dots, n-1\}$, where $\pi_0$ is the top of the stack. Two values $u, v \in \{0, \dots, n-1\}$ are **cyclically adjacent** (written $u \sim v$) if $(u - v) \bmod n \in \{1, n - 1\}$.

At the start of **every** episode, decompose $\pi$ into its true **maximal cyclic runs** $R_0, R_1, \dots, R_{m-1}$, where each $R_i$ is a maximal contiguous slice with constant cyclic step $\pm 1 \pmod n$:
- For $n = 2$, both permutations $[0, 1]$ and $[1, 0]$ form a single cyclic run ($m = 1$).
- For $n \ge 3$, since all elements of $\pi$ are distinct, no contiguous triple can step $+1$ then $-1$ (or $-1$ then $+1$) modulo $n$; consequently, the maximal-run decomposition is unique and no two physically adjacent maximal runs can share a cyclic adjacency across their shared boundary.
- A run of length $1$ is a **singleton** ($S$); a run of length $\ge 2$ is a **block** ($B$) with distinct **top (left)** endpoint $L(R_i)$ and **bottom (right)** endpoint $R(R_i)$.

Let $S(\pi)$ and $B(\pi)$ be the counts of singletons and blocks in $\pi$, so $m(\pi) = S(\pi) + B(\pi)$ and $S(\pi) + 2B(\pi) \le n$. Define the integer potential with weights $(A, B, C) = (13, 17, 8)$:

$$\Phi(\pi) = 13\,S(\pi) + 17\,B(\pi).$$

**Lemma 1 (Initial Envelope — `potential_envelope`).** For every permutation $\pi \in S_n$,
$$\Phi(\pi) \le 13n.$$
*Proof.* Since $17 \le 2 \cdot 13 = 26$, $\Phi(\pi) = 13S + 17B \le 13(S + 2B) \le 13n$. $\square$

**Lemma 2 (No Zig-Zag Merges & Coarsening Soundness — `extra_merge_decreases_potential`, `coarsening_decreases_potential`, `symbolic_to_concrete_pays`).**
Let $n \ge 3$. Whenever two distinct maximal runs $U$ and $V$ become physically adjacent with $R(U) \sim L(V)$, say $L(V) = R(U) + s \pmod n$ ($s \in \{+1, -1\}$), then:
- If $|U| \ge 2$, the element preceding $R(U)$ in $U$ cannot be $L(V)$ (disjoint runs), so it must be $R(U) - s$; thus $U$ has step $+s$.
- If $|V| \ge 2$, the element following $L(V)$ in $V$ cannot be $R(U)$ (disjoint runs), so it must be $L(V) + s$; thus $V$ also has step $+s$.

Hence $U \cdot V$ is always a single valid cyclic run of constant step $+s$, and merging any two distinct runs changes $(S, B)$ by one of:
- $S + S \to B$: $\Delta\Phi = 2A - B = 26 - 17 = 9$;
- $S + B \to B$: $\Delta\Phi = A = 13$;
- $B + B \to B$: $\Delta\Phi = B = 17$.

Every extra merge strictly decreases $\Phi$ by at least $9$ and decreases $m = S + B$ by $1$. During a symbolic leaf execution of $d$ prefix cuts on tracked runs and opaque gaps:
1. Every cut falls strictly between atomic symbolic objects, so no initial maximal run and no previously created declared symbolic merge is ever split.
2. Any temporary undeclared adjacency created mid-sequence and later broken simply reverts to not being counted, while any undeclared adjacency surviving at the end only merges additional runs (coarsening the symbolic final partition into the true maximal-run partition of $\pi_{\text{after}}$).
3. Any trivial physical cut ($k \le 1$) or adjacent cancelling pair ($k, k$) can be dropped without changing $\pi_{\text{after}}$, giving $d_{\text{act}} \le d$.

Therefore symbolic payment $8d + \Phi_{\text{sym}} \le \Phi_{\text{before}}$ and symbolic descent $m_{\text{sym}} < m_{\text{before}}$ unconditionally imply concrete payment $8 d_{\text{act}} + \Phi(\pi_{\text{after}}) \le \Phi(\pi_{\text{before}})$ and concrete descent $m(\pi_{\text{after}}) < m(\pi_{\text{before}})$ for arbitrary block lengths $\ge 2$ and arbitrary (possibly empty) gaps. $\square$

---

## 2. Gates–Papadimitriou Root Classification ($m \ge 2$)

Suppose $m(\pi) \ge 2$ (which forces $n \ge 4$). Every interior element of a block already has both cyclic neighbors inside that block, so every outside cyclic neighbor of $R_0$'s endpoint(s) must be an endpoint of some $R_j$ ($j \ge 1$). Every stack with $m \ge 2$ falls into exactly one of the 9 Gates–Papadimitriou root cases:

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

Cases 1, 2, 4, 5, 6, and 7 pay immediately with strictly positive slack (`direct_root_cases_pay`), and in Cases 6 and 7 any accidental merge formed during Flip 1 lies strictly inside or strictly outside the Flip 2 prefix and therefore survives intact.

---

## 3. Exact Exhaustive Partition of Root Cases 3, 8, and 9

In Cases 3, 8, and 9, the middle gap $Y$ is either empty or nonempty.

### 3.1 Empty $Y$ (3 root prestates)

When $Y$ is empty, the three canonical prestates are:
- Case 3: `((0,0), None, (1,2), (3,4), None)` with edges `(0,2), (0,4)`
- Case 8: `((0,1), None, (2,3), (4,4), None)` with edges `(0,3), (1,4)`
- Case 9: `((0,1), None, (2,2), (3,4), None)` with edges `(0,4), (1,2)`

Each prestate is closed by a finite `observe` decision tree in `certificates/standalone_13_8_certificate.json` (`empty_Y`), terminating at either a paying leaf (slack $\ge 0$, contractions $\ge 1$), an `impossible_adjacent` state, or — in Case 3 when $X = Z = \emptyset$ and $L(\sim\!A) \sim L(\sim\!C)$ — the unique 3-run spanning cycle `terminal_3run_n5` (`((0,0), (1,2), (3,4))`, edges `(0,2), (0,4), (1,3)`), handled in Section 5.

### 3.2 Nonempty $Y$: Read-Only 4-Flip Probe

When $Y$ is nonempty, write $Y = R_Y \cdot Y'$ where $R_Y$ is the topmost maximal run of $Y$ and $Y'$ is the remaining gap. Applying the classical 4-flip move (`cuts = [3,2,5,3]` for Cases 3 & 9, `[6,5,5,3]` for Case 8) merges the 3 named runs into a single block $M_{\text{new}}$ of length $\ge 5$ ($\Delta\Phi_{\text{base}} = A + B = 30$) and produces:

$$P = \bigl[R_Y,\; Y',\; M_{\text{new}},\; X^R,\; Z\bigr],$$

preserving the orientation of $R_Y$, $Y'$, and $Z$, reversing $X$ to $X^R$, and giving $M_{\text{new}}$ free endpoints $(m_L, m_R)$ equal to `(top(~C), top(~A))` in Case 3, `(D, top(~A))` in Case 8, and `(top(~A), D)` in Case 9.

Classify $P$ (read-only — if $P$ is not discharged immediately, the 4 simulated flips are discarded and a paying certificate sequence is executed directly from the original stack $\pi$):

1. **Accidental merge ($m(P) \le m(\pi) - 3$):** At least one extra merge occurred, so $\Delta\Phi \ge 30 + 9 = 39 \ge 4 \cdot 8 + 7$ (`case_389_accidental_merge_pays`). Execute the 4 flips directly.
2. **No accidental merge ($m(P) = m(\pi) - 2 \ge 2$):** Classify $P$ into its Gates–Papadimitriou root case $s \in \{1, \dots, 9\}$:
   - **$s \in \{2, 4\}$**: Append the 1-flip `SB` move on $P$ (5 flips total, $\Delta\Phi \ge 30 + 13 = 43 \ge 5 \cdot 8 + 3$, `case_389_plus_case24_pays`).
   - **$s = 5$**: Append the 1-flip `BB` move on $P$ (5 flips total, $\Delta\Phi \ge 30 + 17 = 47 \ge 5 \cdot 8 + 7$, `case_389_plus_case5_pays`).
   - **$s \in \{1, 3, 6, 7, 8, 9\}$**: Lifting the target neighbor(s) of $R_Y$'s endpoint(s) from $P$ back to $\pi$ (accounting for the reversal of $X^R$ and the region ordering $[Y', M_{\text{new}}, X^R, Z]$) yields:
     - **Section `{3,8,9} × {1}`**: $3 \times 3 = \mathbf{9}$ physically realizable prestates (since $M_{\text{new}}$ is a block, $R_Y$'s singleton neighbor must lie in $X, Y',$ or $Z$).
     - **Section `{3,8,9} × {6,7}`**: $120$ syntactic combinations minus **18 physically impossible** configurations (`7` adjacent-edge $D \sim I$ in `9-{6,7}:H=mR`, `9` proper 2-run subcycle `{R_Y, B_other}` disjoint from $M_{\text{new}}$ in `{3,8,9}-6:sameBlk`, and `2` spanning cycles forcing $Y' = \emptyset$ and adjacent edge $J \sim m_L$ in `{3,8}-6:H=mR,K=mL`) = **102** physically realizable prestates.
     - **Section `{3,8,9} × {3,8,9}`**: $72$ syntactic combinations minus **6 physically impossible** configurations (`9-{3,8,9}:H=mR`, adjacent edge $D \sim I$) = **66** physically realizable prestates.

Together with the **3** empty-$Y$ prestates, there are **exactly 180 physically realizable root prestates** (and **24** excluded impossible configurations). Every single one of the 180 prestates has a complete, finite, paying decision tree in `certificates/standalone_13_8_certificate.json`, verified unconditionally by `src/audit_13_8_certificate.py`.

---

## 4. Lossless Zero-Flip Observation Primitives

Every internal node of a certificate decision tree is one of two zero-flip, lossless case splits:

1. **`observe(ep)`**: Given a free endpoint `ep` of a tracked run, any unknown cyclic target neighbor of `ep` must be either:
   - another free tracked endpoint (excluding `ep` itself, existing edges since $n \ge 3$, and any edge forming a proper subcycle — if it closes a spanning simple cycle covering all tracked runs, every gap must be empty), OR
   - an endpoint of an untracked maximal run inside one of the gaps `None` (splitting that gap into `(None, shape, None)` with `shape ∈ {singleton, forward-block, reverse-block}`).

   Because `observe(ep)` covers all possible outcomes for *whichever* free neighbor is revealed, the decision tree is sound independently of how a concrete sorter breaks ties at a singleton of capacity 2 (a deterministic sorter that prefers predecessor `v - 1` before successor `v + 1` simply never enters some symmetric branches).
2. **`gap_peek(gap_index, side)`** (`side ∈ {"top", "bot"}`): Formally proved exhaustive in Lean (`gap_peek_top_exhaustive`, `gap_peek_bot_exhaustive`). Any finite list of maximal runs in a gap is either `empty` (eliminating `None`), or begins/ends with a maximal run that is either a `singleton` or a `block` followed/preceded by the remaining gap.

Every branch terminates at one of:
- `leaf`: a realizable state (`not has_adjacent_edge`) with an explicit list of $d \ge 1$ symbolic prefix cuts (zero gap-only cuts), preserving all opaque gaps, performing $\ge 1$ tracked run contractions, and satisfying $13\Delta S + 17\Delta B - 8d \ge 0$;
- `impossible_adjacent`: two consecutive non-gap tracked tokens share a declared cyclic target edge (impossible for distinct maximal runs);
- `terminal_3run_n5`: the unique 3-run Case-3 empty-$Y$ spanning cycle.

---

## 5. Opening-Slack Invariant, Smart Finish, and Global Bound $\lfloor (13n + 6)/8 \rfloor$

### 5.1 Three Units of Opening Slack ($8T + \Phi_{\text{finish}} \le 13n - 3$)

Call the last episode reaching a single cyclic run (together with canonicalization to $[0, \dots, n-1]$), or the unique 3-run Case-3 empty-$Y$ termination, the **finish**. Suppose the input $\pi_0 \in S_n$ has $m(\pi_0) \ge 2$ maximal runs (for $m(\pi_0) = 1$, at most $4 \le \lfloor (13n + 6)/8 \rfloor$ flips suffice for all $n \ge 2$, `single_run_tight_bound`):

- **If $B(\pi_0) \ge 1$:** $\Phi(\pi_0) = 13S + 17B \le 13(n - 2) + 17 = 13n - 9 \le 13n - 3$ (`potential_envelope_with_block`), giving the claim immediately with $T = 0$.
- **If $B(\pi_0) = 0$ ($S = n$, which forces $n \ge 5$):**
  1. *Move 1 (Case 1, 1 flip):* Joins two singletons into a single length-2 block (a prefix reversal changes only one physical boundary, so no accidental merge occurs), releasing $26 - 17 - 8 = 1$ unit of slack.
  2. *Move 2 (Case 1, 1 flip):* The new top run is a singleton; its two cyclic neighbors are distance $2 \pmod n$ apart and therefore cannot both lie in the single length-2 block ($n \ge 5$). Hence at least one neighbor is a singleton, giving another Case 1 join (`+1` slack) and a second length-2 block.
  3. *Move 3 (Case 1, 2, 4, or 5, 1 flip):* The new top element was immediately above Move 2's target before Move 2, in a distinct maximal run, so it is not cyclically adjacent to the bottom of Move 2's new block. If the top is a singleton, it cannot target both block bottoms (Case 3 impossible $\implies$ Case 1 or 2, slack $\ge +1$). If the top is a block, it is Move 1's block and cannot target the bottom of the only other block (Cases 6–9 impossible $\implies$ Case 4 or 5, slack $\ge +5$).

  Since Move 3 cannot be Case 3, none of Moves 1–3 triggers the 3-run Case-3 termination, and $n - 3 \ge 2$ runs remain after Move 3. Combining the three opening slacks gives $8 \cdot 3 + \Phi_3 + 3 \le 13n$ (`opening_three_moves_slack`), and all subsequent ordinary episodes have nonnegative slack, yielding $8T + \Phi_{\text{finish}} \le 13n - 3$.

### 5.2 Smart Finish ($8F \le \Phi_{\text{finish}} + 9$)

Let $F$ be the total flips from the start of the finish to $[0, \dots, n-1]$ and $\Phi = \Phi_{\text{finish}}$:
- **Unique 3-run Case-3 empty-$Y$ spanning cycle:** $\Phi = 47$ and $F \le 7$ (`case3_emptyY_3run_fwd_four_flips`, `case3_emptyY_3run_rev_three_flips`) $\implies 8F \le 56 = \Phi + 9$.
- **Direct move from $m = 2$ runs:** Both runs must be blocks ($\Phi = 34$), Case 5 takes 1 flip + $\le 4$ rotation flips $\implies F \le 5 \implies 8F \le 40 \le \Phi + 9$.
- **Direct move (Cases 1, 2, 4, 5, 6, 7) from $m \ge 3$ runs:** $\Phi \ge 39$, $F \le 2 + 4 = 6 \implies 8F \le 48 = \Phi + 9$.
- **4-flip probe with accidental merge:** 3 named runs ($\Phi = 47$) plus nonempty $Y$ ($\ge 13$) give $\Phi \ge 60$, $F \le 4 + 4 = 8 \implies 8F \le 64 \le \Phi + 9$.
- **4-flip probe + 5th flip reaching 1 run:** After 4 flips, 2 runs remain (both blocks), so $R_Y$ was a block ($\Phi = 64$), $F \le 5 + 4 = 9 \implies 8F \le 72 \le \Phi + 9$ (`finish_cases_pay`).
- **Ordinary certificate leaf with symbolic slack $\ge 6$ or $\ge 1$ extra concrete merge ($\ge +9$ slack):** Followed by $\le 4$ rotation flips, $8F \le \Phi - 17 - 6 + 32 = \Phi + 9$ (`finish_leaf_slack_at_least_six`).
- **Remaining low-slack ($\sigma < 6$) single-final-run certificate leaves without extra merges:** All opaque gaps must be empty and the resulting single final chain fixes the cyclic order up to orientation and placement of the $0/(n-1)$ break (discarding any leaf whose wraparound edge creates a physically adjacent boundary). Across all 3,446 leaves, exactly **26** leaf occurrences qualify, yielding **494** unique signed piece-sorting patterns (splitting any block crossing the $0/(n-1)$ break into two signed intervals, keeping true singletons unsigned). For every one of these 494 patterns, [`certificates/finish_13_8_certificate.json`](certificates/finish_13_8_certificate.json) provides a verified piece-flip word lifting to arbitrary positive run lengths and sorting directly to $[0, \dots, n-1]$ with $8F \le \Phi + 9$ (audited unconditionally by `src/audit_13_8_certificate.py`).

**Theorem (Master Tight Bound — `global_13_8_tight_bound`).** For every $n \ge 2$ and every permutation $\pi \in S_n$, combining $8T + \Phi_{\text{finish}} \le 13n - 3$ with $8F \le \Phi_{\text{finish}} + 9$ yields:
$$8(T + F) \le 13n + 6 \implies \text{totalFlips} \le \left\lfloor \frac{13n + 6}{8} \right\rfloor. \qquad \blacksquare$$

---

## 6. Exact Optimality of `13/8` for the Current Move Set and Two-Weight Potential

Suppose one keeps the same move set and per-episode self-payment rule, charging $1$ per flip and assigning arbitrary real weights $a$ per singleton and $b$ per block ($\Phi = aS + bB$). Two concrete stacks already force $a \ge 13/8$:

| Concrete Stack (top first) | First Episode Flips | $(S, B)$ before $\to$ after | Required Inequality |
|---|---|---|---:|
| `[2, 3, 9, 11, 10, 0, 1, 7, 5, 6, 12, 8, 13, 14, 4]` | `[5, 2, 7, 2, 15, 11, 7]` (7 flips) | $(5, 5) \to (2, 4)$ | $3a + b \ge 7$ |
| `[9, 10, 4, 11, 2, 5, 6, 1, 3, 7, 8, 0, 12]` | `[7, 11, 4, 8, 2, 6]` (6 flips) | $(5, 4) \to (0, 5)$ | $5a - b \ge 6$ |

Adding the two inequalities yields **$8a \ge 13$**, so $a \ge 13/8$ with equality at $(a, b) = (13/8, 17/8)$. Thus `13/8` is the exact optimum of this two-weight per-episode potential calculus; beating `13/8` further requires stronger moves, richer potential features (beyond $(S, B)$), or multi-episode amortization.
