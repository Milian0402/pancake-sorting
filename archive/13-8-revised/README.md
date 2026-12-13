> **Historical snapshot.** This is an early version of the argument. Its proof status and commands refer to that version. See the [complete 13/8 proof](../../docs/13-8.md) and [current theorem](../../PROOF.md).

# Pancake Sorting in $\lfloor (13n + 6)/8 \rfloor$ Flips

A **standalone, computer-assisted proof and executable algorithm** establishing a general upper bound for prefix-only pancake sorting:

$$f(n) \le \left\lfloor \frac{13n + 6}{8} \right\rfloor \le \frac{13}{8}n + \frac{3}{4} = 1.625\,n + 0.75 \qquad \text{for all } n \ge 2.$$

This strictly improves the 2008/2009 published upper bound of $\frac{18}{11}n + O(1) \approx 1.63636\,n$ by Chitturi et al. — which succeeded William H. (Bill) Gates and Christos H. Papadimitriou's 1979 bound of $\frac{5}{3}n + \frac{5}{3}$ — by $\frac{1}{88}n \approx 0.01136\,n$ flips per pancake.

---

## Historical Context

In prefix-only (unburnt) pancake sorting, a move reverses a prefix of length $k$ ($2 \le k \le n$) of a permutation $\pi \in S_n$. Let $f(n)$ denote the maximum, over all $\pi \in S_n$, of the minimum number of prefix reversals needed to sort $\pi$.

| Year | Authors | Upper Bound on $f(n)$ | Leading Coefficient | Improvement over Previous |
|---|---|---|---:|---:|
| 1979 | W. H. Gates & C. H. Papadimitriou (*Discrete Math.* **27**, 47–57) | $\frac{5}{3}n + \frac{5}{3}$ | `1.66667` | — |
| 2008 / 2009 | B. Chitturi, W. Fahle, Z. Meng, L. Morales, C. O. Shields, I. H. Sudborough & W. Voit (*Theor. Comput. Sci.* **410**, 3372–3380, [DOI: 10.1016/j.tcs.2008.04.045](https://doi.org/10.1016/j.tcs.2008.04.045)) | $\frac{18}{11}n + O(1)$ | `1.63636` | `1/33 ≈ 0.03030` |
| **This repository** | **Standalone finite decision-tree proof & executable sorter** | **$\left\lfloor \frac{13n + 6}{8} \right\rfloor$** | **`1.62500`** | **`1/88 ≈ 0.01136`** |

---

## Proof Architecture at a Glance

Unlike earlier case-tree attempts, this proof is **completely self-contained**:

- **Zero dependence on Chitturi et al.'s 2008/2009 case archive** — built directly from the 9 Gates–Papadimitriou root cases on maximal cyclic runs.
- **Zero long-block normalization** — works natively on maximal cyclic runs of arbitrary length $\ge 2$, recomputing the true maximal cyclic runs at the start of every episode.
- **Zero exceptional deficits, zero infinite star/comb inductions, zero persistent modes** — every single episode pays its own cost directly with non-negative slack.
- **Simple integer potential**:
  $$\Phi(\pi) = 13\,S(\pi) + 17\,B(\pi),$$
  where $S(\pi)$ is the number of maximal cyclic singletons (length $1$) and $B(\pi)$ is the number of maximal cyclic blocks (length $\ge 2$). Since $S + 2B \le n$ and $17 \le 2 \cdot 13$, every permutation starts with $\Phi(\pi) \le 13n$.
- **Two lossless zero-flip observation primitives**:
  1. `observe(ep)` — reveal a cyclic target neighbor of a free tracked endpoint `ep` (exhaustive over all reconnections + fresh runs in every gap, excluding only proper subcycles).
  2. `gap_peek(gap_index, side)` — inspect the top or bottom boundary of an opaque maximal-run gap (exhaustive 3-way split into `empty`, `block`, or `singleton`).
- **Universal episode payment**: Every non-terminal episode applies $d \ge 1$ prefix reversals, strictly reduces the maximal-run count, and satisfies
  $$8 d + \Phi(\pi_{\text{after}}) \le \Phi(\pi_{\text{before}}).$$
- **Opening-slack invariant + exact smart finish**:
  - Every multi-run stack reaches the start of its finishing episode with at least 3 units of opening slack ($8T + \Phi_{\text{finish}} \le 13n - 3$: any initial block saves 9 units immediately, and an all-singleton stack of size $n \ge 5$ begins with 3 direct non-finishing joins saving $\ge 1$ each).
  - Every finish satisfies $8F \le \Phi_{\text{finish}} + 9$: all direct, accidental, fifth-flip, 3-run Case-3, and high-slack ($\sigma \ge 6$) endings hold analytically; the remaining **26** realizable low-slack single-run leaf configurations yield **494** exact signed piece-sorting patterns in [`certificates/finish_13_8_certificate.json`](certificates/finish_13_8_certificate.json) (31.5 KB).
  - Combining $8T + \Phi_{\text{finish}} \le 13n - 3$ with $8F \le \Phi_{\text{finish}} + 9$ yields $f(n) \le \lfloor (13n + 6)/8 \rfloor$ for all $n \ge 2$.
- **Exact optimality of `13/8` for this move set and two-weight potential**: Two concrete tight configurations enforce $3a + b \ge 7$ and $5a - b \ge 6$, forcing $8a \ge 13$ (see [PROOF.md §6](PROOF.md#6-exact-optimality-of-138-for-the-current-move-set-and-two-weight-potential)).

See [PROOF.md](PROOF.md) for the complete mathematical exposition.

---

## Verification & Exact Trust Boundary

Every component of the proof can be verified from scratch using only **Python 3.11+ (stdlib)** and **Lean 4** (pinned in [`lean-toolchain`](lean-toolchain)):

```bash
# Quick verification (unconditional symbolic audit of all 180 prestates / 3,446 leaves + stdlib unittest suite)
make verify

# Formal Lean 4 verification (all 27 theorems + kernel `#print axioms` check)
make verify-lean

# Full end-to-end verification (Lean 4 + symbolic audit under both normal & `-O` Python + 51,787+ concrete sorts)
make verify-full
```

### What Each Verification Layer Proves (and Does Not Yet Prove)

1. **Lean 4 Formal Core ([`proof/StandaloneRecordProof13_8.lean`](proof/StandaloneRecordProof13_8.lean))**
   - Machine-checked under `leanprover/lean4:v4.30.0-rc2` with **0 errors**, **0 warnings**, **0 `sorry`**, and kernel-checked (`#print axioms`) **0 custom axioms**.
   - **Proves:** initial potential envelope (`potential_envelope`, `potential_envelope_with_block`), strict improvement over `18/11` (`13 * 11 + 1 = 18 * 8`), coarsening soundness (`coarsening_decreases_potential`, `symbolic_to_concrete_pays`), all direct root/surplus/accidental/opening/finish inequalities, `gap_peek` list exhaustiveness, arbitrary-length prefix-flip identities, episode telescoping, and `global_13_8_tight_bound` (`≤ (13 * n + 6) / 8`) **conditional on** a valid opening, paying episode chain, and smart finish.
   - **Trust boundary:** Lean does **not** yet formalize the permutation-level root classifier, the 4-flip probe reduction to the 180 root prestates, or the symbolic-to-concrete cut interpreter over `Equiv.Perm (Fin n)`. Those steps are proved mathematically in [PROOF.md](PROOF.md) and checked independently by layers 2 and 3 below.

2. **Unconditional Zero-Trust Symbolic Certificate Auditor ([`src/audit_13_8_certificate.py`](src/audit_13_8_certificate.py))**
   - Imports **only Python's standard library**; calls no searcher binary; uses **zero `assert` statements** (every check raises `VerificationError` unconditionally, so it remains fully active even under `python3 -O`).
   - Re-derives from first principles all **180 physically realizable** root prestates of Sections 3, 8, and 9 (`3` empty-$Y$, `102` `{3,8,9}×{6,7}`, `66` `{3,8,9}×{3,8,9}`, `9` `{3,8,9}×{1}`) and verifies all **24 excluded** configurations are physically impossible (`13` adjacent-edge, `9` proper subcycle, `2` spanning-cycle adjacent-edge).
   - Independently replays all **3,446 realizable leaves** (verifying `not has_adjacent_edge`, disjoint endpoint IDs, 0 gap-only cuts, gap preservation, strict run descent, and $13\Delta S + 17\Delta B - 8d \ge 0$), **179 `observe` nodes**, **19 `gap_peek` nodes**, **58 `impossible_adjacent` nodes**, and **1 `terminal_3run_n5` node** in [`certificates/standalone_13_8_certificate.json`](certificates/standalone_13_8_certificate.json):
     - `min_slack = 0`, `min_contractions = 1`, `max_flip_depth = 16`, `max_observation_depth = 6`.
   - Independently re-derives all **26** realizable low-slack single-run leaves and verifies all **494** signed piece-sorting words in [`certificates/finish_13_8_certificate.json`](certificates/finish_13_8_certificate.json) satisfy $8F \le \Phi_{\text{finish}} + 9$.
   - Includes negative tests verifying that tampering with either certificate fails even under `python3 -O`.

3. **Standalone Executable Sorter ([`src/pancake_13_8_sorter.py`](src/pancake_13_8_sorter.py))**
   - Imports **only Python's standard library** and reads only [`certificates/standalone_13_8_certificate.json`](certificates/standalone_13_8_certificate.json).
   - Drops trivial physical flips ($k \le 1$) and adjacent cancelling pairs ($k, k$) while preserving internal symbolic steps, and unconditionally verifies (even under `python3 -O`) genuine prefix reversals ($2 \le k \le n$), exact per-episode potential drop $8d + \Phi_{\text{after}} \le \Phi_{\text{before}}$, strict run descent, $8F \le \Phi_{\text{finish}} + 9$ on the finish, and $\text{flips} \le \lfloor (13n + 6)/8 \rfloor$ across:
     - Exhaustive $n = 1 \dots 8$: **46,233 / 46,233** (also verified independently through $n = 10$, **4,037,913** total permutations with 0 violations)
     - Random $n = 9 \dots 500$: **4,950 / 4,950**
     - Adversarial suite ($S_{20}$, concatenated gadgets, strides, reversed, long blocks up to length 12, tight barrier stacks): **228+ / 228+**
     - Exact-dispatch root-prestate suite hitting **all 180 / 180** root prestates (with both length-2 and length-5 blocks), upgraded `3-3` leaves, and large 3-run Case-3 stacks: **376 / 376**
     - Concrete integer replay of **all 3,446 / 3,446** certificate leaves in the test suite.

*(Note: [`src/search/case_search_13_8.cpp`](src/search/case_search_13_8.cpp) is the single-state exact paying-word searcher at `(A=13, B=17, C=8)` used during discovery to find paying cut sequences for individual symbolic states; it does not automatically regenerate the full branching decision tree on its own. Soundness depends solely on [`src/audit_13_8_certificate.py`](src/audit_13_8_certificate.py) and [`proof/StandaloneRecordProof13_8.lean`](proof/StandaloneRecordProof13_8.lean), never on how the tree was discovered.)*

---

## Quickstart: Sort Any Permutation

```bash
python3 src/pancake_13_8_sorter.py --perm 3,0,2,4,1
```

Or from Python:

```python
from src.pancake_13_8_sorter import StandaloneSorter, bound_for_n

sorter = StandaloneSorter()
pi = [0, 12, 2, 14, 4, 16, 6, 18, 8, 10, 1, 13, 3, 15, 5, 17, 7, 19, 9, 11]
flips = sorter.sort(pi)
assert len(flips) <= bound_for_n(len(pi))  # <= 33 for n = 20
```

---

## Repository Layout

```text
.
├── README.md                                  # Overview, history, trust boundary, and verification guide
├── PROOF.md                                   # Complete self-contained mathematical proof + 8a >= 13 barrier
├── Makefile                                   # `make verify`, `make verify-lean`, `make verify-full`
├── lean-toolchain                             # Pinned Lean 4.30.0-rc2 toolchain
├── pyproject.toml                             # Test configuration
├── proof/
│   └── StandaloneRecordProof13_8.lean         # Formal Lean 4 core (27 theorems, 0 sorry, 0 custom axioms)
├── certificates/
│   ├── standalone_13_8_certificate.json       # Complete 1.45 MB finite decision-tree certificate (3,446 realizable leaves)
│   └── finish_13_8_certificate.json           # Compact 31.5 KB smart-finish certificate (494 signed piece patterns)
├── src/
│   ├── audit_13_8_certificate.py              # Unconditional zero-trust stdlib-only symbolic + Lean 4 auditor
│   ├── pancake_13_8_sorter.py                 # Standalone stdlib-only 13/8 executable pancake sorter
│   └── search/
│       └── case_search_13_8.cpp               # Single-state C++20 paying-word searcher at (A=13, B=17, C=8)
└── tests/
    ├── test_certificate_audit.py              # Audit, Lean 4, and `-O` corrupted-certificate negative tests
    └── test_sorter_13_8.py                    # Exhaustive, random, adversarial, 180-prestate & all-leaf concrete tests
```
