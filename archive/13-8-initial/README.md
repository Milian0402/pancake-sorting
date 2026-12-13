> **Historical snapshot.** This is an early version of the argument. Its proof status and commands refer to that version. See the [complete 13/8 proof](../../docs/13-8.md) and [current theorem](../../PROOF.md).

# Pancake Sorting in $\lfloor (13n + 15)/8 \rfloor$ Flips

A **100% standalone, independently verified, Lean 4 + certificate-checked** algorithm and proof establishing a new general upper bound for prefix-only pancake sorting:

$$f(n) \le \left\lfloor \frac{13n + 15}{8} \right\rfloor = \frac{13}{8}n + \frac{15}{8} = 1.625\,n + O(1) \qquad \text{for all } n \ge 2.$$

This strictly improves the 2008/2009 world record of $\frac{18}{11}n + O(1) \approx 1.63636\,n$ by Chitturi et al. — the first improvement over William H. (Bill) Gates and Christos H. Papadimitriou's 1979 bound of $\frac{5}{3}n + \frac{5}{3}$ — by $\frac{1}{88}n \approx 0.01136\,n$ flips per pancake.

---

## Historical Context

In prefix-only pancake sorting, a move reverses a prefix of length $k$ of a permutation $\pi \in S_n$. Let $f(n)$ denote the maximum number of prefix reversals needed to sort any stack of $n$ pancakes.

| Year | Authors | Upper Bound on $f(n)$ | Leading Coefficient | Improvement over Previous |
|---|---|---|---:|---:|
| 1979 | W. H. Gates & C. H. Papadimitriou (*Discrete Math.* 27) | $\frac{5}{3}n + \frac{5}{3}$ | `1.66667` | — |
| 2008 / 2009 | B. Chitturi, W. Fahle, Z. Meng, L. Morales, C. O. Shields, I. H. Sudborough & W. Voit (arXiv:0809.3228 / *Theor. Comput. Sci.* 410) | $\frac{18}{11}n + O(1)$ | `1.63636` | `1/33 ≈ 0.03030` |
| **This repository** | **Standalone finite decision-tree proof & executable sorter** | **$\left\lfloor \frac{13n + 15}{8} \right\rfloor$** | **`1.62500`** | **`1/88 ≈ 0.01136`** |

---

## Proof Architecture at a Glance

Unlike earlier case-tree attempts, this proof is **completely self-contained**:

- **Zero dependence on Chitturi et al.'s 2008/2009 case archive** — built directly from the 9 Gates–Papadimitriou root cases on maximal cyclic runs.
- **Zero long-block normalization** — works natively on maximal cyclic runs of arbitrary length $\ge 2$.
- **Zero exceptional deficits, zero infinite star/comb inductions, zero persistent modes** — every single episode pays its own cost directly with non-negative slack.
- **Simple integer potential**:
  $$\Phi(\pi) = 13\,S(\pi) + 17\,B(\pi),$$
  where $S(\pi)$ is the number of maximal cyclic singletons (length $1$) and $B(\pi)$ is the number of maximal cyclic blocks (length $\ge 2$). Since $S + 2B \le n$ and $17 \le 2 \cdot 13$, every permutation starts with $\Phi(\pi) \le 13n$.
- **Two lossless zero-flip observation primitives**:
  1. `observe(ep)` — reveal the cyclic target neighbor of a free tracked endpoint `ep` (exhaustive over all reconnections + fresh runs in every gap, excluding only proper subcycles).
  2. `gap_peek(gap_index, side)` — inspect the top or bottom boundary of an opaque maximal-run gap (exhaustive 3-way split into `empty`, `block`, or `singleton`).
- **Universal episode payment**: Every non-terminal episode applies $d \ge 1$ prefix reversals, strictly reduces the maximal-run count, and satisfies
  $$8 d + \Phi(\pi_{\text{after}}) \le \Phi(\pi_{\text{before}}).$$
- **Both terminal cases pay within the same constant**:
  - A single spanning cyclic run ($\Phi = 17$) canonicalizes to $[0, \dots, n-1]$ in $\le 4$ flips.
  - The unique 3-run Case-3 empty-$Y$ spanning cycle ($\Phi = 13 + 2 \cdot 17 = 47$) sorts to $[0, \dots, n-1]$ in $\le 7$ flips for arbitrary run lengths (4 flips to a forward spanning run + $\le 3$ flips to canonicalize, or $3 + 3 = 6$ in reverse orientation).
  - Telescoping gives $8 \cdot \text{totalFlips} + 17 \le 13n + 32 \implies \text{totalFlips} \le \lfloor (13n + 15)/8 \rfloor$ for all $n \ge 2$.

See [PROOF.md](PROOF.md) for the complete mathematical exposition.

---

## Independent Verification (Zero External Dependencies)

Every component of the proof can be verified from scratch using only **Python 3.11+ (stdlib)** and **Lean 4** (pinned in [`lean-toolchain`](lean-toolchain)):

```bash
# Quick verification (symbolic audit of all 180 prestates / 3,453 leaves + stdlib unittest suite)
make verify

# Formal Lean 4 verification (all 21 theorems + kernel `#print axioms` check)
make verify-lean

# Full end-to-end verification (Lean 4 + symbolic audit + 51,787 concrete permutations)
make verify-full
```

### What the 3 Independent Verification Gates Check

1. **Gate 1 — Lean 4 Formal Core ([`proof/StandaloneRecordProof13_8.lean`](proof/StandaloneRecordProof13_8.lean))**
   - Machine-checked under `leanprover/lean4:v4.30.0-rc2` with **0 errors**, **0 warnings**, **0 `sorry`**, and kernel-checked (`#print axioms`) **0 custom axioms**.
   - Formally proves the initial potential envelope, strict improvement over `18/11` (`13 * 11 + 1 = 18 * 8`), coarsening soundness for arbitrary unintended extra merges (`coarsening_decreases_potential`, `symbolic_to_concrete_pays`), all direct root/surplus/accidental inequalities, `gap_peek` list exhaustiveness, arbitrary-length prefix-flip identities (`forward_rotation_three_flips`, `reverse_split_rotation_four_flips`, `case3_emptyY_3run_fwd_four_flips`, `case3_emptyY_3run_rev_three_flips`), episode telescoping, and `global_13_8_bound`.

2. **Gate 2 — Zero-Trust Symbolic Certificate Auditor ([`src/audit_13_8_certificate.py`](src/audit_13_8_certificate.py))**
   - Imports **only Python's standard library**; calls no searcher binary.
   - Re-derives from first principles all **180 physically realizable** root prestates of Sections 3, 8, and 9 (`3` empty-$Y$, `102` `{3,8,9}×{6,7}`, `66` `{3,8,9}×{3,8,9}`, `9` `{3,8,9}×{1}`) and proves all **24 excluded** configurations are physically impossible (`13` adjacent-edge, `9` proper subcycle, `2` spanning-cycle adjacent-edge).
   - Independently replays all **3,453 leaves**, **179 `observe` nodes**, **19 `gap_peek` nodes**, **51 `impossible_adjacent` nodes**, and **1 `terminal_3run_n5` node** in [`certificates/standalone_13_8_certificate.json`](certificates/standalone_13_8_certificate.json):
     - `min_slack = 0` (every leaf satisfies $13\Delta S + 17\Delta B - 8d \ge 0$)
     - `min_contractions = 1` (strict maximal-run descent on every leaf)
     - `max_flip_depth = 16`, `max_observation_depth = 6`

3. **Gate 3 — Standalone Executable Sorter ([`src/pancake_13_8_sorter.py`](src/pancake_13_8_sorter.py))**
   - Imports **only Python's standard library** and reads only [`certificates/standalone_13_8_certificate.json`](certificates/standalone_13_8_certificate.json).
   - Asserts genuine prefix reversals, exact per-episode potential drop $8d + \Phi_{\text{after}} \le \Phi_{\text{before}}$, strict run descent, and global $\text{flips} \le \lfloor (13n + 15)/8 \rfloor$ on **51,787 concrete permutations**:
     - Exhaustive $n = 1 \dots 8$: **46,233 / 46,233**
     - Random $n = 9 \dots 500$: **4,950 / 4,950**
     - Adversarial suite ($S_{20}$, concatenated gadgets, strides, reversed, long blocks up to length 12): **228 / 228**
     - Exact-dispatch root-prestate suite instantiating and hitting **all 180 / 180** root prestates (with both length-2 and length-5 blocks), upgraded `3-3` leaves, and large 3-run Case-3 stacks: **376 / 376**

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
assert len(flips) <= bound_for_n(len(pi))  # <= 34 for n = 20
```

---

## Repository Layout

```text
.
├── README.md                                  # Overview, history, and verification guide
├── PROOF.md                                   # Complete self-contained mathematical proof
├── Makefile                                   # `make verify`, `make verify-lean`, `make verify-full`
├── lean-toolchain                             # Pinned Lean 4.30.0-rc2 toolchain
├── pyproject.toml                             # Pytest configuration
├── proof/
│   └── StandaloneRecordProof13_8.lean         # Formal Lean 4 core (21 theorems, 0 sorry, 0 custom axioms)
├── certificates/
│   └── standalone_13_8_certificate.json       # Complete 1.45 MB finite decision-tree certificate (3,453 leaves)
├── src/
│   ├── audit_13_8_certificate.py              # Zero-trust stdlib-only symbolic + Lean 4 auditor
│   ├── pancake_13_8_sorter.py                 # Standalone stdlib-only 13/8 executable pancake sorter
│   └── search/
│       └── case_search_13_8.cpp               # Exact C++20 paying-word searcher at (A=13, B=17, C=8)
└── tests/
    ├── test_certificate_audit.py              # Zero-dependency unittest verification of audit & Lean proof
    └── test_sorter_13_8.py                    # Zero-dependency unittest verification of concrete sorter suites
```
