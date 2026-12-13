import PancakeProof.RootCases
import PancakeProof.Cert

/-!
# End-to-End Formal Proof of the `⌊(13n + 6) / 8⌋` Pancake Sorting Upper Bound

This module combines:
- `OpeningSlack.opening_slack`: every concrete permutation `pi` of size `n ≥ 4` with `≥ 2`
  maximal cyclic runs reaches a permutation `pi₁` with `≥ 2` runs in `fl₁` flips satisfying
  `8 * fl₁.length + phiPerm n pi₁ + 3 ≤ 13 * n`.
- `RootCases.root_step_or_prestate`: every concrete permutation `pi` of size `n ≥ 4` with `≥ 2`
  maximal cyclic runs either admits an immediate `TightPayingStep` or realizes one of 204 typed
  symbolic prestates `RootId`.
- `Cert.rootTree_checked`: Lean 4's kernel directly verifies every one of the 204 decision trees
  (3,925 total leaves across 180 realizable and 24 physically impossible prestates, including
  all 26 qualifying low-slack 1-run `.smartLeaf` occurrences and all 494 piece-sorting words)
  via pure definitional reduction (`rfl`) + compositional lemmas (`checkTree_observe_of`,
  `checkTree_gapPeek_of`).
- `SymbolicSound.checkTree_sound`: any verified tree yields a concrete `TightEpisodeOutcome n pi`
  (either a `TightPayingStep` or a direct `FinishBound` with `8 * F ≤ Phi + 9`).
- `Terminal.one_maximalRun_canonicalize` & `Terminal.ge_four_of_two_runs`: base case `m = 1`
  (≤ 4 flips) and small-`n` elimination (`n ∈ {2, 3} → m = 1`).
- `Basic.normalizeFlips`: removes trivial `k ≤ 1` flips and clamps `k > n` to `n`.

Trusted computing base: **ONLY the Lean 4 kernel** (zero `sorry`, zero `native_decide`,
zero `maxHeartbeats` overrides, zero custom axioms, zero Python or external binaries in the
proof boundary).
-/

namespace Pancake.Proof

open Standalone13_8

/-- Every concrete permutation of size `n ≥ 4` with `≥ 2` maximal cyclic runs achieves
    a `TightEpisodeOutcome` (either a `TightPayingStep` strictly descending `m`, or a
    direct `FinishBound` sorting to `List.range n` with `8 * F ≤ Phi + 9`). -/
theorem episode_step_tight {n : Nat} {pi : List Nat}
    (hn : 4 ≤ n) (hperm : IsPerm n pi) (h2 : 2 ≤ (maximalRuns n pi).length) :
    TightEpisodeOutcome n pi := by
  rcases root_step_or_prestate hn hperm h2 with hpay | ⟨id, hreal⟩
  · exact Or.inl hpay
  · exact checkTree_sound hn hperm (rootState_wf id) hreal (rootTree_checked id)

/-- Tight potential-indexed sorting theorem from `m ≥ 2` maximal runs:
    every permutation of `0 .. n - 1` (`n ≥ 4`) with `≥ 2` maximal cyclic runs sorts to
    `List.range n` in `flips` satisfying `8 * flips.length ≤ phiPerm n pi + 9`. -/
theorem sort_tight_from_two_runs :
    ∀ (m n : Nat), 4 ≤ n → ∀ (pi : List Nat), IsPerm n pi →
      2 ≤ (maximalRuns n pi).length →
      (maximalRuns n pi).length ≤ m →
      FinishBound n pi := by
  intro m
  induction m with
  | zero =>
    intro _ _ _ _ h2 hle
    omega
  | succ m ih =>
    intro n hn pi hperm h2 hle
    rcases episode_step_tight hn hperm h2 with hpay | hfin
    · rcases hpay with ⟨fl1, hdesc, hpot, hfin_if_1⟩
      let pi' := applyFlips fl1 pi
      have hperm' : IsPerm n pi' := isPerm_applyFlips fl1 hperm
      have hne0 : (maximalRuns n pi').length ≠ 0 := by
        intro hz
        have hnil : maximalRuns n pi' = [] := List.eq_nil_of_length_eq_zero hz
        have hflat := maximalRuns_flatten n pi'
        rw [hnil] at hflat
        have hlen := isPerm_length hperm'
        rw [← hflat] at hlen
        simp at hlen
        omega
      by_cases hm1 : (maximalRuns n pi').length = 1
      · exact hfin_if_1 hm1
      · have h2' : 2 ≤ (maximalRuns n pi').length := by omega
        have hle' : (maximalRuns n pi').length ≤ m := by dsimp only [pi'] at hdesc ⊢; omega
        rcases ih n hn pi' hperm' h2' hle' with ⟨fl2, hsort2, hbound2⟩
        refine ⟨fl1 ++ fl2, ?_, ?_⟩
        · rw [applyFlips_append]; exact hsort2
        · simp only [List.length_append]
          change C * fl1.length + phiPerm n pi' ≤ phiPerm n pi at hpot
          unfold C at hpot
          omega
    · exact hfin

/-- **Main Tight End-to-End Theorem (`⌊(13n + 6) / 8⌋` Pancake Sorting Upper Bound)**:
    Every concrete permutation `pi` of `List.range n` (`n ≥ 2`) can be sorted to `List.range n`
    by a sequence of prefix reversals of valid lengths `2 ≤ k ≤ n` using at most
    `⌊(13 * n + 6) / 8⌋` flips. -/
theorem pancake_sorting_13_8_tight
    (n : Nat) (hn : 2 ≤ n) (pi : List Nat) (hperm : pi.Perm (List.range n)) :
    ∃ flips : List Nat,
      (∀ k ∈ flips, 2 ≤ k ∧ k ≤ n) ∧
      applyFlips flips pi = List.range n ∧
      flips.length ≤ (13 * n + 6) / 8 := by
  have hne0 : (maximalRuns n pi).length ≠ 0 := by
    intro hz
    have hnil : maximalRuns n pi = [] := List.eq_nil_of_length_eq_zero hz
    have hflat := maximalRuns_flatten n pi
    rw [hnil] at hflat
    have hlen := isPerm_length hperm
    rw [← hflat] at hlen
    simp at hlen
    omega
  by_cases h1 : (maximalRuns n pi).length = 1
  · rcases one_maximalRun_canonicalize (by omega) hperm h1 with ⟨fl_raw, hlen4, hsort⟩
    let fl := normalizeFlips n fl_raw
    refine ⟨fl, normalizeFlips_bounds n fl_raw, ?_, ?_⟩
    · rw [applyFlips_normalizeFlips n fl_raw pi (isPerm_length hperm)]
      exact hsort
    · have hlen_le := normalizeFlips_length_le n fl_raw
      dsimp only [fl]
      omega
  · have h2 : 2 ≤ (maximalRuns n pi).length := by omega
    have hn4 : 4 ≤ n := ge_four_of_two_runs hn hperm h2
    rcases opening_slack hn4 hperm h2 with ⟨fl_open, h2_1, hopen_bound⟩
    let pi1 := applyFlips fl_open pi
    have hperm1 : IsPerm n pi1 := isPerm_applyFlips fl_open hperm
    rcases sort_tight_from_two_runs (maximalRuns n pi1).length n hn4 pi1 hperm1 h2_1 (Nat.le_refl _) with
      ⟨fl_rest, hsort_rest, hbound_rest⟩
    let fl_raw := fl_open ++ fl_rest
    let fl := normalizeFlips n fl_raw
    refine ⟨fl, normalizeFlips_bounds n fl_raw, ?_, ?_⟩
    · rw [applyFlips_normalizeFlips n fl_raw pi (isPerm_length hperm)]
      dsimp only [fl_raw]
      rw [applyFlips_append]
      exact hsort_rest
    · have hlen_le := normalizeFlips_length_le n fl_raw
      dsimp only [fl, fl_raw] at hlen_le ⊢
      simp only [List.length_append] at hlen_le
      dsimp only [pi1] at hbound_rest
      omega

/-- **Corollary (`⌊(13n + 15) / 8⌋` Pancake Sorting Upper Bound)**:
    Direct consequence of `pancake_sorting_13_8_tight`. -/
theorem pancake_sorting_13_8
    (n : Nat) (hn : 2 ≤ n) (pi : List Nat) (hperm : pi.Perm (List.range n)) :
    ∃ flips : List Nat,
      (∀ k ∈ flips, 2 ≤ k ∧ k ≤ n) ∧
      applyFlips flips pi = List.range n ∧
      flips.length ≤ (13 * n + 15) / 8 := by
  rcases pancake_sorting_13_8_tight n hn pi hperm with ⟨flips, hbounds, hsort, hlen⟩
  exact ⟨flips, hbounds, hsort, by omega⟩

end Pancake.Proof
