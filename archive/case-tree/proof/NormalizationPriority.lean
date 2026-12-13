import Std

/-!
Exhaustive priority partition for the normalized record controller.

For every finite list of committed-run sizes, either at least one run has size
at least three and the generic contraction rule applies, or every run has size
at most two and the ordinary finite controller applies. The fusion support of
the old typed star branch combines a nontrivial predecessor run with one new
atom, so it belongs to the first case and is impossible in the normalized case.
-/

namespace Pancake.NormalizationPriority

/-- Constructive finite dichotomy used by the runtime priority rule. -/
theorem long_or_normalized (sizes : List Nat) :
    (∃ size, size ∈ sizes ∧ 3 ≤ size) ∨
      (∀ size, size ∈ sizes → size ≤ 2) := by
  induction sizes with
  | nil =>
      right
      intro size member
      simp at member
  | cons head tail inductionHypothesis =>
      by_cases headLong : 3 ≤ head
      · left
        exact ⟨head, by simp, headLong⟩
      · have headShort : head ≤ 2 := by omega
        cases inductionHypothesis with
        | inl tailLong =>
            left
            rcases tailLong with ⟨size, member, long⟩
            exact ⟨size, by simp [member], long⟩
        | inr tailShort =>
            right
            intro size member
            have cases : size = head ∨ size ∈ tail := by
              simpa only [List.mem_cons] using member
            cases cases with
            | inl equal =>
                subst size
                exact headShort
            | inr contained =>
                exact tailShort size contained

/-- A nontrivial predecessor run fused to one singleton necessarily creates a
    run handled by the long-run branch. -/
theorem fusion_run_is_long (predecessorSize : Nat)
    (nontrivial : 2 ≤ predecessorSize) :
    3 ≤ predecessorSize + 1 := by
  omega

/-- Therefore the old star-fusion support cannot occur in a normalized state. -/
theorem normalized_excludes_fusion (predecessorSize : Nat)
    (normalized : predecessorSize + 1 ≤ 2)
    (nontrivial : 2 ≤ predecessorSize) : False := by
  have long := fusion_run_is_long predecessorSize nontrivial
  omega

/-- Contracting one internal atom is strict induction progress. -/
theorem contraction_rank_strict (quotientSize : Nat) :
    quotientSize < quotientSize + 1 := by
  omega

end Pancake.NormalizationPriority
