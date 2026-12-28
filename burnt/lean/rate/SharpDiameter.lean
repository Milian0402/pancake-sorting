import rate.Answer
import rate.PairDiameter

/-!
The diameter uses the signed prefix reversals of Limit.lean. No
assumption about schedules, policies, or geometric realizations remains
in the final bound. Binary logarithms in the rate are rounded down.
-/
namespace BurntLimit.Rate
open Incidences

theorem input_links : InputLinks := by
  intro h hh n xs perm N _ _ le vy labels ne sys
  exact Input.compatible (valid_of_labels perm) vy labels ne hh le sys

theorem red_schedules : RedSchedules :=
  red_of_links input_links

theorem geometry : Geometry :=
  geometry_of_red red_schedules

theorem threshold : Threshold :=
  threshold_of_contracted (contracted (construction geometry))

theorem diameter_rate : Cubic :=
  cubic_of_threshold threshold

theorem diameter_limit : TendsToThreeHalves diameter :=
  limit_of_cubic diameter_rate

/-- A sorting path for every signed input, with the precision chosen
after fixing the absolute constant. -/
theorem sorting_bound :
    ∃ C : Nat, 0 < C ∧ ∀ n h : Nat, 4 ≤ h →
      C*h^3*(h.log2 + 1) ≤ n.log2.log2 →
      ∀ xs : List Int, (xs.map Int.natAbs).Perm (List.range' 1 n) →
      ∃ m, Path xs (sorted n) m ∧ h*(2*m) ≤ h*(3*n) + C*n := by
  obtain ⟨C,pos,bound⟩ := threshold
  refine ⟨C,pos,?_⟩
  intro n h hh room xs labels
  obtain ⟨m,le,path⟩ := sufficient_diameter n xs labels
  exact ⟨m,path,Nat.le_trans (Nat.mul_le_mul_left h (Nat.mul_le_mul_left 2 le))
    (bound n h hh room)⟩

/-- Both sides of the asymptotic result in integer arithmetic. -/
theorem sharp_diameter :
    (∀ n : Nat, 3*n ≤ 2*diameter n + 3) ∧
    (∃ K N : Nat, ∀ n ≥ N,
      ((2*diameter n - 3*n) + (3*n - 2*diameter n))^3 * n.log2.log2 ≤
        K*n^3*n.log2.log2.log2) ∧
    (∀ k : Nat, 1 ≤ k → ∃ N : Nat, 1 ≤ N ∧ ∀ n : Nat, N ≤ n →
      k*(3*n) ≤ k*(2*diameter n) + n ∧
      k*(2*diameter n) ≤ k*(3*n) + n) :=
  ⟨fun n => (diameter_bounds n).1,diameter_rate,diameter_limit⟩

/-- The graph diameter, its sharp leading constant and the error bound. -/
theorem burnt_pancake_theorem :
    (∀ n : Nat, PairCovers n (diameter n) ∧ ∀ k, PairCovers n k → diameter n ≤ k) ∧
    TendsToThreeHalves diameter ∧ Cubic :=
  ⟨pair_diameter,diameter_limit,diameter_rate⟩

end BurntLimit.Rate
