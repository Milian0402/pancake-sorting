import rate.RealTarget

/-!
The target presentations have been constructed. The remaining input
policy must work on each good small trial of its own clock.
-/
namespace BurntLimit.Rate
open Centers.Projection Incidences

def RedSchedules : Prop :=
    ∀ h : Nat, ∀ hh : 4 ≤ h, ∀ n : Nat, ∀ xs : List Int,
      ∀ perm : (xs.map Int.natAbs).Perm (List.range' 1 n),
      let N := n - commonCount xs (sorted n)
      n ≤ 4*N → 20000*h^3*(h.log2+1) ≤ N.log2.log2 →
        ∀ le : h ≤ xs.length, ∀ vy : Valid (sorted n),
        ∀ labels : (xs.map Int.natAbs).Perm ((sorted n).map Int.natAbs),
        ∀ ne : sorted n ≠ [], Schedule.RedPolicy (valid_of_labels perm) vy labels ne hh le

theorem geometry_of_red (play : RedSchedules) : Geometry := by
  intro h hh n xs perm N cap bound hn vy labels ne
  have le : N ≤ xs.length := by
    have length : xs.length = n := by simpa using perm.length_eq
    unfold N
    omega
  have mono (x y : Nat) (l : x ≤ y) : x.log2 ≤ y.log2 := by
    by_cases z : x = 0
    · simp [z]
    exact (Nat.le_log2 (by omega : y ≠ 0)).mpr (Nat.le_trans (Nat.log2_self_le z) l)
  exact Schedule.implement_one _ _ _ _ _ _ (Nat.le_trans bound (mono _ _ (mono _ _ le)))
    (by rw [show xs.length = n by simpa using perm.length_eq]; exact perm.subset)
    Schedule.blue (play h hh n xs perm cap bound hn vy labels ne)

theorem rate_of_red (play : RedSchedules) : Cubic :=
  rate_of_geometry (geometry_of_red play)

theorem limit_of_red (play : RedSchedules) : TendsToThreeHalves diameter :=
  limit_of_geometry (geometry_of_red play)

end BurntLimit.Rate
