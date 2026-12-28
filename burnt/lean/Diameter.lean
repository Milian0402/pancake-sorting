import Sorting

/-!
The burnt diameter is the least budget that works for all signed stacks
of a given size. Its existence uses an explicit sorting path, with no
assumption about row schedules or asymptotic bounds.
-/

namespace BurntLimit

def Covers (n b : Nat) : Prop :=
  ∀ xs : List Int, (xs.map Int.natAbs).Perm (List.range' 1 n) →
    ∃ m, m ≤ b ∧ Path xs (sorted n) m

theorem minimum (P : Nat → Prop) (b : Nat) (ok : P b) :
    ∃ d, P d ∧ ∀ k, P k → d ≤ k := by
  induction b using Nat.strongRecOn with
  | ind b ih =>
    by_cases smaller : ∃ k, k < b ∧ P k
    · obtain ⟨k, lt, pk⟩ := smaller
      exact ih k lt pk
    · exact ⟨b, ok, fun k pk => Nat.le_of_not_gt (fun lt => smaller ⟨k, lt, pk⟩)⟩

private theorem existsDiameter (n : Nat) :
    ∃ d, Covers n d ∧ ∀ k, Covers n k → d ≤ k :=
  minimum (Covers n) (3 * n) (sufficient_three n)

noncomputable def diameter (n : Nat) := Classical.choose (existsDiameter n)

theorem diameter_spec (n : Nat) :
    Covers n (diameter n) ∧ ∀ k, Covers n k → diameter n ≤ k :=
  Classical.choose_spec (existsDiameter n)

theorem sufficient_diameter : Sufficient diameter := fun n => (diameter_spec n).1

theorem diameter_bounds (n : Nat) :
    3 * n ≤ 2 * diameter n + 3 ∧ diameter n ≤ 3 * n :=
  ⟨lower_budget diameter sufficient_diameter n, (diameter_spec n).2 _ (sufficient_three n)⟩

/-- State a pointwise upper bound without dividing the path length or
choosing a shortest path for every stack. -/
theorem diameter_mul_le (n a b : Nat) (ha : 0 < a)
    (bound : ∀ xs : List Int, (xs.map Int.natAbs).Perm (List.range' 1 n) →
      ∃ m, Path xs (sorted n) m ∧ a * m ≤ b) :
    a * diameter n ≤ b := by
  have covers : Covers n (b / a) := by
    intro xs perm
    obtain ⟨m, p, hm⟩ := bound xs perm
    exact ⟨m, (Nat.le_div_iff_mul_le ha).2 (by rw [Nat.mul_comm]; exact hm), p⟩
  exact Nat.le_trans (Nat.mul_le_mul_left _ ((diameter_spec n).2 _ covers))
    (Nat.mul_div_le _ _)

/-- Two paths can be joined whenever their final pieces are the same
up to signed orientation and order. -/
theorem meet {xs ys : List Int} {left right : List (List Int)} {a b : Nat}
    (p : Path xs left.flatten a) (q : Path ys right.flatten b)
    (shared : (left.map blockKey).Perm (right.map blockKey)) :
    ∃ m, Path xs ys m ∧ m ≤ a + b + 3 * right.length := by
  obtain ⟨k, bound, link⟩ := reorder_blocks shared
  exact ⟨_, (p.trans link).trans q.reverse, by omega⟩

end BurntLimit
