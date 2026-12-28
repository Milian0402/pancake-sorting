import Witness

/-!
Turning signed blocks in place.

Each label of the all-negative identity represents a whole block, with
its sign determining the orientation. Substitution transfers the witness
path to blocks of arbitrary lengths, including empty ones.
-/

namespace BurntLimit

private def wordAt (ys : List (List Int)) : Int → List Int
  | .ofNat 0 => []
  | .ofNat (i+1) => ys[i]?.getD []
  | .negSucc i => flip (ys[i]?.getD [])

private theorem wordAt_turn (ys : List (List Int)) (z : Int) :
    wordAt ys (-z) = flip (wordAt ys z) := by
  cases z with
  | ofNat i => cases i <;> rfl
  | negSucc i =>
    change ys[i]?.getD [] = flip (flip (ys[i]?.getD []))
    rw [flip_flip]

private theorem wordAt_order (ys : List (List Int)) :
    (sorted ys.length).map (wordAt ys) = ys := by
  unfold sorted
  apply List.ext_getElem (by simp)
  intro i _ hi
  rw [List.getElem_map, List.getElem_map, List.getElem_range',
    Nat.one_mul, Nat.add_comm 1 i, wordAt, List.getElem?_eq_getElem hi]
  rfl

/-- Turn every block over while keeping the order of the blocks. -/
theorem turn_blocks (ys : List (List Int)) :
    ∃ m, Path (ys.map flip).flatten ys.flatten m ∧ 2 * m ≤ 3 * ys.length + 21 := by
  obtain ⟨m, le, p⟩ :=
    (witness_spec ys.length).1.expand_le (wordAt ys) (wordAt_turn ys)
  have orient : wordAt ys ∘ (fun x => -x) = flip ∘ wordAt ys :=
    funext (wordAt_turn ys)
  rw [List.flatMap_def, List.flatMap_def, negative, List.map_map, orient,
    ← List.map_map, wordAt_order] at p
  have bound := (witness_bounds ys.length).2
  exact ⟨m, p, by omega⟩

private theorem turn_if_nonempty (p s : List Int) :
    ∃ m, m ≤ 1 ∧ Path (p ++ s) (flip p ++ s) m := by
  by_cases h : p = []
  · subst p
    exact ⟨0, by decide, .done _⟩
  · exact ⟨1, Nat.le_refl _, .step p s h (.done _)⟩

/-- Move a correctly oriented block to the bottom. Two flips through
that block cancel its sign change and leave the old prefix unchanged. -/
theorem place_positive (as bs y : List Int) :
    ∃ m, Path (as ++ y ++ bs) (flip bs ++ as ++ y) m ∧ m ≤ 2 := by
  obtain ⟨i, hi, p⟩ := turn_if_nonempty (as ++ y) bs
  obtain ⟨j, hj, q⟩ := turn_if_nonempty (flip (as ++ y) ++ bs) []
  rw [List.append_nil, List.append_nil, flip_append (flip (as ++ y)) bs, flip_flip,
      ← List.append_assoc] at q
  exact ⟨i + j, p.trans q, by omega⟩

end BurntLimit
