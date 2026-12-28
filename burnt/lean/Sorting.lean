import Limit

/-!
Sorting signed pieces by prefix reversals.

Give each piece a key independent of its orientation. Move the desired
bottom piece to the top, orient it, and flip the whole active prefix.
Those three moves fix the bottom piece without cutting any of the others.
Induction sorts the remaining pieces while preserving the finished suffix.
-/

namespace BurntLimit

theorem flip_append (a b : List Int) : flip (a ++ b) = flip b ++ flip a := by
  simp [flip]

theorem flip_flip (a : List Int) : flip (flip a) = a := by
  simp [flip, List.map_reverse, Function.comp_def]

theorem Path.trans {xs ys zs : List Int} {m n : Nat}
    (p : Path xs ys m) (q : Path ys zs n) : Path xs zs (m + n) := by
  induction p with
  | done => simpa using q
  | step a b used _ ih =>
    rw [Nat.succ_add]
    exact .step a b used (ih q)

theorem Path.reverse {xs ys : List Int} {m : Nat}
    (p : Path xs ys m) : Path ys xs m := by
  induction p with
  | done => exact .done _
  | step a b used _ ih =>
    have ne : flip a ≠ [] := by simpa [flip] using used
    exact ih.trans (.step (flip a) b ne (by rw [flip_flip]; exact .done _))

theorem Path.append {xs ys : List Int} {m : Nat}
    (p : Path xs ys m) (t : List Int) : Path (xs ++ t) (ys ++ t) m := by
  induction p with
  | done => exact .done _
  | step a b used _ ih =>
    rw [List.append_assoc] at ih ⊢
    exact .step a (b ++ t) used ih

/-- Smaller of the two presentations in lexicographic order. -/
def blockKey (a : List Int) : List Int := if a ≤ flip a then a else flip a

theorem blockKey_flip (a : List Int) : blockKey (flip a) = blockKey a := by
  unfold blockKey
  rw [flip_flip]
  split <;> split
  · exact List.le_antisymm (by assumption) (by assumption)
  · rfl
  · rfl
  · rcases List.le_total a (flip a) with h | h <;> contradiction

theorem blockKey_eq {x y : List Int} : blockKey x = blockKey y ↔ x = y ∨ x = flip y := by
  constructor
  · unfold blockKey
    split <;> split <;> intro e
    · exact .inl e
    · exact .inr e
    · exact .inr (by rw [← e, flip_flip])
    · exact .inl (by simpa only [flip_flip] using congrArg flip e)
  · rintro (rfl | rfl)
    · rfl
    · exact blockKey_flip _

/-- A requested empty prefix is skipped. -/
private theorem optionalFlip (p s : List Int) :
    ∃ m, m ≤ 1 ∧ Path (p ++ s) (flip p ++ s) m := by
  by_cases h : p = []
  · subst p
    exact ⟨0, by decide, .done _⟩
  · exact ⟨1, Nat.le_refl _, .step p s h (.done _)⟩

private theorem orient (x y t : List Int) (h : blockKey x = blockKey y) :
    ∃ m, m ≤ 1 ∧ Path (flip x ++ t) (flip y ++ t) m := by
  rcases blockKey_eq.mp h with rfl | rfl
  · exact ⟨0, by decide, .done _⟩
  · rw [flip_flip]
    exact optionalFlip _ _

/-- Place y at the bottom, leaving the reversed suffix followed by the
old prefix. All three flips act on complete pieces. -/
theorem place_block (a x b y : List Int) (h : blockKey x = blockKey y) :
    ∃ m, m ≤ 3 ∧ Path (a ++ x ++ b) (flip b ++ a ++ y) m := by
  obtain ⟨i, hi, p⟩ := optionalFlip (a ++ x) b
  rw [flip_append, List.append_assoc (flip x)] at p
  obtain ⟨j, hj, q⟩ := orient x y (flip a ++ b) h
  obtain ⟨k, hk, r⟩ := optionalFlip (flip y ++ (flip a ++ b)) []
  rw [List.append_nil, List.append_nil, flip_append, flip_append, flip_flip, flip_flip] at r
  exact ⟨i + j + k, by omega,
    (p.trans q).trans r⟩

theorem flip_flatten (xs : List (List Int)) :
    flip xs.flatten = (xs.reverse.map flip).flatten := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.flatten_cons, flip_append, ih, List.reverse_cons,
        List.map_append, List.map_singleton, List.flatten_append, List.flatten_singleton]

private theorem reorderRev (ys : List (List Int)) {xs : List (List Int)}
    (h : (xs.map blockKey).Perm (ys.map blockKey)) :
    ∃ m, m ≤ 3 * ys.length ∧ Path xs.flatten ys.reverse.flatten m := by
  induction ys generalizing xs with
  | nil =>
    have hx := List.map_eq_nil_iff.mp h.eq_nil
    subst xs
    exact ⟨0, Nat.le_refl _, .done _⟩
  | cons y ys ih =>
    rw [List.map_cons] at h
    obtain ⟨x, hx, e⟩ := List.mem_map.mp (h.mem_iff.mpr (List.mem_cons_self ..))
    obtain ⟨a, b, rfl⟩ := List.mem_iff_append.mp hx
    rw [List.map_append, List.map_cons, e] at h
    have hr := (List.perm_middle.symm.trans h).cons_inv
    have rem : ((b.reverse.map flip ++ a).map blockKey).Perm (ys.map blockKey) := by
      rw [List.map_append, List.map_map]
      have key : blockKey ∘ flip = blockKey := funext blockKey_flip
      rw [key]
      exact ((((List.reverse_perm b).map blockKey).append_right _).trans
        List.perm_append_comm).trans hr
    obtain ⟨i, hi, p⟩ := place_block a.flatten x b.flatten y e
    obtain ⟨j, hj, q⟩ := ih rem
    rw [List.flatten_append, ← flip_flatten] at q
    rw [List.flatten_append, List.flatten_cons, ← List.append_assoc,
        List.reverse_cons, List.flatten_append, List.flatten_singleton]
    exact ⟨i + j, by rw [List.length_cons]; omega, p.trans (q.append y)⟩

/-- Any two stacks partitioned into the same signed pieces can be joined
in at most three flips per piece. Pieces may repeat or be empty. -/
theorem reorder_blocks {xs ys : List (List Int)}
    (h : (xs.map blockKey).Perm (ys.map blockKey)) :
    ∃ m, m ≤ 3 * ys.length ∧ Path xs.flatten ys.flatten m := by
  have hr := h.trans ((List.reverse_perm ys).map blockKey).symm
  simpa using reorderRev ys.reverse hr

theorem singletonKeys (xs : List Int) :
    (xs.map (fun x => [x])).map blockKey =
      (xs.map Int.natAbs).map (fun i => blockKey [Int.ofNat i]) := by
  rw [List.map_map, List.map_map]
  apply List.map_congr_left
  intro x _
  apply blockKey_eq.mpr
  have h : x.natAbs = (Int.ofNat x.natAbs).natAbs := by simp
  rcases Int.natAbs_eq_natAbs_iff.mp h with e | e
  · exact .inl (congrArg (fun z => [z]) e)
  · exact .inr (congrArg (fun z => [z]) e)

theorem flat_singletons (xs : List Int) :
    (xs.map (fun x => [x])).flatten = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, List.flatten_cons, ih, List.singleton_append]

/-- Every permutation and choice of orientations can be reached. -/
theorem reorder {xs ys : List Int} (h : (xs.map Int.natAbs).Perm (ys.map Int.natAbs)) :
    ∃ m, m ≤ 3 * ys.length ∧ Path xs ys m := by
  have hp := h.map (fun i => blockKey [Int.ofNat i])
  rw [← singletonKeys, ← singletonKeys] at hp
  simpa only [List.length_map, flat_singletons] using reorder_blocks hp

theorem sufficient_three : Sufficient (fun n => 3 * n) := by
  intro n xs h
  have labels : (sorted n).map Int.natAbs = List.range' 1 n := by
    simp [sorted, List.map_map, Function.comp_def]
  rw [← labels] at h
  have len : (sorted n).length = n := by simp [sorted]
  simpa only [len] using reorder h

end BurntLimit
