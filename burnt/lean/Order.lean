import Std

/-! Two order facts for lists. Both apply even when values repeat. -/

namespace BurntLimit

/-- Either two permutations agree, or some adjacent pair in the second
list occurs in reverse order in the first. The two witnessing positions
in the first list need not be consecutive. -/
theorem inversion_or_equal {α : Type} (xs ys : List α) (perm : xs.Perm ys) :
    xs = ys ∨ ∃ (a b : α) (p q r u v : List α),
      xs = p ++ [b] ++ q ++ [a] ++ r ∧ ys = u ++ [a,b] ++ v := by
  induction xs generalizing ys with
  | nil => exact Or.inl perm.nil_eq
  | cons b xs ih =>
    -- Move one occurrence of the first item to the front of the second list.
    obtain ⟨before, after, rfl⟩ :=
      List.append_of_mem (perm.mem_iff.mp (List.mem_cons_self ..))
    have tail : xs.Perm (before ++ after) := (perm.trans List.perm_middle).cons_inv
    rcases List.eq_nil_or_concat before with rfl | ⟨u,a,rfl⟩
    · simp only [List.nil_append] at tail ⊢
      rcases ih after tail with rfl | ⟨x,y,p,q,r,u,v,hx,hy⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨x,y,b :: p,q,r,b :: u,v, by simp [hx], by simp [hy]⟩
    · -- Its predecessor is still in the tail, even if it has the same value.
      have present : a ∈ xs := tail.mem_iff.mpr (by simp [List.concat_eq_append])
      obtain ⟨q,r,rfl⟩ := List.append_of_mem present
      exact Or.inr ⟨a,b,[],q,r,u,after, by simp [List.append_assoc],
        by simp [List.concat_eq_append, List.append_assoc]⟩

/-- The last position of ys whose value belongs to xs either ends ys
or has an immediate successor whose value does not belong to xs. -/
theorem boundary_or_last {α : Type} (xs ys : List α) (seen : ∃ a ∈ ys, a ∈ xs) :
    (∃ (a : α) (u : List α), ys = u ++ [a] ∧ a ∈ xs) ∨
    ∃ (a b : α) (u v : List α), ys = u ++ [a,b] ++ v ∧ a ∈ xs ∧ b ∉ xs := by
  induction ys with
  | nil => simp at seen
  | cons a ys ih =>
    by_cases more : ∃ x ∈ ys, x ∈ xs
    · rcases ih more with ⟨x,u,he,hx⟩ | ⟨x,y,u,v,he,hx,hy⟩
      · exact Or.inl ⟨x,a :: u,by simp [he],hx⟩
      · exact Or.inr ⟨x,y,a :: u,v,by simp [he],hx,hy⟩
    · obtain ⟨x,hx,present⟩ := seen
      rcases List.mem_cons.mp hx with rfl | later
      · cases ys with
        | nil => exact Or.inl ⟨x,[],rfl,present⟩
        | cons b ys =>
          exact Or.inr ⟨x,b,[],ys,rfl,present,fun hb => more ⟨b,by simp,hb⟩⟩
      · exact False.elim (more ⟨x,later,present⟩)

end BurntLimit
