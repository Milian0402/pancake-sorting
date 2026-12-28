import mean.MeanReverse

/-!
# Insertion creates a leaf

A window using the new cut can use it only at one end. On turning
the window in the direction starting with that cut, all remaining
marks form a window rooted at the old exposed top.
-/

namespace BurntMean.Coins

open BurntLimit Split

variable {w : List Int} {k j n : Nat} {ms ns : List Mark} {m : Mark}

theorem output_ne_top (hw : w ∈ sample n) (hm : 1 ≤ m.1 ∧ m.1 < w.length) :
    (display w m).1 ≠ w.headD 0 := by
  intro e
  have valid := valid_of_labels (mem_sample.mp hw)
  have size : 0 < w.length := by omega
  have top : w.headD 0 = w[0] := by
    cases w with
    | nil => simp at size
    | cons => rfl
  rw [top] at e
  have index {i : Nat} (h : i < w.length) (same : w[i].natAbs = w[0].natAbs) : i = 0 := by
    have im : i < (w.map Int.natAbs).length := by simpa using h
    have zm : 0 < (w.map Int.natAbs).length := by simpa using size
    apply (List.getElem_inj (h₀ := im) (h₁ := zm) valid.1).mp
    rw [List.getElem_map,List.getElem_map]
    exact same
  obtain ⟨i,s⟩ := m
  dsimp at hm
  cases s with
  | false =>
    change (w[i]?).getD 0 = w[0] at e
    rw [List.getElem?_eq_getElem hm.2,Option.getD_some] at e
    have := index hm.2 (by rw [e])
    omega
  | true =>
    have lt : i-1 < w.length := by omega
    change -(w[i-1]?).getD 0 = w[0] at e
    rw [List.getElem?_eq_getElem lt,Option.getD_some] at e
    have same := congrArg Int.natAbs e
    rw [Int.natAbs_neg] at same
    have eq := index lt same
    rw [show w[i-1] = w[0] from by simp [eq]] at e
    have zero : w[0] = 0 := by omega
    exact valid.2 (zero ▸ List.getElem_mem size)

variable {l r : List Int} {a : Int}

private theorem new_link (h : l ++ a :: r ∈ sample n) :
    (splitStep l a r).headD 0 +
      (display (splitStep l a r) (l.length+1,true)).2 = 1 := by
  rw [fresh_cut h,split_shape,List.headD_cons]
  simp only [second]
  omega

theorem no_predecessor (h : l ++ a :: r ∈ sample n) {p : List Mark}
    (new : Window (splitStep l a r) k (p ++ (l.length+1,true) :: ms)) : p = [] := by
  by_cases empty : p = []
  · exact empty
  obtain ⟨u,b,rfl⟩ : ∃ u b, p = u ++ [b] :=
    ⟨_,_,(List.dropLast_concat_getLast empty).symm⟩
  rw [List.append_assoc,List.singleton_append] at new
  have link := new.edges _ _ _ _ rfl
  have other := new_link h
  exact False.elim (output_ne_top (split_sample h) (new.bounds b (by simp)) (by omega))

theorem rooted_tail (h : l ++ a :: r ∈ sample n)
    (new : Window (splitStep l a r) k ((l.length+1,true) :: ms)) :
    Rooted (l ++ a :: r) ms.length (ms.map (unstep (l.length+1))) := by
  have avoid : l.length+1 ∉ ms.map Prod.fst :=
    (List.nodup_cons.mp (show (l.length+1) :: ms.map Prod.fst |>.Nodup from new.fresh)).1
  have links := new.chain _ _ rfl
  rw [fresh_cut h] at links
  exact ⟨new.tail.before_step h avoid, (pull_step h).link new.tail.bounds avoid links⟩

theorem Rooted.after_step (h : l ++ a :: r ∈ sample n)
    (new : Rooted (splitStep l a r) (k+1) ms) :
    ∃ tail, ms = (l.length+1,true) :: tail ∧
      Rooted (l ++ a :: r) k (tail.map (unstep (l.length+1))) := by
  have len := new.length
  cases ms with
  | nil => simp at len
  | cons m tail =>
    have pos : l.length+1 < (splitStep l a r).length := by
      simp [splitStep,BurntLimit.flip]
    have link := new.top
    rw [Linked] at link
    have right := new_link h
    have eq := input_unique (b := (l.length+1,true)) (split_sample h)
      (new.bounds m (.head _)) ⟨Nat.succ_pos _,pos⟩ (by omega)
    subst m
    have ln : tail.length = k := by simpa using len
    exact ⟨tail,rfl,ln ▸ rooted_tail h new.toWindow⟩

/-- An arbitrary window is old, or it consists of the new endpoint
followed by a rooted old window in one of the two directions. -/
theorem insertion_windows (h : l ++ a :: r ∈ sample n)
    (new : Window (splitStep l a r) k ms) :
    (l.length+1 ∉ ms.map Prod.fst ∧
      Window (l ++ a :: r) k (ms.map (unstep (l.length+1)))) ∨
    (∃ tail, (ms = (l.length+1,true) :: tail ∨ backwards ms = (l.length+1,true) :: tail) ∧
      Rooted (l ++ a :: r) tail.length (tail.map (unstep (l.length+1)))) := by
  by_cases hit : l.length+1 ∈ ms.map Prod.fst
  · obtain ⟨p,t,eq|eq⟩ := new.orient hit
    · rw [eq] at new
      have empty := no_predecessor h new
      subst p
      exact .inr ⟨t,.inl eq,rooted_tail h new⟩
    · have rev := new.reverse
      rw [eq] at rev
      have empty := no_predecessor h rev
      subst p
      exact .inr ⟨t,.inr eq,rooted_tail h rev⟩
  · exact .inl ⟨hit,new.before_step h hit⟩

end BurntMean.Coins
