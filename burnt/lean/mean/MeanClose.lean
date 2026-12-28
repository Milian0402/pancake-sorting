import mean.MeanDistance

/-!
# Bounded changes of the signed distance

Changing one sign costs at most three flips. Exchanging the labels at
two positions costs six flips, allowing signs to change. Correcting
both signs gives a bound of twelve in all cases.
-/

namespace BurntMean

open BurntLimit

private theorem maybe_turn (p s : List Int) :
    ∃ m, m ≤ 1 ∧ Path (p ++ s) (BurntLimit.flip p ++ s) m := by
  by_cases h : p = []
  · subst p
    exact ⟨0,by decide,.done _⟩
  · exact ⟨1,by decide,.step p s h (.done _)⟩

/-- Turn over an arbitrary interval by conjugating a prefix flip. -/
theorem turn_interval (p q t : List Int) :
    ∃ m, m ≤ 3 ∧ Path (p ++ (q ++ t)) (p ++ (BurntLimit.flip q ++ t)) m := by
  obtain ⟨i,ci,h⟩ := maybe_turn (p ++ q) t
  obtain ⟨j,cj,k⟩ := maybe_turn (BurntLimit.flip q) (BurntLimit.flip p ++ t)
  obtain ⟨l,cl,r⟩ := maybe_turn (q ++ BurntLimit.flip p) t
  rw [flip_append, List.append_assoc, List.append_assoc] at h
  rw [BurntLimit.flip_flip] at k
  rw [flip_append,BurntLimit.flip_flip,List.append_assoc,List.append_assoc] at r
  exact ⟨i+(j+l),by omega,h.trans (k.trans r)⟩

private theorem sign_path {a c : Int} (h : a.natAbs = c.natAbs) (p t : List Int) :
    ∃ m, m ≤ 3 ∧ Path (p ++ a :: t) (p ++ c :: t) m := by
  rcases Int.natAbs_eq_natAbs_iff.mp h with rfl | rfl
  · exact ⟨0,by decide,.done _⟩
  · simpa [BurntLimit.flip] using turn_interval p [-c] t

private theorem exchange (p q t : List Int) (a b : Int) :
    ∃ m, m ≤ 6 ∧ Path (p ++ a :: (q ++ b :: t)) (p ++ -b :: (q ++ -a :: t)) m := by
  obtain ⟨i,ci,h⟩ := turn_interval p ([a] ++ q ++ [b]) t
  obtain ⟨j,cj,k⟩ := turn_interval (p ++ [-b]) (BurntLimit.flip q) (-a :: t)
  rw [flip_append,flip_append] at h
  rw [BurntLimit.flip_flip] at k
  have one (z : Int) : BurntLimit.flip [z] = [-z] := rfl
  simp only [one,List.append_assoc,List.cons_append,List.nil_append] at h k
  exact ⟨i+j,by omega,h.trans k⟩

private theorem sign_pair {a b c d : Int} (ac : a.natAbs = c.natAbs) (bd : b.natAbs = d.natAbs)
    (p q t : List Int) :
    ∃ m, m ≤ 6 ∧ Path (p ++ a :: (q ++ b :: t)) (p ++ c :: (q ++ d :: t)) m := by
  obtain ⟨i,ci,h⟩ := sign_path ac p (q ++ b :: t)
  obtain ⟨j,cj,k⟩ := sign_path bd (p ++ c :: q) t
  simp only [List.append_assoc, List.cons_append] at k
  exact ⟨i+j, by omega, h.trans k⟩

private theorem path_close {n m : Nat} {x y : List Int} (hx : x ∈ sample n)
    (hy : y ∈ sample n) (p : Path x y m) (bound : m ≤ 12) :
    distance x ≤ distance y + 12 := by
  have := (distance_spec hx).2 _ (p.trans (distance_spec hy).1)
  omega

theorem single_distance {n : Nat} {p t : List Int} {a c : Int}
    (hx : p ++ a :: t ∈ sample n) (hy : p ++ c :: t ∈ sample n) :
    distance (p ++ a :: t) ≤ distance (p ++ c :: t) + 12 := by
  have pair := (mem_sample.mp hx).trans (mem_sample.mp hy).symm
  simp only [List.map_append,List.map_cons,List.perm_append_left_iff] at pair
  have h : a.natAbs = c.natAbs := by
    have s : [a.natAbs].Perm [c.natAbs] :=
      (List.perm_append_right_iff (t.map Int.natAbs)).mp pair
    simpa using List.perm_singleton.mp s
  obtain ⟨_,cost,f⟩ := sign_path h p t
  exact path_close hx hy f (by omega)

theorem close_distance {n : Nat} {p q t : List Int} {a b c d : Int}
    (hx : p ++ a :: (q ++ b :: t) ∈ sample n) (hy : p ++ c :: (q ++ d :: t) ∈ sample n) :
    distance (p ++ a :: (q ++ b :: t)) ≤ distance (p ++ c :: (q ++ d :: t)) + 12 := by
  have pair := (mem_sample.mp hx).trans (mem_sample.mp hy).symm
  simp only [List.map_append,List.map_cons,List.perm_append_left_iff] at pair
  have s : [a.natAbs,b.natAbs].Perm [c.natAbs,d.natAbs] :=
    (List.perm_append_right_iff (q.map Int.natAbs ++ t.map Int.natAbs)).mp
      (((List.perm_middle.cons _).symm.trans pair).trans (List.perm_middle.cons _))
  have mem := s.subset (.head _)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with ac | ad
  · have bd : b.natAbs = d.natAbs := by
      rw [ac] at s
      simpa using List.perm_singleton.mp s.cons_inv
    obtain ⟨_,cost,h⟩ := sign_pair ac bd p q t
    exact path_close hx hy h (by omega)
  · have bc : b.natAbs = c.natAbs := by
      rw [ad] at s
      have z := s.trans (.swap _ _ [])
      simpa using List.perm_singleton.mp z.cons_inv
    obtain ⟨_,cost,h⟩ := exchange p q t a b
    obtain ⟨_,fix,k⟩ := sign_pair (a := -b) (b := -a) (c := c) (d := d)
      (by simpa using bc) (by simpa using ad) p q t
    exact path_close hx hy (h.trans k) (by omega)

end BurntMean
