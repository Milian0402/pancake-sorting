import rate.LocalTests

/-!
A single undirected link only forbids an adjacent pair in two signed
displays. Inspect the visits in the reversed row and use the orientation
of the link agreeing with their order there.
-/
namespace BurntLimit.Rate.Input
open Centers.Projection

private theorem adjacent (a b : Word) (x y : Int) :
    (x,y) ∈ directed (a ++ x :: y :: b) := by
  induction a with
  | nil => exact .head _
  | cons z a ih =>
    rw [List.cons_append]
    generalize a ++ x :: y :: b = w at *
    cases w with
    | nil => simp [directed] at ih
    | cons h t => exact .tail _ ih

private theorem allowed {u a b c : Word} {x y p q : Int} (split : turn u = row a x b y c)
    (same : q.natAbs = y.natAbs) (safe : (q,p) ∉ directed u) :
    b = [] → p = -x → q = y := by
  rintro rfl rfl
  rcases Int.natAbs_eq_natAbs_iff.mp same with eq|eq
  · exact eq
  have atPair : (x,y) ∈ directed (flip u) := by
    change (x,y) ∈ directed (turn u)
    rw [split]
    exact adjacent a c x y
  have bad := Fragments.rev_mem atPair
  rw [flip_flip] at bad
  exact (safe (eq.symm ▸ bad)).elim

theorem single_of_unique {u : Word} {R : Int → Int → Prop}
    (inside : ∀ i j, R i j → i.natAbs ∈ u.map Int.natAbs ∧ j.natAbs ∈ u.map Int.natAbs ∧
      i.natAbs ≠ j.natAbs)
    (one : ∀ i j p q, R i j → R p q → (p = i ∧ q = j) ∨ (p = -j ∧ q = -i))
    (safe : ∀ i j, R i j → (-i,-j) ∉ directed u ∧ (j,i) ∉ directed u) :
    Mounting.SingleLink (turn u) R := by
  by_cases has : ∃ i j, R i j
  · right
    obtain ⟨i,j,hit⟩ := has
    obtain ⟨mi,mj,diff⟩ := inside i j hit
    have rev (n : Nat) (m : n ∈ u.map Int.natAbs) : n ∈ (turn u).map Int.natAbs := by
      simpa [turn,List.map_reverse,Function.comp_def] using m
    obtain ⟨x,mx,hx⟩ := List.mem_map.mp (rev _ mi)
    obtain ⟨y,my,hy⟩ := List.mem_map.mp (rev _ mj)
    obtain ⟨a,t,split⟩ := List.append_of_mem mx
    rw [split] at my
    rcases List.mem_append.mp my with before|after
    · obtain ⟨l,r,rfl⟩ := List.append_of_mem before
      have eq : turn u = row l y r x t := by
        simp only [split,row,List.append_assoc,List.cons_append]
      have hp : (-j).natAbs = y.natAbs := by simpa using hy.symm
      have hq : (-i).natAbs = x.natAbs := by simpa using hx.symm
      refine ⟨l,r,t,y,x,-j,-i,eq,hp,hq,allowed eq hq (safe i j hit).1,?_⟩
      intro p q rel
      rcases one _ _ _ _ hit rel with first|second
      · exact .inr (by simpa using first)
      · exact .inl second
    rcases List.mem_cons.mp after with rfl|tail
    · exact (diff (hx.symm.trans hy)).elim
    obtain ⟨b,c,rfl⟩ := List.append_of_mem tail
    exact ⟨a,b,c,x,y,i,j,split,hx.symm,hy.symm,allowed split hy.symm (safe i j hit).2,
      fun p q => one i j p q hit⟩
  exact .inl (fun i j hit => has ⟨i,j,hit⟩)

end BurntLimit.Rate.Input
