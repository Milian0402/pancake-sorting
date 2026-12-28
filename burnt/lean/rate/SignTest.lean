import rate.LinkTest

/-!
Test a possible signed link in the order of its two visits. If the
visits occur in the opposite order, use the reversed signed link.
-/
namespace BurntLimit.Rate.Mounting
open Centers.Projection

def Proper (row : Word) (R : Int → Int → Prop) : Prop :=
  ∀ a b c : Word, ∀ x y : Int, row = Centers.Projection.row a x b y c →
    ∀ p q : Int, p.natAbs = x.natAbs → q.natAbs = y.natAbs → R p q →
      (if b = [] then q = y else p = x ∨ q = -y ∨ 2 ≤ b.length)

def Few (row : Word) (R : Int → Int → Prop) : Prop :=
  ∃ x y : Nat, ∀ p q : Int, p.natAbs ∈ row.map Int.natAbs → q.natAbs ∈ row.map Int.natAbs →
    p.natAbs ≠ q.natAbs → R p q →
      (p.natAbs = x ∨ p.natAbs = y) ∧ (q.natAbs = x ∨ q.natAbs = y)

variable {row : Word} {R : Int → Int → Prop}

theorem link_test (few : Few row R) (ok : Proper row R)
    (sym : ∀ p q, R p q → R (-q) (-p)) : LinkTest row R := by
  obtain ⟨i,j,cap⟩ := few
  refine ⟨i,j,?_⟩
  intro p q mp mq diff link
  obtain ⟨a,b⟩ := cap p q mp mq diff link
  refine ⟨a,b,?_⟩
  obtain ⟨x,mx,hx⟩ := List.mem_map.mp mp
  obtain ⟨y,my,hy⟩ := List.mem_map.mp mq
  obtain ⟨l,r,split⟩ := List.append_of_mem mx
  rw [split] at my
  rcases List.mem_append.mp my with before | after
  · obtain ⟨u,v,rfl⟩ := List.append_of_mem before
    have eq : row = Centers.Projection.row u y v x r := by
      simp only [split,Centers.Projection.row,List.append_assoc,List.cons_append]
    have left : (-q).natAbs = y.natAbs := by simpa using hy.symm
    have right : (-p).natAbs = x.natAbs := by simpa using hx.symm
    have allowed := ok u v r y x eq (-q) (-p) left right (sym p q link)
    rw [eq]
    simpa using (link_fits_full u v r y x (-q) (-p) left right allowed).turnPiece
  refine (List.mem_cons.mp after).elim ?_ ?_
  · rintro rfl
    exact (diff (hx.symm.trans hy)).elim
  intro mem
  obtain ⟨u,v,rfl⟩ := List.append_of_mem mem
  have allowed := ok l u v x y split p q hx.symm hy.symm link
  rw [split]
  exact link_fits_full l u v x y p q hx.symm hy.symm allowed

theorem few_short (len : row.length ≤ 2) : Few row R := by
  suffices ∃ x y : Nat, ∀ i ∈ row.map Int.natAbs, i = x ∨ i = y by
    obtain ⟨x,y,bound⟩ := this
    exact ⟨x,y,fun p q mp mq _ _ => ⟨bound _ mp,bound _ mq⟩⟩
  match row with
  | [] => exact ⟨0,0,by simp⟩
  | [x] => exact ⟨x.natAbs,x.natAbs,by simp⟩
  | [x,y] => exact ⟨x.natAbs,y.natAbs,by simp⟩
  | _ :: _ :: _ :: _ => simp at len

end BurntLimit.Rate.Mounting
