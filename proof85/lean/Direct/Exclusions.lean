import Direct.Atlas

/-!
Each bar forbids every label it contains and at most one more origin
per slot. The predictor uses the full permutation, common to all
hypothetical starts. Only the local search moves any pancakes.
-/
namespace Pancakes.Direct.Boost
open List Tok

variable {a : Net} {p q l r marks u v : Row} {n i j k x y z d : Nat} {w : Tally}
    {ts us vs : View} {e : Edges} {f : Env} {c : Base a n p} {s : Board}

namespace Shield
variable {m : Atlas}

def rejected (m : Atlas) (p : Row) (n : Nat) (u : Row) :=
  u ++ (range m.slots).flatMap fun j =>
    (entries p n (m.read (j+1)%4) u).map fun x =>
      predict m p n (m.fuel+1) (j+1) x []

def Clear (m : Atlas) (p : Row) (n x : Nat) (marks : Row) :=
  x ∉ marks ∧ ∀ j, j < m.slots → ∀ y ∈ marks, undo p n (m.read (j+1)%4) y ∉ marks →
    predict m p n (m.fuel+1) (j+1) y [] ≠ x

theorem Clear.cat (left : Clear m p n x u) (right : Clear m p n x v) :
    Clear m p n x (u++v) := by
  refine ⟨by simp [left.1,right.1],?_⟩
  intro j hj y my clean
  simp at clean
  rcases mem_append.mp my with my|my
  · exact left.2 j hj y my clean.1
  · exact right.2 j hj y my clean.2

theorem rejected_ok (m : Atlas) (u : Row)
    (clear : x ∉ rejected m p n u) : Clear m p n x u := by
  refine ⟨fun h => clear (mem_append_left _ h),?_⟩
  intro j hj y my clean eq
  apply clear
  apply mem_append_right
  exact mem_flatMap.mpr ⟨j,mem_range.mpr hj,
    mem_map.mpr ⟨y,by simp [entries,my,clean],eq⟩⟩

theorem rejected_le {b : Nat} (pm : p.Perm (range n)) (sh : p=l++(u++r)) (ar : Arc n i b u)
    (m : Atlas) : (rejected m p n u).length ≤ u.length + m.slots := by
  have aux (is : Row) :
      (is.flatMap fun j =>
        (entries p n (m.read (j+1)%4) u).map fun x =>
          predict m p n (m.fuel+1) (j+1) x []).length ≤ is.length := by
    induction is with
    | nil => simp
    | cons j is ih =>
      have le := entries_small pm sh ar (m.read (j+1)%4)
      simp only [flatMap_cons,length_append,length_map,length_cons]
      omega
  have ht := aux (range m.slots)
  rw [length_range] at ht
  rw [rejected,length_append]
  exact Nat.add_le_add_left ht _

theorem safe (h : Ready c w s) (clear : Clear m p n c.orig.x c.marks)
    {trail : Row} (ok : protects m s i j trail) (hi : 4 ≤ i)
    (parent : c.val (i/4) ∉ c.marks) : c.val i ∉ c.marks := by
  intro hit
  obtain ⟨idx,dir,eq⟩ := protected_prediction h hi ok
  exact clear.2 j idx (c.val i) hit (by rw [dir,c.child hi,(step_both c.pm (c.lt _) _).2];exact parent) eq

def emptyNet : Net := ⟨0,fun _ => 0⟩


/-- The excluded set occurs only inside a proposition. The evaluator
keeps the marked labels and the original decomposition. -/
structure Covered (n : Nat) (full p : Row) (m : Atlas) (w : Tally) where
  marks : Row
  store : Store n marks p w
  bound : ∃ bad : Row, (∀ x, x < n → x ∉ bad → Clear m full n x marks) ∧
    8*bad.length+w.w ≤ 8*p.length + risk (m.slots+1) w

def cover (m : Atlas)
    {full l p : Row} {w : Tally} (h : Blocks n p w) (pm : full.Perm (range n))
    (sh : full=l++p) : Covered n full p m w := by
  cases h with
  | nil => exact ⟨[],.nil,[],by simp [Clear],by simp [risk]⟩
  | @cons x y a t i seg rest =>
    obtain ⟨marks,s,bound⟩ := cover m rest pm (l:=l++a) (by rw [sh,append_assoc])
    if len : a.length = 1 then
      have small : a = [x] := by
        obtain ⟨u,rfl⟩ := seg.front
        simp at len;rw [len]
      refine ⟨marks,.cons seg (.inl small) s,?_⟩
      obtain ⟨bad,good,h⟩ := bound
      refine ⟨bad,good,?_⟩
      simp only [risk,add_bars,add_w,fee,cost,len,if_true,length_append,Nat.zero_add] at h ⊢
      omega
    else
      have sub : marks ⊆ a++marks := fun _ h => mem_append_right _ h
      refine ⟨a++marks,.cons seg (.inr (fun _ m => mem_append_left _ m)) (s.weaken sub),?_⟩
      obtain ⟨bad,good,h⟩ := bound
      refine ⟨rejected m full n a++bad,?_,?_⟩
      · intro x lt clear
        simp only [mem_append,not_or] at clear
        exact (rejected_ok m a clear.1).cat (good x lt clear.2)
      · have v := rejected_le pm sh seg m
        simp only [risk,add_w,add_bars,fee,cost,len,if_false,length_append,Nat.mul_add,
          Nat.mul_one] at h ⊢
        omega


theorem exists_origin (s : Covered n p p m w) (pm : p.Perm (range n))
    (cheap : risk (m.slots+1) w < w.w) :
    ∃ x ∈ range n, Clear m p n x s.marks := by
  obtain ⟨bad,good,fee⟩ := s.bound
  have plen := pm.length_eq
  rw [length_range] at plen
  match eq : (range n).find? (fun x => !(bad.contains x)) with
  | none =>
    have inc : range n ⊆ bad := by
      intro x hx
      simpa using find?_eq_none.mp eq x hx
    have le := subset_len nodup_range inc
    rw [length_range] at le
    omega
  | some x =>
    have hx := mem_of_find?_eq_some eq
    exact ⟨x,hx,good x (mem_range.mp hx) (by simpa using find?_some eq)⟩

end Shield
end Pancakes.Direct.Boost
