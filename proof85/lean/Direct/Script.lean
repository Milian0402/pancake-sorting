import Pancakes

/-!
A concrete prefix-reversal script with a cost bound. Its executable content
is just the list of lengths. In particular no search or choice is needed
to turn the proof of a successful run into a program.
-/
namespace Pancakes.Direct
open List

structure Script (p q : Row) (k : Nat) where
  cuts : Row
  len : cuts.length ≤ k
  legal : ∀ i ∈ cuts, 2 ≤ i ∧ i ≤ p.length
  moves : play p cuts = q

variable {n a b c k l : Nat} {p q r : Row}

theorem flipPerm (p : Row) (k : Nat) : (flip p k).Perm p := by
  simpa [flip] using (reverse_perm (p.take k)).append_right (p.drop k)

theorem playPerm (p cs : Row) : (play p cs).Perm p := by
  induction cs generalizing p with
  | nil => exact .refl _
  | cons k ks ih => exact (ih (flip p k)).trans (flipPerm p k)

theorem Script.perm (w : Script p q k) : p.Perm q := by
  rw [← w.moves]; exact (playPerm p w.cuts).symm

def Script.loosen (w : Script p q k) (h : k ≤ l) : Script p q l :=
  ⟨w.cuts,Nat.le_trans w.len h,w.legal,w.moves⟩

def Script.nil (p : Row) : Script p p 0 :=
  ⟨[],by simp,by simp,rfl⟩

def Script.seq (f : Script p q k) (g : Script q r l) : Script p r (k+l) :=
  ⟨f.cuts ++ g.cuts,by rw [length_append]; exact Nat.add_le_add f.len g.len,
    by
      intro i hi
      rcases mem_append.mp hi with h|h
      · exact f.legal i h
      · rw [f.perm.length_eq]; exact g.legal i h,
    by
      have m := f.moves
      unfold play at *
      rw [foldl_append,m]
      exact g.moves⟩

def turn (p q : Row) : Script (p ++ q) (p.reverse ++ q) 1 :=
  if small : p.length ≤ 1 then
    ⟨[], by simp, by simp, by
      have e : p.reverse = p := by
        match p with
        | [] => rfl
        | [_] => rfl
        | _::_::_ => simp at small
      rw [e]; rfl⟩
  else
    ⟨[p.length],by simp,by simp;omega,by simp [play,flip]⟩

def allTurn (p : Row) : Script p p.reverse 1 := by
  simpa using turn p []

def rotate (p q : Row) : Script (p++q) (q++p) 3 := by
  have t := (turn p q).seq (allTurn (p.reverse++q))
  simp only [reverse_append,reverse_reverse] at t
  simpa using t.seq (turn q.reverse p)

/-- The increasing cyclic rotation whose first label is a. -/
def startAt (n a : Nat) : Row := range' a (n-a) ++ range' 0 a

theorem cycleSplit (h : a ≤ n) : range n = range' 0 a ++ range' a (n-a) := by
  simpa [range_eq_range', Nat.add_sub_of_le h] using
    (range'_append (s:=0) (m:=a) (n:=n-a) (step:=1)).symm

theorem rotationUnique (h : Up n a b p) (pm : p.Perm (range n)) :
    p = startAt n a := by
  have lt := rangeOf pm (s:=p) (fun _ x => x)
  have ha := lt a h.left
  have sz : (startAt n a).length = n := by simp [startAt]; omega
  have perm : (startAt n a).Perm (range n) := by
    rw [cycleSplit (Nat.le_of_lt ha)]
    exact perm_append_comm
  have ar : ∃ t, Up n a t (startAt n a) := by
    unfold startAt
    rw [show n-a = (n-a-1)+1 by omega]
    have top := upRange n a (n-a-1)
    cases a with
    | zero => simp; exact ⟨_,top⟩
    | succ i =>
      exact ⟨_,top.join (.inr ⟨by omega,rfl⟩) (upRange n 0 i)⟩
  obtain ⟨t,up⟩ := ar
  have len := pm.length_eq
  rw [length_range] at len
  rcases upCompare h up lt (rangeOf perm (fun _ x => x)) (by omega) with ok|⟨u,v,eq,hv,_⟩
  · exact ok
  · obtain ⟨q,rfl⟩ := hv.front
    rw [eq,length_append,length_cons] at sz
    omega

def align (h : Arc n a b p) (pm : p.Perm (range n)) : Script p (range n) 4 := by
  have front := mem_range.mp (pm.subset h.left)
  if e : p = startAt n a then
    have result := rotate (range' a (n-a)) (range' 0 a)
    rw [← cycleSplit (Nat.le_of_lt front)] at result
    exact e.symm ▸ result.loosen (by decide)
  else
    have rev : p.reverse = startAt n b := by
      rcases forwardOrBack h (pm.nodup_iff.mpr nodup_range)
        (rangeOf pm (fun _ x => x)) with u|u
      · exact False.elim (e (rotationUnique u pm))
      · exact rotationUnique u.rev ((reverse_perm _).trans pm)
    unfold startAt at rev
    have back := mem_range.mp (pm.subset h.right)
    have result := rotate (range' b (n-b)) (range' 0 b)
    rw [← cycleSplit (Nat.le_of_lt back)] at result
    exact (allTurn p).seq (rev.symm ▸ result)

end Pancakes.Direct
