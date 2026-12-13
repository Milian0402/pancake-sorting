import Pancakes.Bound

namespace Pancakes
open List
variable {n x y a b z : Nat} {p q r u v : Row}

/-- On a cycle of size at least three, one neighbor avoids any given label. -/
theorem avoidOne (hn : 3 ≤ n) (hx : x < n) (y : Nat) :
    ∃ a < n, Near n x a ∧ a ≠ x ∧ a ≠ y := by
  by_cases h : x+1=n
  · by_cases g : y=0
    · exact ⟨x-1, by omega, .inr (.inl (by omega)),by omega,by omega⟩
    · exact ⟨0,by omega,.inl (.inr ⟨h,rfl⟩),by omega,Ne.symm g⟩
  · by_cases g : x+1=y
    · by_cases i : x=0
      · exact ⟨n-1,by omega,.inr (.inr ⟨by omega,i⟩),by omega,by omega⟩
      · exact ⟨x-1,by omega,.inr (.inl (by omega)),by omega,by omega⟩
    · exact ⟨x+1,by omega,.inl (.inl rfl),by omega,g⟩

theorem pairStack (h : Near n a b) : Stack n [a,b] 28 :=
  singleStack (p:=[a,b]) (.cons h (.one _))

theorem secondJoin (hn : 3 ≤ n) (h : Near n a b)
    (pm : (x :: (u ++ [a,b] ++ v)).Perm (range n)) :
    ∃ t w, Flips (x :: (u ++ [a,b] ++ v)) t 1 ∧ Stack n t w ∧ w + 28 ≤ 21*n := by
  have hx := mem_range.mp (pm.subset (mem_cons_self ..))
  obtain ⟨y,hy,ad,ne,bad⟩ := avoidOne hn hx b
  have mem := pm.symm.subset (mem_range.mpr hy)
  simp only [mem_cons,mem_append,ne,bad,false_or,not_mem_nil,or_false] at mem
  have ln := pm.length_eq
  simp at ln
  have pair := pairStack h
  have fresh := pairStack ad
  rcases mem with (mid|rfl)|tail
  · obtain ⟨l,r,rfl⟩ := append_of_mem mid
    have g := Flips.turn (x::l) (y::(r++[a,b]++v))
    have st := ((((Stack.start n l.reverse).cat fresh).cat (Stack.start n r)).cat pair).cat (Stack.start n v)
    simp only [length_append,length_cons] at ln
    exact ⟨_,_,by simpa [append_assoc] using g,by simpa [append_assoc] using st,by omega⟩
  · have g := Flips.turn (x::u) ([y,b]++v)
    have triple : Stack n [x,y,b] 28 := singleStack (p:=[x,y,b]) (.cons ad (.cons h (.one _)))
    have st := ((Stack.start n u.reverse).cat triple).cat (Stack.start n v)
    exact ⟨_,_,by simpa [append_assoc] using g,by simpa [append_assoc] using st,by omega⟩
  · obtain ⟨l,r,rfl⟩ := append_of_mem tail
    have g := Flips.turn (x::(u++[a,b]++l)) (y::r)
    have st := (((((Stack.start n u).cat pair).cat (Stack.start n l)).rev).cat fresh).cat (Stack.start n r)
    simp only [length_append,length_cons] at ln
    exact ⟨_,_,by simpa [append_assoc] using g,by simpa [append_assoc] using st,by omega⟩

/-- Two joins for the price of two flips. The first leaves a singleton
on top. The second need only avoid the bottom end of the new pair. -/
theorem opening (hn : 3 ≤ n) (pm : p.Perm (range n)) :
    ∃ t w, Flips p t 2 ∧ Stack n t w ∧ w + 28 ≤ 21*n := by
  have ln := pm.length_eq
  rw [length_range] at ln
  match p with
  | [] => simp at ln;omega
  | [_] => simp at ln;omega
  | x::y::q =>
    have hx := mem_range.mp (pm.subset (mem_cons_self ..))
    obtain ⟨a,ha,ad,ne,bad⟩ := avoidOne hn hx y
    have mem := pm.symm.subset (mem_range.mpr ha)
    simp only [mem_cons,ne,bad,false_or] at mem
    obtain ⟨l,r,rfl⟩ := append_of_mem mem
    have g := Flips.turn (x::y::l) (a::r)
    obtain ⟨z,u,h⟩ : ∃ z u, (y::l).reverse=z::u := by
      cases eq : (y::l).reverse with
      | nil => simp at eq
      | cons z u => exact ⟨z,u,rfl⟩
    rw [reverse_cons,h] at g
    have fl : Flips (x::y::(l++a::r)) (z::(u++[x,a]++r)) 1 := by simpa [append_assoc] using g
    obtain ⟨t,w,f,st,b⟩ := secondJoin hn ad (fl.perm.symm.trans pm)
    exact ⟨_,_,fl.seq f,st,b⟩

theorem shortInput (h : n < 3) (pm : p.Perm (range n)) :
    Sortable p ((21*n+22)/13) := by
  have ln := pm.length_eq
  rw [length_range] at ln
  have lt := rangeOf pm (s:=p) (fun _ z => z)
  have nd := pm.nodup_iff.mpr nodup_range
  match p with
  | [] => have : n=0 := by simpa using ln.symm
          subst n
          exact ⟨[], by decide,by simp,rfl⟩
  | [x] =>
    have : n=1 := by simpa using ln.symm
    subst n
    have e : x = 0 := by have := lt x (by simp);omega
    subst x
    exact ⟨[],by decide,by simp,rfl⟩
  | [x,y] =>
    have : n=2 := by simpa using ln.symm
    subst n
    have hx := lt x (by simp)
    have hy := lt y (by simp)
    have ne : x ≠ y := by simpa using nd
    rcases (show (x=0 ∧ y=1) ∨ (x=1 ∧ y=0) by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨[],by decide,by simp,rfl⟩
    · exact ⟨[2],by decide,by simp,rfl⟩
  | _::_::_::_ => simp at ln;omega

theorem sharperBound {prog : Program} {d pc : Nat} (ok : accept 24 prog d pc)
    (p : Row) (pm : p.Perm (range n)) : Sortable p ((21*n+22)/13) := by
  by_cases hn : 3 ≤ n
  · obtain ⟨q,w,fl,st,b⟩ := opening hn pm
    obtain ⟨k,g,bk⟩ := stackBound (accepted ok) (fl.perm.symm.trans pm) st
    obtain ⟨cs,lc,v,eq⟩ := (fl.seq g).legal
    have len := pm.length_eq
    rw [length_range] at len
    exact ⟨cs,by omega,v,by rw [len];exact eq⟩
  · exact shortInput (by omega) pm
end Pancakes
