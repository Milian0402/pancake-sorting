import Std
namespace Pancakes
open List
abbrev Row := List Nat

/-- At most k ordinary prefix reversals. Identities at length zero or one are free. -/
inductive Flips : Row → Row → Nat → Prop
| done (p) : Flips p p 0
| turn (p q : Row) : Flips (p ++ q) (p.reverse ++ q) 1
| seq {p q r a b} : Flips p q a → Flips q r b → Flips p r (a + b)

theorem Flips.perm {p q k} (h : Flips p q k) : p.Perm q := by
  induction h with
  | done => exact .refl _
  | turn p q => exact (reverse_perm p).symm.append_right _
  | seq _ _ h g => exact h.trans g

theorem whole (p : Row) : Flips p p.reverse 1 := by simpa using Flips.turn p []
theorem rotateBack (p q : Row) : Flips (p ++ q) (q ++ p) 3 := by
  have h := (Flips.turn p q).seq (whole (p.reverse ++ q))
  simp only [reverse_append, reverse_reverse] at h
  simpa using h.seq (Flips.turn q.reverse p)

def Step (n x y : Nat) : Prop := x + 1 = y ∨ x + 1 = n ∧ y = 0
def Near (n x y : Nat) : Prop := Step n x y ∨ Step n y x

inductive Chain (R : Nat → Nat → Prop) : Nat → Nat → Row → Prop
| one (x) : Chain R x x [x]
| cons {x y z p} : R x y → Chain R y z p → Chain R x z (x :: p)

abbrev Arc (n) := Chain (Near n)
abbrev Up (n) := Chain (Step n)
variable {n a b c d x y z k : Nat} {p q r : Row} {R : Nat → Nat → Prop}

theorem Chain.front (h : Chain R a b p) : ∃ t, p = a :: t := by
  cases h <;> exact ⟨_,rfl⟩
theorem Chain.left (h : Chain R a b p) : a ∈ p := by
  obtain ⟨t,rfl⟩ := h.front
  simp
theorem Chain.right (h : Chain R a b p) : b ∈ p := by
  induction h <;> simp_all
theorem Chain.join (h : Chain R a b p) (e : R b c) (g : Chain R c d q) :
    Chain R a d (p ++ q) := by
  induction h with
  | one => exact .cons e g
  | cons h _ ih => exact .cons h (ih e)
theorem Chain.rev (h : Chain R a b p) :
    Chain (fun u v => R v u) b a p.reverse := by
  induction h with
  | one => exact .one _
  | cons h _ ih => rw [reverse_cons]; exact ih.join h (.one _)
theorem Chain.imp {S : Nat → Nat → Prop} (h : Chain R a b p) (e : ∀ i j, R i j → S i j) :
    Chain S a b p := by
  induction h with
  | one => exact .one _
  | cons h _ ih => exact .cons (e _ _ h) ih
theorem arcRev (h : Arc n a b p) : Arc n b a p.reverse := h.rev.imp (fun _ _ t => Or.symm t)

def InRange (n : Nat) (p : Row) := ∀ j ∈ p, j < n
theorem rangeOf {s : Row} (h : p.Perm (range n)) (sub : s ⊆ p) : InRange n s :=
  fun _ i => mem_range.mp (h.subset (sub i))
theorem uniqueNext (h : Step n a b) (g : Step n a c) (hb : b < n) (hc : c < n) : b = c := by
  unfold Step at *
  omega
theorem uniquePrev (h : Step n b a) (g : Step n c a) : b = c := by
  unfold Step at *
  omega

theorem forwardOrBack (h : Arc n a b p) (nd : p.Nodup) (lt : InRange n p) :
    Up n a b p ∨ Chain (fun i j => Step n j i) a b p := by
  induction h with
  | one => exact .inl (.one _)
  | @cons x y z t e h ih =>
    have ly := lt y (by simp [h.left])
    have lx := lt x (by simp)
    have sub : InRange n t := fun v hv => lt v (by simp [hv])
    rw [nodup_cons] at nd
    rcases ih nd.2 sub with u|u
    · rcases e with e|e
      · exact .inl (.cons e u)
      · cases u with
        | one => exact .inr (.cons e (.one _))
        | @cons _ w _ _ f u1 =>
          have eq := uniqueNext e f lx (sub w (by simp [u1.left]))
          exact False.elim (nd.1 (by simp [eq, u1.left]))
    · rcases e with e|e
      · cases u with
        | one => exact .inl (.cons e (.one _))
        | @cons _ w _ _ f u' =>
          have eq := uniquePrev e f
          exact False.elim (nd.1 (by simp [eq, u'.left]))
      · exact .inr (.cons e u)

theorem interior (h : Arc n a b p) (hy : y ∈ p) (adj : Near n x y)
    (lt : InRange n p) (lx : x < n) (nd : p.Nodup) (no : x ∉ p) : y = a ∨ y = b := by
  induction h with
  | one => simp_all
  | @cons i j l t e h ih =>
    rcases mem_cons.mp hy with hi|ht
    · exact .inl hi
    have ns : InRange n t := fun v hv => lt v (by simp [hv])
    have sub : x ∉ t := fun f => no (mem_cons_of_mem _ f)
    rcases ih ht ns (nodup_cons.mp nd).2 sub with hj|hl
    · subst y
      cases h with
      | one => exact .inr rfl
      | @cons _ w _ _ f tail =>
        have wmem := tail.left
        have wi : w ≠ i := fun ew => (nodup_cons.mp nd).1 (by simp [← ew,wmem])
        have xi : x ≠ i := fun ex => no (by simp [ex])
        have xw : x ≠ w := fun ex => sub (by simp [ex,wmem])
        have li := lt i (by simp)
        have lw := ns w (by simp [wmem])
        unfold Near Step at *
        omega
    · exact .inr hl

theorem upRange (n a k : Nat) : Up n a (a + k) (range' a (k+1)) := by
  induction k generalizing a with
  | zero => simp [range'_succ]; exact .one _
  | succ k ih =>
    rw [range'_succ, show a + (k+1) = a+1+k by omega]
    exact .cons (.inl rfl) (ih (a+1))

theorem cycleAt (h : a < n) :
    ∃ b p, Up n a b p ∧ Step n b a ∧ Flips p (range n) 3 := by
  obtain ⟨k,hn⟩ : ∃ k, n = a + (k+1) := ⟨n-a-1, by omega⟩
  have split : range n = range' 0 a ++ range' a (k+1) := by
    rw [range_eq_range',hn]
    simpa using (range'_append (s:=0) (m:=a) (n:=k+1) (step:=1)).symm
  have s := rotateBack (range' a (k+1)) (range' 0 a)
  rw [← split] at s
  cases a with
  | zero =>
    simp only [range'_zero, append_nil] at s
    exact ⟨_,_,upRange n 0 k,.inr ⟨by omega,rfl⟩,s⟩
  | succ a =>
    exact ⟨_,_,(upRange n (a+1) k).join (.inr ⟨by omega,rfl⟩)
      (upRange n 0 a),.inl (by omega),s⟩

theorem upCompare (h : Up n a b p) (g : Up n a c q)
    (lp : InRange n p) (lq : InRange n q) (le : p.length ≤ q.length) :
    p = q ∨ ∃ u v, q = p ++ v ∧ Up n u c v ∧ Step n b u := by
  induction h generalizing q with
  | one =>
    cases g with
    | one => exact .inl rfl
    | cons h g => exact .inr ⟨_,_,rfl,g,h⟩
  | @cons i j l t e h ih =>
    cases g with
    | one =>
      obtain ⟨v,rfl⟩ := h.front
      simp at le
    | @cons _ w _ s f g =>
      have ep := uniqueNext e f (lp j (by simp [h.left])) (lq w (by simp [g.left]))
      subst w
      rcases ih g (fun z hz => lp z (by simp [hz])) (fun z hz => lq z (by simp [hz]))
          (by simpa using le) with eq|⟨u,v,eq,hv,hu⟩
      · exact .inl (by rw [eq])
      · exact .inr ⟨u,v,by rw [eq];rfl,hv,hu⟩

theorem Chain.sameEnd (h : Chain R a b p) (g : Chain R a c p) : b = c := by
  induction h with
  | one =>
    cases g with
    | one => rfl
    | cons _ f => obtain ⟨_,h⟩ := f.front; contradiction
  | cons _ h ih =>
    cases g with
    | one => obtain ⟨_,e⟩ := h.front; contradiction
    | cons _ g =>
      have e := h.front
      obtain ⟨t,rfl⟩ := g.front
      obtain ⟨_,eq⟩ := e
      have ex := (cons.inj eq).1
      subst_vars
      exact ih g

theorem upComplete (h : Up n a b p) (pm : (p ++ r).Perm (range n)) :
    (r = [] ∧ Flips p (range n) 3 ∧ Step n b a) ∨
    (∃ x ∈ r, Step n x a) ∧ (∃ y ∈ r, Step n b y) := by
  have lp : InRange n p := rangeOf pm (by intro i hi; simp [hi])
  obtain ⟨c,q,g,close,sort⟩ := cycleAt (lp a h.left)
  have pq := sort.perm
  have lq : InRange n q := rangeOf pq (by exact fun _ h => h)
  have lengths := (pm.trans pq.symm).length_eq
  rw [length_append] at lengths
  rcases upCompare h g lp lq (by omega) with e|⟨u,v,e,hv,st⟩
  · subst q
    exact .inl ⟨length_eq_zero_iff.mp (by omega),sort,(h.sameEnd g).symm ▸ close⟩
  · subst q
    have nd := nodup_append.mp (pq.nodup_iff.mpr nodup_range)
    have mem : ∀ i ∈ v, i ∈ r := by
      intro i hi
      have m := (pq.trans pm.symm).subset (mem_append_right _ hi)
      exact (mem_append.mp m).resolve_left (fun f => nd.2.2 i f i hi rfl)
    exact .inr ⟨⟨_,mem _ hv.right,close⟩,⟨_,mem _ hv.left,st⟩⟩

theorem complete (h : Arc n a b p) (pm : (p ++ r).Perm (range n)) :
    (r = [] ∧ Near n a b ∧ ∃ k ≤ 4, Flips p (range n) k) ∨ ∃ y ∈ r, Near n a y := by
  have nd := (nodup_append.mp (pm.nodup_iff.mpr nodup_range)).1
  rcases forwardOrBack h nd (rangeOf pm (by intro i hi; simp [hi])) with u|u
  · rcases upComplete u pm with ⟨e,g,cl⟩|⟨⟨i,hi,t⟩,_⟩
    · exact .inl ⟨e,.inr cl,3,by decide,g⟩
    · exact .inr ⟨_,hi,.inr t⟩
  · rcases upComplete u.rev (((reverse_perm p).append_right r).trans pm)
        with ⟨e,g,cl⟩|⟨_,⟨i,hi,t⟩⟩
    · exact .inl ⟨e,.inl cl,4,by decide,(whole p).seq g⟩
    · exact .inr ⟨_,hi,.inl t⟩

end Pancakes
