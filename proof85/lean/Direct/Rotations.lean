import Direct.Line

namespace Pancakes.Direct.Endgame
open List Mark

/-- Try every place for the break in the label cycle. For a long piece,
one certificate covers all possible positions inside that piece. -/
def cover (bound : Nat) (src : Pattern) : Pattern → Pattern → List Row → Bool
  | _, [], [] => true
  | a, x::b, ks::ws => checkCut bound src a x b ks && cover bound src (a++[x]) b ws
  | _, _, _ => false

variable {i j k n : Nat} {r : Rows} {src a b u : Pattern} {p q : Row}
    {ws : List Row}

def atBreak {a b : Pattern} {ws : List Row} {p : Row} (ok : cover k src a b ws)
    (eq : render r b = p ++ q) (ne : q ≠ []) :
    Script (render r src) (q ++ render r a ++ p) k := by
  cases b with
  | nil => simp [render] at eq; exact False.elim (ne eq.2)
  | cons x b =>
    cases ws with
    | nil => contradiction
    | cons ks ws =>
      rw [cover,Bool.and_eq_true] at ok
      change read r x ++ render r b = p ++ q at eq
      if inside : p.length < (read r x).length then
        have hp : (read r x).take p.length = p := by
          have h := congrArg (take p.length) eq
          rwa [take_append_of_le_length (Nat.le_of_lt inside),take_left] at h
        have split : read r x = p ++ (read r x).drop p.length := by
          conv => rhs; lhs; rw [← hp]
          exact (take_append_drop ..).symm
        have fixed : AtSplit r x p ((read r x).drop p.length) :=
          ⟨split, length_pos_iff.mp (by simp;omega)⟩
        have hq : (read r x).drop p.length ++ render r b = q := by
          conv at eq => lhs; lhs; rw [split]
          rwa [append_assoc,append_cancel_left_eq] at eq
        have g := fixed.run ks ok.1
        rw [hq] at g
        exact g
      else
        have hp : p = read r x ++ p.drop (read r x).length := by
          have h := congrArg (take (read r x).length) eq
          rw [take_left,take_append_of_le_length (Nat.le_of_not_gt inside)] at h
          conv => rhs; lhs; rw [h]
          exact (take_append_drop ..).symm
        have et : render r b = p.drop (read r x).length ++ q := by
          conv at eq => rhs; lhs; rw [hp]
          rwa [append_assoc,append_cancel_left_eq] at eq
        have g := atBreak ok.2 et ne
        rw [render_append] at g
        rw [hp]
        simpa [render] using g

def cutAt (n : Nat) (p : Row) := if p.headD 0 = 0 then 0 else n-p.headD 0

def fits (n : Nat) (p : Row) : Prop :=
  p.drop (cutAt n p) ≠ [] ∧ p.drop (cutAt n p) ++ p.take (cutAt n p) = range n

instance (n : Nat) (p : Row) : Decidable (fits n p) := by unfold fits;infer_instance

theorem fitsOfUp {x y : Nat} (h : Up n x y p) (pm : p.Perm (range n)) : fits n p := by
  have lt := mem_range.mp (pm.subset h.left)
  have he : p.headD 0 = x := by obtain ⟨_,rfl⟩ := h.front; rfl
  unfold fits cutAt
  rw [he,rotationUnique h pm]
  by_cases z : x=0
  · rw [z] at lt ⊢
    simp [startAt,range_eq_range',Nat.ne_of_gt lt]
  · rw [if_neg z]
    unfold startAt
    have d : drop (n-x) (range' x (n-x) ++ range' 0 x) = range' 0 x :=
      by simp
    have t : take (n-x) (range' x (n-x) ++ range' 0 x) = range' x (n-x) :=
      by simp
    rw [d,t]
    exact ⟨by simpa using z,(cycleSplit (Nat.le_of_lt lt)).symm⟩

theorem fitsEither (pm : p.Perm (range n)) (ar : ∃ a b, Arc n a b p) :
    fits n p ∨ fits n p.reverse := by
  obtain ⟨a,b,h⟩ := ar
  rcases forwardOrBack h (pm.nodup_iff.mpr nodup_range) (rangeOf pm (fun _ x => x)) with s|s
  · exact .inl (fitsOfUp s pm)
  · exact .inr (fitsOfUp s.rev ((reverse_perm _).trans pm))

def useTable (ok : cover k src [] u ws) (h : fits n (render r u)) :
    Script (render r src) (range n) k := by
  have eq := (take_append_drop (cutAt n (render r u)) (render r u)).symm
  have g := atBreak ok eq h.1
  simpa only [render,flatMap_nil,append_nil,show
    (render r u).drop (cutAt n (render r u)) ++ (render r u).take (cutAt n (render r u))
      = range n from h.2] using g

structure Routes where
  up : List Row
  down : List Row
deriving Inhabited

def both (k : Nat) (src u : Pattern) (w : Routes) : Bool :=
  cover k src [] u w.up && cover k src [] (invert u) w.down

def sortCycle (w : Routes) (ok : both k src u w)
    (pm : (render r u).Perm (range n))
    (ar : ∃ a b, Arc n a b (render r u)) :
    Script (render r src) (range n) k := by
  rw [both,Bool.and_eq_true] at ok
  if h : fits n (render r u) then exact useTable ok.1 h
  else
    have g := (fitsEither pm ar).resolve_left h
    exact useTable ok.2 (by rw [render_invert];exact g)

end Pancakes.Direct.Endgame
