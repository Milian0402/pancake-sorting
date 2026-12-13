import Direct.StrideBound

/-!
Sharpness certificates for the finite base. At each node either the
ordinary gap count suffices, or every legal first turn must leave a
stack with the indicated lower bound. Witnesses are independent of
the search that supplied the upper bounds.
-/
namespace Pancakes.Direct.Witness
open List Stride
variable {n d : Nat} {ks p : Row}

def barrier (n : Nat) (p : Row) : Nat → Bool
  | 0 => true
  | d+1 =>
    if d+1 ≤ gaps p n then true
    else decide (p ≠ range n) && (range (n+1)).all fun k =>
      if k < 2 then true else barrier n (flip p k) d

theorem lower (h : barrier n p d) (ok : Legal n ks) (endp : play p ks = range n) :
    d ≤ ks.length := by
  induction d generalizing p ks with
  | zero => omega
  | succ d ih =>
    rw [barrier] at h
    split at h
    · rename_i hg
      exact Nat.le_trans hg (ordinary_bound p ks endp)
    · have h' := (Bool.and_eq_true ..).mp h
      cases ks with
      | nil => exact False.elim ((of_decide_eq_true h'.1) endp)
      | cons k ks =>
        have hk := ok k (mem_cons_self ..)
        have test := all_eq_true.mp h'.2 k (mem_range.mpr (by omega))
        rw [if_neg (by omega)] at test
        exact Nat.succ_le_succ (ih test (fun i hi => ok i (mem_cons_of_mem _ hi)) endp)

def instanceAt : Nat → Row
  | 0 => []
  | 1 => [0]
  | 2 => [1,0]
  | 3 => [0,2,1]
  | 4 => [1,3,0,2]
  | 5 => [0,2,4,1,3]
  | 6 => [4,2,5,0,3,1]
  | 7 => [0,2,6,4,1,5,3]
  | 8 => [0,5,2,7,4,1,6,3]
  | 9 => [0,2,4,7,1,8,5,3,6]
  | 10 => [0,2,4,9,7,1,8,5,3,6]
  | 11 => [0,2,10,4,7,5,1,8,6,9,3]
  | 12 => [0,2,11,6,9,4,7,1,8,3,10,5]
  | _ => []

def test (n d : Nat) : Bool :=
  decide ((instanceAt n).Perm (range n)) && barrier n (instanceAt n) d

theorem witness (h : test n d) :
    ∃ p : Row, p.Perm (range n) ∧ ∀ ks, Legal n ks → play p ks = range n → d ≤ ks.length := by
  have pair := (Bool.and_eq_true ..).mp h
  refine ⟨instanceAt n,?_,fun _ ok endp => lower pair.2 ok endp⟩
  exact of_decide_eq_true pair.1

set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem sharp0 : test 0 0 := by decide +kernel
theorem sharp1 : test 1 0 := by decide +kernel
theorem sharp2 : test 2 1 := by decide +kernel
theorem sharp3 : test 3 3 := by decide +kernel
theorem sharp4 : test 4 4 := by decide +kernel
theorem sharp5 : test 5 5 := by decide +kernel
theorem sharp6 : test 6 7 := by decide +kernel
theorem sharp7 : test 7 8 := by decide +kernel
theorem sharp8 : test 8 9 := by decide +kernel
theorem sharp9 : test 9 10 := by decide +kernel
theorem sharp10 : test 10 11 := by decide +kernel
theorem sharp11 : test 11 13 := by decide +kernel

theorem sharp12 : test 12 14 := by decide +kernel

#print axioms sharp12
end Pancakes.Direct.Witness
