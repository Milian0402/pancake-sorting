import mean.MeanMass
import mean.MeanPrice

/-! Integer arithmetic for an entropy bound. We only need a uniform
reference price a per block and a bound on mean total price. -/
namespace BurntMean

def ticket (a cap p : Nat) :=
  if p ≤ cap then a^p * (a+1)^(cap-p) else 0

theorem ticket_shift (a cap p u : Nat) :
    ticket a cap (u+p) ≤ a^p * ticket a (cap-p) u := by
  unfold ticket
  split
  · rename_i le
    rw [if_pos (by omega), Nat.pow_add, show cap-(u+p) = cap-p-u by omega]
    exact Nat.le_of_eq (by ac_rfl)
  · exact Nat.zero_le _

private theorem tangent {a : Nat} (ha : 0 < a) (e p : Nat) :
    (e+a)*((a+1)^a*a^e) ≤
      a*ticket a (e+a) p + p*((a+1)^a*a^e) := by
  unfold ticket
  split
  · rename_i h
    let i := e+a-p
    have balance : i+p = e+a := Nat.sub_add_cancel h
    have key := geometric_price (x := 1) (h := i) (p := i) (y := a) ha
      (by rw [Nat.mul_one,Nat.mul_comm]; exact Nat.le_refl _)
    rw [Nat.one_mul] at key
    have k : i*((a+1)^a*a^e) ≤ a*(a^p * (a+1)^i) := by
      apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n := a) ha)
      calc
        _ = i*(a+1)^a*a^i*a^p := by
          rw [Nat.mul_assoc (i*(a+1)^a), ← Nat.pow_add, balance, Nat.pow_add]
          ac_rfl
        _ ≤ a*(a+1)^i*a^a*a^p := Nat.mul_le_mul_right _ key
        _ = _ := by ac_rfl
    rw [← balance, Nat.add_mul, Nat.add_sub_cancel]
    exact Nat.add_le_add_right k _
  · rename_i no
    exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_of_not_ge no))
      (Nat.le_add_left _ _)

theorem mean_ticket {α : Type} {a e : Nat} (ha : 0 < a)
    (xs : List α) (price : α → Nat) (avg : mass xs price ≤ xs.length*e) :
    xs.length * ((a+1)^a*a^e) ≤ mass xs (fun x => ticket a (e+a) (price x)) := by
  let C := (a+1)^a*a^e
  have line (l : List α) : l.length*((e+a)*C) ≤
      a*mass l (fun x => ticket a (e+a) (price x)) + mass l price * C := by
    induction l with
    | nil => simp
    | cons x l ih =>
      have point := tangent ha e (price x)
      rw [List.length_cons, Nat.succ_mul, mass_cons, mass_cons, Nat.mul_add a, Nat.add_mul (price x)]
      unfold C at *
      omega
  have h := Nat.le_trans (line xs) (Nat.add_le_add_left (Nat.mul_le_mul_right C avg) _)
  rw [Nat.add_mul, Nat.mul_add, ← Nat.mul_assoc xs.length e, Nat.add_comm] at h
  apply Nat.le_of_mul_le_mul_left _ ha
  rw [Nat.mul_left_comm]
  exact Nat.le_of_add_le_add_right h

end BurntMean
